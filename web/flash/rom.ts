// The part of Espressif's ROM serial protocol that writes flash, without a stub:
// https://docs.espressif.com/projects/esptool/en/latest/esp32c3/advanced-topics/serial-protocol.html
import { md5 } from "./md5.ts";

// What this needs of a WebSerial `SerialPort`, already open at 115200 baud.
export interface Port {
  readable: ReadableStream<Uint8Array> | null;
  writable: WritableStream<Uint8Array> | null;
  getInfo(): { usbProductId?: number };
  setSignals(signals: { dataTerminalReady?: boolean; requestToSend?: boolean }): Promise<void>;
}

const FLASH_BEGIN = 0x02;
const FLASH_DATA = 0x03;
const SYNC = 0x08;
const SPI_SET_PARAMS = 0x0b;
const SPI_ATTACH = 0x0d;
const SPI_FLASH_MD5 = 0x13;

const END = 0xc0;
const ESC = 0xdb;
const ESC_END = 0xdc;
const ESC_ESC = 0xdd;

const BLOCK = 0x400;
const STATUS_BYTES = 4;
const USB_SERIAL_JTAG_PRODUCT = 0x1001;
const SYNC_TRIES = 40;

const sleep = (ms: number) => new Promise<void>((done) => setTimeout(done, ms));

function words(...values: number[]): Uint8Array {
  const out = new DataView(new ArrayBuffer(values.length * 4));
  values.forEach((value, i) => out.setUint32(i * 4, value, true));
  return new Uint8Array(out.buffer);
}

export function slip(packet: Uint8Array): Uint8Array {
  const out = [END];
  for (const byte of packet) {
    if (byte === END) out.push(ESC, ESC_END);
    else if (byte === ESC) out.push(ESC, ESC_ESC);
    else out.push(byte);
  }
  out.push(END);
  return Uint8Array.from(out);
}

export class Rom {
  private reader: ReadableStreamDefaultReader<Uint8Array>;
  private writer: WritableStreamDefaultWriter<Uint8Array>;
  private packets: Uint8Array[] = [];
  private frame: number[] | null = null;
  private escaped = false;
  private pending: Promise<ReadableStreamReadResult<Uint8Array>> | null = null;
  private port: Port;

  // Locks the port's streams until `release`.
  constructor(port: Port) {
    this.port = port;
    this.reader = port.readable!.getReader();
    this.writer = port.writable!.getWriter();
  }

  // Resets the chip into the download mode and attaches its flash.
  async connect(): Promise<void> {
    await this.resetIntoLoader();
    await this.sync();
    await this.command(SPI_ATTACH, words(0, 0));
    await this.command(SPI_SET_PARAMS, words(0, 4 * 1024 * 1024, 64 * 1024, 4096, 256, 0xffff));
  }

  // Writes `data` at `address` unless flash already holds it, and checks what
  // was written. Returns whether it wrote.
  async write(address: number, data: Uint8Array, progress: (done: number) => void = () => {}): Promise<boolean> {
    const digest = md5(data);
    if ((await this.digest(address, data.length)) === digest) return false;
    const blocks = Math.ceil(data.length / BLOCK);
    // The ROM erases the whole range before it answers.
    await this.command(FLASH_BEGIN, words(data.length, blocks, BLOCK, address, 0), 0, 10_000 + data.length / 25);
    for (let block = 0; block < blocks; block++) {
      const chunk = new Uint8Array(BLOCK).fill(0xff);
      chunk.set(data.subarray(block * BLOCK, (block + 1) * BLOCK));
      const body = new Uint8Array(16 + BLOCK);
      body.set(words(BLOCK, block, 0, 0));
      body.set(chunk, 16);
      const checksum = chunk.reduce((sum, byte) => sum ^ byte, 0xef);
      await this.command(FLASH_DATA, body, checksum);
      progress((block + 1) / blocks);
    }
    if ((await this.digest(address, data.length)) !== digest) {
      throw new Error(`flash at ${address.toString(16)} does not hold what was written`);
    }
    return true;
  }

  // Restarts the chip into what it now holds.
  async restart(): Promise<void> {
    await this.port.setSignals({ dataTerminalReady: false, requestToSend: true });
    await sleep(200);
    await this.port.setSignals({ requestToSend: false });
  }

  // A port with a locked stream cannot be closed.
  async release(): Promise<void> {
    await this.reader.cancel();
    this.reader.releaseLock();
    this.writer.releaseLock();
  }

  private async digest(address: number, size: number): Promise<string> {
    const body = await this.command(SPI_FLASH_MD5, words(address, size, 0, 0), 0, 10_000);
    return new TextDecoder().decode(body);
  }

  // esptool's two reset sequences: the chip's own USB, or a UART bridge whose
  // DTR and RTS drive the boot pin and reset.
  private async resetIntoLoader(): Promise<void> {
    const set = (dataTerminalReady: boolean, requestToSend: boolean) =>
      this.port.setSignals({ dataTerminalReady, requestToSend });
    if (this.port.getInfo().usbProductId === USB_SERIAL_JTAG_PRODUCT) {
      await set(false, false);
      await sleep(100);
      await set(true, false);
      await sleep(100);
      await set(true, true);
      await set(false, true);
      await sleep(100);
      await set(false, false);
    } else {
      await set(false, true);
      await sleep(100);
      await set(true, false);
      await sleep(50);
      await set(false, false);
    }
  }

  private async sync(): Promise<void> {
    const payload = new Uint8Array(36).fill(0x55);
    payload.set([0x07, 0x07, 0x12, 0x20]);
    for (let attempt = 0; attempt < SYNC_TRIES; attempt++) {
      try {
        await this.command(SYNC, payload, 0, 250);
        // The ROM answers one sync several times over.
        while (await this.packet(100));
        return;
      } catch {
        await sleep(50);
      }
    }
    throw new Error("the board did not answer: is it in download mode?");
  }

  private async command(op: number, data: Uint8Array, checksum = 0, timeout = 3000): Promise<Uint8Array> {
    const packet = new Uint8Array(8 + data.length);
    const view = new DataView(packet.buffer);
    view.setUint8(1, op);
    view.setUint16(2, data.length, true);
    view.setUint32(4, checksum, true);
    packet.set(data, 8);
    await this.writer.write(slip(packet));
    const deadline = Date.now() + timeout;
    for (;;) {
      const reply = await this.packet(deadline - Date.now());
      if (!reply) throw new Error(`no answer to command 0x${op.toString(16)}`);
      // Boot messages and late sync answers arrive too.
      if (reply.length < 8 + STATUS_BYTES || reply[0] !== 1 || reply[1] !== op) continue;
      const status = reply.length - STATUS_BYTES;
      if (reply[status] !== 0) {
        throw new Error(`command 0x${op.toString(16)} failed with error 0x${reply[status + 1]!.toString(16)}`);
      }
      return reply.subarray(8, status);
    }
  }

  private async packet(timeout: number): Promise<Uint8Array | null> {
    const deadline = Date.now() + timeout;
    while (this.packets.length === 0) {
      this.pending ??= this.reader.read();
      let timer: ReturnType<typeof setTimeout> | undefined;
      const late = new Promise<null>((done) => (timer = setTimeout(done, Math.max(0, deadline - Date.now()), null)));
      const read = await Promise.race([this.pending, late]);
      clearTimeout(timer);
      if (!read) return null;
      this.pending = null;
      if (read.done) throw new Error("the serial port closed");
      this.unslip(read.value);
    }
    return this.packets.shift()!;
  }

  private unslip(bytes: Uint8Array): void {
    for (const byte of bytes) {
      if (byte === END) {
        if (this.frame?.length) {
          this.packets.push(Uint8Array.from(this.frame));
          this.frame = null;
        } else {
          this.frame = [];
        }
      } else if (this.frame) {
        if (this.escaped) this.frame.push(byte === ESC_END ? END : ESC);
        else if (byte !== ESC) this.frame.push(byte);
        this.escaped = byte === ESC;
      }
    }
  }
}
