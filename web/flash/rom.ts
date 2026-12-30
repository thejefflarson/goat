// The part of the ROM loader's serial protocol that writes flash, without a
// stub loader:
// https://docs.espressif.com/projects/esptool/en/latest/esp32c3/advanced-topics/serial-protocol.html
import { Failure, NOT_VERIFIED, PortLost, REFUSED } from "./failure.ts";
import { md5 } from "./md5.ts";
import type { Link } from "./serial.ts";

const FLASH_BEGIN = 0x02;
const FLASH_DATA = 0x03;
const SYNC = 0x08;
const WRITE_REG = 0x09;
const READ_REG = 0x0a;
const SPI_SET_PARAMS = 0x0b;
const SPI_ATTACH = 0x0d;
const SPI_FLASH_MD5 = 0x13;
const GET_SECURITY_INFO = 0x14;

const END = 0xc0;
const ESC = 0xdb;
const ESC_END = 0xdc;
const ESC_ESC = 0xdd;

const BLOCK = 0x400;
const STATUS_BYTES = 4;
// Flags, the flash encryption count and seven key purposes come before it.
const CHIP_ID_AT = 12;

// ESP32-C3 registers and keys, as esptool's `ESP32C3ROM` names them.
const RTC_WDT_CONFIG0 = 0x6000_8090;
const RTC_WDT_PROTECT = 0x6000_80a8;
const RTC_WDT_KEY = 0x50d8_3aa1;
const SWD_CONFIG = 0x6000_80ac;
const SWD_PROTECT = 0x6000_80b0;
const SWD_KEY = 0x8f1d_312a;
const SWD_AUTO_FEED = 0x8000_0000;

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

interface Reply {
  value: number;
  data: Uint8Array;
}

// The board answered that it will not do a command.
export class Refused extends Error {}

// The longest reply the loader sends is far shorter, so a longer frame is noise
// and is dropped.
const MAX_FRAME = 4096;

export class Rom {
  private readonly link: Link;
  private packets: Uint8Array[] = [];
  private frame: number[] | null = null;
  private escaped = false;
  private arrived = () => {};

  constructor(link: Link) {
    this.link = link;
    link.listener = (bytes) => this.unslip(bytes);
  }

  // Whether the loader answers within `tries` syncs, each waiting `wait` ms.
  async sync(tries: number, wait: number): Promise<boolean> {
    const payload = new Uint8Array(36).fill(0x55);
    payload.set([0x07, 0x07, 0x12, 0x20]);
    for (let attempt = 0; attempt < tries; attempt++) {
      try {
        await this.command(SYNC, payload, 0, wait);
        // The ROM answers one sync several times over.
        while (await this.packet(Math.min(wait, 100)));
        return true;
      } catch (error) {
        if (error instanceof PortLost) throw error;
      }
    }
    return false;
  }

  // The chip's ID, or null on a chip too old to say (the ESP32 and ESP32-S2).
  async chipId(): Promise<number | null> {
    try {
      const { data } = await this.command(GET_SECURITY_INFO, new Uint8Array());
      return data.length >= CHIP_ID_AT + 4 ? new DataView(data.buffer, data.byteOffset).getUint32(CHIP_ID_AT, true) : null;
    } catch (error) {
      if (error instanceof Refused) return null;
      throw error;
    }
  }

  // Over the C3's own USB the watchdogs stay armed in download mode and would
  // reset it while it is being flashed (esptool's `disable_watchdogs`).
  async disableWatchdogs(): Promise<void> {
    await this.writeRegister(RTC_WDT_PROTECT, RTC_WDT_KEY);
    await this.writeRegister(RTC_WDT_CONFIG0, 0);
    await this.writeRegister(RTC_WDT_PROTECT, 0);
    await this.writeRegister(SWD_PROTECT, SWD_KEY);
    const config = (await this.command(READ_REG, words(SWD_CONFIG))).value;
    await this.writeRegister(SWD_CONFIG, (config | SWD_AUTO_FEED) >>> 0);
    await this.writeRegister(SWD_PROTECT, 0);
  }

  // Attaches the flash and says how big it is.
  async attach(): Promise<void> {
    await this.step("use its flash", async () => {
      await this.command(SPI_ATTACH, words(0, 0));
      await this.command(SPI_SET_PARAMS, words(0, 4 * 1024 * 1024, 64 * 1024, 4096, 256, 0xffff));
    });
  }

  // Writes `data` at `address` unless flash already holds it, and checks what
  // was written. Returns whether it wrote.
  async write(address: number, data: Uint8Array, progress: (done: number) => void): Promise<boolean> {
    const digest = md5(data);
    if ((await this.digest(address, data.length)) === digest) return false;
    const blocks = Math.ceil(data.length / BLOCK);
    await this.step("accept the data", async () => {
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
    });
    if ((await this.digest(address, data.length)) !== digest) throw new Failure(NOT_VERIFIED);
    return true;
  }

  private async digest(address: number, size: number): Promise<string> {
    return this.step("check its flash", async () => {
      const { data } = await this.command(SPI_FLASH_MD5, words(address, size, 0, 0), 0, 10_000);
      return new TextDecoder().decode(data);
    });
  }

  private async step<T>(what: string, run: () => Promise<T>): Promise<T> {
    try {
      return await run();
    } catch (error) {
      if (error instanceof Refused) throw new Failure(REFUSED(what));
      throw error;
    }
  }

  private async writeRegister(address: number, value: number): Promise<void> {
    await this.step("change a setting", () => this.command(WRITE_REG, words(address, value, 0xffff_ffff, 0)));
  }

  private async command(op: number, data: Uint8Array, checksum = 0, timeout = 3000): Promise<Reply> {
    const packet = new Uint8Array(8 + data.length);
    const view = new DataView(packet.buffer);
    view.setUint8(1, op);
    view.setUint16(2, data.length, true);
    view.setUint32(4, checksum, true);
    packet.set(data, 8);
    await this.link.write(slip(packet));
    const deadline = Date.now() + timeout;
    for (;;) {
      const reply = await this.packet(deadline - Date.now());
      if (!reply) throw new Refused(`no answer to command 0x${op.toString(16)}`);
      // Boot messages and late sync answers arrive too.
      if (reply.length < 8 + STATUS_BYTES || reply[0] !== 1 || reply[1] !== op) continue;
      const status = reply.length - STATUS_BYTES;
      if (reply[status] !== 0) throw new Refused(`command 0x${op.toString(16)} failed`);
      const value = new DataView(reply.buffer, reply.byteOffset).getUint32(4, true);
      return { value, data: reply.subarray(8, status) };
    }
  }

  private async packet(timeout: number): Promise<Uint8Array | null> {
    const deadline = Date.now() + timeout;
    while (this.packets.length === 0) {
      if (this.link.lost) throw new PortLost();
      const left = deadline - Date.now();
      if (left <= 0) return null;
      let timer: ReturnType<typeof setTimeout> | undefined;
      await Promise.race([
        new Promise<void>((done) => (this.arrived = done)),
        this.link.gone,
        new Promise<void>((done) => (timer = setTimeout(done, left))),
      ]);
      clearTimeout(timer);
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
        this.escaped = false;
      } else if (this.frame) {
        if (this.escaped) this.frame.push(byte === ESC_END ? END : ESC);
        else if (byte !== ESC) this.frame.push(byte);
        this.escaped = byte === ESC;
        if (this.frame.length > MAX_FRAME) this.frame = null;
      }
    }
    this.arrived();
  }
}
