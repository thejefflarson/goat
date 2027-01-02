// An ESP32-C3 behind a Web Serial port, as far as flash.test.ts needs one: the
// ROM loader's protocol over a 4 MB flash, the reset lines, and the faults a
// real one can show.
import { createHash } from "node:crypto";
import { slip } from "./rom.ts";
import type { Port, Serial, Signals } from "./serial.ts";

export interface Faults {
  busy?: boolean;
  // The lines do nothing, so the chip stays in the program.
  noDownloadMode?: boolean;
  // Each reset takes the port off the bus for this long.
  dropOnReset?: number;
  // The board is pulled out when this data block arrives.
  unplugAtBlock?: number;
  // Writes store something other than what was sent.
  corrupt?: boolean;
  // Null is a chip without GET_SECURITY_INFO.
  chip?: number | null;
}

const OP = { begin: 2, data: 3, sync: 8, writeReg: 9, readReg: 10, params: 11, attach: 13, md5: 19, security: 20 };

const lost = () => new DOMException("The device has been lost.", "NetworkError");

export class FakeBoard {
  readonly flash = new Uint8Array(4 * 1024 * 1024).fill(0xff);
  readonly registers = new Map<number, number>();
  readonly written: number[] = [];
  readonly faults: Faults;
  mode: "program" | "loader" = "program";
  plugged = true;
  console = "goat: boot\r\nhello from goat\r\n";
  private terminal = false;
  private request = false;
  private latched = false;
  private away = 0;
  port: FakePort;
  // The ports the page was granted, as `getPorts` lists them.
  granted: FakePort[];
  // Whether a board that comes back does so as a new port object.
  renumbers = false;

  constructor(faults: Faults = {}, info = { usbVendorId: 0x303a, usbProductId: 0x1001 }) {
    this.faults = faults;
    this.port = new FakePort(this, info);
    this.granted = [this.port];
  }

  get serial(): Serial {
    return {
      requestPort: async () => this.port,
      getPorts: async () => (this.present ? this.granted : []),
    };
  }

  get present(): boolean {
    return this.plugged && Date.now() >= this.away;
  }

  unplug(): void {
    this.plugged = false;
    this.port.drop();
  }

  drop(ms: number): void {
    this.away = Date.now() + ms;
    this.port.drop();
    if (this.renumbers) {
      this.port = new FakePort(this, this.port.getInfo());
      this.granted = [this.port];
    }
  }

  signals({ dataTerminalReady, requestToSend }: Signals): void {
    const released = this.request && requestToSend === false;
    this.terminal = dataTerminalReady ?? this.terminal;
    this.request = requestToSend ?? this.request;
    this.latched ||= this.terminal;
    if (!released) return;
    this.mode = this.latched && !this.faults.noDownloadMode ? "loader" : "program";
    this.latched = false;
    if (this.faults.dropOnReset) this.drop(this.faults.dropOnReset);
    else this.boot();
  }

  boot(): void {
    if (this.mode === "program") this.port.send(new TextEncoder().encode(this.console));
  }

  receive(packet: Uint8Array): void {
    if (this.mode !== "loader") return;
    const view = new DataView(packet.buffer, packet.byteOffset);
    const op = view.getUint8(1);
    const word = (i: number) => view.getUint32(8 + i * 4, true);
    let value = 0;
    let body = new Uint8Array();
    let failed = false;
    if (op === OP.security) {
      const chip = this.faults.chip === undefined ? 5 : this.faults.chip;
      if (chip === null) failed = true;
      else {
        body = new Uint8Array(20);
        new DataView(body.buffer).setUint32(12, chip, true);
      }
    } else if (op === OP.writeReg) this.registers.set(word(0), word(1));
    else if (op === OP.readReg) value = this.registers.get(word(0)) ?? 0x11;
    else if (op === OP.begin) {
      this.written.push(word(3));
      this.flash.fill(0xff, word(3), word(3) + word(0));
    } else if (op === OP.data) {
      const block = word(1);
      if (this.faults.unplugAtBlock === block) return this.unplug();
      const at = this.written.at(-1)! + block * 1024;
      this.flash.set(packet.subarray(24, 24 + word(0)), at);
      if (this.faults.corrupt) this.flash[at]! ^= 1;
    } else if (op === OP.md5) {
      const digest = createHash("md5").update(this.flash.subarray(word(0), word(0) + word(1))).digest("hex");
      body = new TextEncoder().encode(digest);
    }
    const reply = new Uint8Array(8 + body.length + 4);
    const out = new DataView(reply.buffer);
    out.setUint8(0, 1);
    out.setUint8(1, op);
    out.setUint16(2, body.length + 4, true);
    out.setUint32(4, value, true);
    reply.set(body, 8);
    reply[8 + body.length] = failed ? 1 : 0;
    this.port.send(slip(reply));
  }
}

export class FakePort implements Port {
  readable: ReadableStream<Uint8Array> | null = null;
  writable: WritableStream<Uint8Array> | null = null;
  private out: ReadableStreamDefaultController<Uint8Array> | null = null;
  private readonly board: FakeBoard;
  private readonly info: { usbVendorId: number; usbProductId: number };

  constructor(board: FakeBoard, info: { usbVendorId?: number; usbProductId?: number }) {
    this.board = board;
    this.info = info as { usbVendorId: number; usbProductId: number };
  }

  getInfo() {
    return this.info;
  }

  async open(): Promise<void> {
    if (this.board.faults.busy || !this.board.present || this.board.port !== this) {
      throw new DOMException("Failed to open serial port.", "NetworkError");
    }
    if (this.readable) throw new DOMException("The port is already open.", "InvalidStateError");
    this.readable = new ReadableStream({
      start: (controller) => {
        this.out = controller;
      },
      cancel: () => {
        this.out = null;
      },
    });
    let frame: number[] = [];
    let escaped = false;
    this.writable = new WritableStream({
      write: (chunk) => {
        for (const byte of chunk) {
          if (byte === 0xc0) {
            if (frame.length) this.board.receive(Uint8Array.from(frame));
            frame = [];
          } else if (byte === 0xdb) escaped = true;
          else {
            frame.push(escaped ? (byte === 0xdc ? 0xc0 : 0xdb) : byte);
            escaped = false;
          }
        }
      },
    });
  }

  async close(): Promise<void> {
    if (this.readable?.locked || this.writable?.locked) throw new TypeError("a stream is still locked");
    this.readable = this.writable = null;
    this.out = null;
  }

  async setSignals(signals: Signals): Promise<void> {
    if (!this.readable) throw lost();
    this.board.signals(signals);
  }

  send(bytes: Uint8Array): void {
    this.out?.enqueue(bytes);
  }

  drop(): void {
    this.out?.error(lost());
    this.out = null;
    this.readable = this.writable = null;
  }
}
