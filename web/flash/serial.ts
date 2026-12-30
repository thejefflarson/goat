// What this needs of Web Serial (https://wicg.github.io/serial/), and one open
// port as a `Link`.
import { PortLost } from "./failure.ts";

export interface Signals {
  dataTerminalReady?: boolean;
  requestToSend?: boolean;
}

export interface Port {
  readonly readable: ReadableStream<Uint8Array> | null;
  readonly writable: WritableStream<Uint8Array> | null;
  getInfo(): { usbVendorId?: number; usbProductId?: number };
  open(options: { baudRate: number; bufferSize?: number }): Promise<void>;
  close(): Promise<void>;
  setSignals(signals: Signals): Promise<void>;
}

export interface Serial {
  requestPort(): Promise<Port>;
  getPorts(): Promise<Port[]>;
}

export const BAUD_RATE = 115200;

export class Link {
  // Takes each chunk the board sends.
  listener: (bytes: Uint8Array) => void = () => {};
  // Settles when the port stops working, though `close` was not called.
  readonly gone: Promise<void>;
  lost = false;
  readonly port: Port;
  private reader: ReadableStreamDefaultReader<Uint8Array> | null = null;
  private closing = false;
  private readonly pumped: Promise<void>;

  private constructor(port: Port) {
    this.port = port;
    let gone = () => {};
    this.gone = new Promise((done) => (gone = done));
    this.pumped = this.pump().then(() => {
      if (this.closing) return;
      this.lost = true;
      gone();
    });
  }

  static async open(port: Port): Promise<Link> {
    await port.open({ baudRate: BAUD_RATE, bufferSize: 64 * 1024 });
    return new Link(port);
  }

  async write(bytes: Uint8Array): Promise<void> {
    const writable = this.port.writable;
    if (this.lost || !writable) throw new PortLost();
    const writer = writable.getWriter();
    try {
      await writer.write(bytes);
    } catch {
      throw new PortLost();
    } finally {
      writer.releaseLock();
    }
  }

  async signals(signals: Signals): Promise<void> {
    try {
      await this.port.setSignals(signals);
    } catch {
      throw new PortLost();
    }
  }

  async close(): Promise<void> {
    this.closing = true;
    await this.reader?.cancel().catch(() => {});
    await this.pumped;
    // A lost port may already be closed, and then there is nothing to do.
    await this.port.close().catch(() => {});
  }

  // A port replaces `readable` after an error it recovers from, such as a
  // framing error, and has none once the device is gone.
  private async pump(): Promise<void> {
    while (!this.closing && this.port.readable) {
      const reader = this.port.readable.getReader();
      this.reader = reader;
      try {
        for (;;) {
          const { value, done } = await reader.read();
          if (done) return;
          this.listener(value);
        }
      } catch (error) {
        if ((error as Error).name === "NetworkError") return;
      } finally {
        reader.releaseLock();
      }
    }
  }
}
