// Writes the firmware and a program to an ESP32-C3 and follows its console
// (ADR 0053). No DOM, so the tests drive it with a fake port.
//
// The reset sequences are esptool's: `usb_jtag_bootloader_reset` and
// `hard_reset` of
// https://github.com/espressif/esp-pylib/blob/master/esp_pylib/serial_reset.py
// and `ClassicReset` of
// https://github.com/espressif/esptool-js/blob/main/src/reset.ts (2026-12-30).
// esptool reopens a port that drops during a reset (`ResetStrategy.__call__`,
// https://github.com/espressif/esptool/blob/master/esptool/reset.py), as this
// does with a granted port (https://developer.chrome.com/docs/capabilities/serial).
import {
  Failure,
  NO_DOWNLOAD_MODE,
  PORT_BUSY,
  PORT_DID_NOT_RETURN,
  PortLost,
  UNPLUGGED,
  WRONG_CHIP,
} from "./failure.ts";
import { REGION_ADDRESS, moduleRegion } from "./region.ts";
import { Rom } from "./rom.ts";
import { Link, type Port, type Serial } from "./serial.ts";

const ESPRESSIF_VENDOR = 0x303a;
const USB_SERIAL_JTAG_PRODUCT = 0x1001;
const ESP32_C3 = 5;
const CHIPS: Record<number, string> = {
  2: "an ESP32-S2",
  9: "an ESP32-S3",
  12: "an ESP32-C2",
  13: "an ESP32-C6",
  16: "an ESP32-H2",
};

export interface Timing {
  // How long each sync waits for an answer, and how many follow each reset.
  syncWait: number;
  syncTries: number;
  resets: number;
  // How long a port that went away has to come back.
  returnWait: number;
}

export const TIMING: Timing = { syncWait: 250, syncTries: 8, resets: 4, returnWait: 8000 };

const sleep = (ms: number) => new Promise<void>((done) => setTimeout(done, ms));

const usesItsOwnUsb = (port: Port) => {
  const { usbVendorId, usbProductId } = port.getInfo();
  return usbVendorId === ESPRESSIF_VENDOR && usbProductId === USB_SERIAL_JTAG_PRODUCT;
};

async function open(port: Port): Promise<Link> {
  try {
    return await Link.open(port);
  } catch {
    throw new Failure(PORT_BUSY);
  }
}

// Opens `port` again, or the one other granted port of the same kind: a
// re-enumerated device can come back as a new object.
export async function reopen(serial: Serial, port: Port, timing: Timing): Promise<Link> {
  const { usbVendorId, usbProductId } = port.getInfo();
  for (const deadline = Date.now() + timing.returnWait; ; await sleep(100)) {
    const granted = await serial.getPorts();
    const alike = granted.filter((other) => {
      const info = other.getInfo();
      return other !== port && info.usbVendorId === usbVendorId && info.usbProductId === usbProductId;
    });
    for (const candidate of [port, ...(alike.length === 1 ? alike : [])]) {
      try {
        return await Link.open(candidate);
      } catch {
        // Not back yet.
      }
    }
    if (Date.now() >= deadline) throw new Failure(PORT_DID_NOT_RETURN);
  }
}

async function resetIntoLoader(link: Link): Promise<void> {
  const terminal = (dataTerminalReady: boolean) => link.signals({ dataTerminalReady });
  const request = (requestToSend: boolean) => link.signals({ requestToSend });
  if (usesItsOwnUsb(link.port)) {
    await request(false);
    await terminal(false);
    await sleep(100);
    await terminal(true);
    await request(false);
    await sleep(100);
    await request(true);
    await terminal(false);
    await request(true);
    await sleep(100);
    await terminal(false);
    await request(false);
  } else {
    await link.signals({ dataTerminalReady: false, requestToSend: true });
    await sleep(100);
    await link.signals({ dataTerminalReady: true, requestToSend: false });
    await sleep(50);
    await link.signals({ dataTerminalReady: false, requestToSend: false });
  }
}

// Restarts the chip into what its flash holds.
async function hardReset(link: Link): Promise<void> {
  await link.signals({ dataTerminalReady: false });
  await link.signals({ requestToSend: true });
  await sleep(200);
  await link.signals({ requestToSend: false });
  await sleep(200);
}

// The open link and the loader that answers on it. A port that drops during a
// reset is reopened and synced with before the chip is reset again.
async function enterDownloadMode(serial: Serial, port: Port, timing: Timing): Promise<{ link: Link; rom: Rom }> {
  let link = await open(port);
  try {
    for (let attempt = 0; attempt < timing.resets; attempt++) {
      try {
        if (!link.lost) await resetIntoLoader(link);
        const rom = new Rom(link);
        if (await rom.sync(timing.syncTries, timing.syncWait)) return { link, rom };
      } catch (error) {
        if (!(error instanceof PortLost)) throw error;
        await link.close();
        link = await reopen(serial, link.port, timing);
        const rom = new Rom(link);
        if (await rom.sync(timing.syncTries, timing.syncWait).catch(() => false)) return { link, rom };
      }
    }
    throw new Failure(NO_DOWNLOAD_MODE);
  } catch (error) {
    await link.close();
    throw error;
  }
}

export interface Progress {
  step(text: string): void;
  // How much of the current write is done, from 0 to 1.
  done(part: number): void;
}

// The board's console after a flash, followed across resets that drop the port.
export class BoardConsole {
  private link: Link;
  private stopped = false;
  private readonly serial: Serial;
  private readonly listener: (bytes: Uint8Array) => void;
  private readonly timing: Timing;
  // Settles when the board is gone for good, with why, or on `stop`.
  readonly ended: Promise<string | null>;

  constructor(serial: Serial, link: Link, listener: (bytes: Uint8Array) => void, timing: Timing) {
    this.serial = serial;
    this.link = link;
    this.listener = listener;
    this.timing = timing;
    link.listener = listener;
    this.ended = this.follow();
  }

  private async follow(): Promise<string | null> {
    for (;;) {
      await Promise.race([this.link.gone, this.stopping]);
      if (this.stopped) return null;
      await this.link.close();
      try {
        this.link = await reopen(this.serial, this.link.port, this.timing);
      } catch {
        return "The board was disconnected.";
      }
      this.link.listener = this.listener;
      if (this.stopped) await this.link.close();
    }
  }

  private halt = () => {};
  private readonly stopping = new Promise<void>((done) => (this.halt = done));

  // Gives the port back, for another flash or another program to use.
  async stop(): Promise<void> {
    this.stopped = true;
    this.halt();
    await this.ended;
    await this.link.close();
  }
}

export async function flash(
  serial: Serial,
  port: Port,
  firmware: Uint8Array,
  module: Uint8Array,
  progress: Progress,
  listener: (bytes: Uint8Array) => void,
  timing: Timing = TIMING,
): Promise<BoardConsole> {
  progress.step("Putting the board into download mode");
  let { link, rom } = await enterDownloadMode(serial, port, timing);
  try {
    const chip = await rom.chipId();
    if (chip !== ESP32_C3) {
      throw new Failure(WRONG_CHIP(chip === null ? "not an ESP32-C3" : (CHIPS[chip] ?? "another chip")));
    }
    if (usesItsOwnUsb(link.port)) await rom.disableWatchdogs();
    await rom.attach();
    const writing = async (what: string, address: number, data: Uint8Array) => {
      progress.step(`Writing ${what}`);
      const wrote = await rom.write(address, data, (part) => progress.done(part));
      progress.step(wrote ? `Wrote and checked ${what} (${data.length} bytes)` : `The board already has ${what}`);
    };
    await writing("the firmware", 0, firmware);
    await writing("your program", REGION_ADDRESS, moduleRegion(module));
    progress.step("Restarting the board");
    link.listener = listener;
    try {
      await hardReset(link);
    } catch (error) {
      // What was written is checked, so a port lost here only needs reopening.
      if (!(error instanceof PortLost)) throw error;
    }
    return new BoardConsole(serial, link, listener, timing);
  } catch (error) {
    await link.close();
    if (error instanceof PortLost) throw new Failure(UNPLUGGED);
    throw error;
  }
}
