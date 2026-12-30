// Why flashing stopped, in words for the person at the keyboard. Each says
// what to do next.
export class Failure extends Error {}

// The port stopped working: unplugged, or gone for a reset.
export class PortLost extends Error {
  constructor() {
    super("the serial port was lost");
  }
}

export const UNSUPPORTED =
  "This browser cannot talk to serial ports. Use Chrome or Edge on a computer (or Firefox 151 or later), " +
  "and open the page from http://localhost.";

export const NO_PORT =
  'No port was chosen. Click Flash again and pick the board, listed as "USB JTAG/serial debug unit".';

export const PORT_BUSY =
  "The port is busy or cannot be opened. Close whatever else is using it (espflash monitor, a serial terminal, " +
  "another tab of this page), or unplug the board and plug it back in, then try again. " +
  "On Linux your user may need to be in the dialout group.";

export const NO_DOWNLOAD_MODE =
  "The board did not go into download mode, where it can be flashed. Put it there by hand: hold the BOOT button, " +
  "press and release RESET, let go of BOOT, then click Flash again.";

export const PORT_DID_NOT_RETURN =
  "The board's port went away when it was reset and did not come back. Unplug the board, plug it back in, " +
  "and click Flash again.";

export const UNPLUGGED =
  "The board was disconnected while it was being flashed. Plug it back in and click Flash again: " +
  "whatever was half written is written again. If it does not answer, hold BOOT, press and release RESET, " +
  "let go of BOOT, then click Flash.";

export const NOT_VERIFIED =
  "The board's flash does not hold what was sent, so the write failed. Click Flash again. " +
  "If it fails again, try another USB cable or port.";

export const WRONG_CHIP = (found: string) =>
  `This board is ${found}, and this page flashes only the ESP32-C3. Nothing was written.`;

export const REFUSED = (what: string) =>
  `The board would not ${what}. Unplug it, plug it back in, and click Flash again.`;

export const TOO_BIG = (bytes: number, limit: number) =>
  `This program is too big for this board: it compiles to ${bytes} bytes and the board holds ${limit}. ` +
  "Nothing was written.";
