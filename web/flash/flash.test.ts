import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";
import { FakeBoard, type Faults } from "./fake-board.fixture.ts";
import { NOT_VERIFIED, NO_DOWNLOAD_MODE, PORT_BUSY, PORT_DID_NOT_RETURN, UNPLUGGED } from "./failure.ts";
import { type Progress, type Timing, flash } from "./flasher.ts";
import { md5 } from "./md5.ts";
import { REGION_ADDRESS, crc32, moduleRegion } from "./region.ts";
import { slip } from "./rom.ts";
import { lines, verdict } from "./verdict.ts";

const TIMING: Timing = { syncWait: 40, syncTries: 2, resets: 2, returnWait: 1000 };
const FIRMWARE = Uint8Array.from({ length: 5000 }, (_, i) => (i * 7) & 0xff);
const PROGRAM = Uint8Array.from({ length: 3000 }, (_, i) => (i * 11) & 0xff);

const quiet: Progress = { step() {}, done() {} };

async function flashed(board: FakeBoard, program = PROGRAM) {
  let heard = "";
  const following = await flash(board.serial, board.port, FIRMWARE, program, quiet, (bytes) => {
    heard += new TextDecoder().decode(bytes);
  }, TIMING);
  return { following, heard: () => heard };
}

const at = (board: FakeBoard, address: number, length: number) => board.flash.slice(address, address + length);
const later = () => new Promise((done) => setTimeout(done, 50));

test("a blank board gets the firmware and the program, then runs", async () => {
  const board = new FakeBoard();
  const { following, heard } = await flashed(board);
  await later();
  assert.deepEqual(at(board, 0, FIRMWARE.length), FIRMWARE);
  assert.deepEqual(at(board, REGION_ADDRESS, PROGRAM.length + 12), moduleRegion(PROGRAM));
  assert.equal(board.mode, "program");
  assert.match(heard(), /hello from goat/);
  await following.stop();
});

test("a second program leaves the firmware alone", async () => {
  const board = new FakeBoard();
  await (await flashed(board)).following.stop();
  const second = Uint8Array.of(1, 2, 3);
  await (await flashed(board, second)).following.stop();
  assert.deepEqual(board.written, [0, REGION_ADDRESS, REGION_ADDRESS]);
  assert.deepEqual(at(board, REGION_ADDRESS, 15), moduleRegion(second));
});

test("over the chip's own USB the watchdogs are turned off first", async () => {
  const board = new FakeBoard();
  await (await flashed(board)).following.stop();
  assert.equal(board.registers.get(0x6000_8090), 0);
  assert.equal(board.registers.get(0x6000_80ac), 0x8000_0011);
  const bridged = new FakeBoard({}, { usbVendorId: 0x10c4, usbProductId: 0xea60 });
  await (await flashed(bridged)).following.stop();
  assert.equal(bridged.registers.size, 0);
});

test("a port that leaves the bus at each reset is reopened", async () => {
  for (const renumbers of [false, true]) {
    const board = new FakeBoard({ dropOnReset: 150 });
    board.renumbers = renumbers;
    const { following } = await flashed(board);
    assert.deepEqual(at(board, REGION_ADDRESS, PROGRAM.length + 12), moduleRegion(PROGRAM));
    assert.equal(board.mode, "program");
    await following.stop();
  }
});

test("the console follows the board across a reset, and says when it is gone", async () => {
  const board = new FakeBoard();
  const { following, heard } = await flashed(board);
  board.drop(150);
  await new Promise((done) => setTimeout(done, 400));
  board.console = "back again\n";
  board.boot();
  await later();
  assert.match(heard(), /back again/);
  board.unplug();
  assert.equal(await following.ended, "The board was disconnected.");
  await following.stop();
});

const fails = async (faults: Faults, message: string | RegExp) => {
  const board = new FakeBoard(faults);
  await assert.rejects(flashed(board), (error: Error) => {
    if (typeof message === "string") assert.equal(error.message, message);
    else assert.match(error.message, message);
    return true;
  });
  return board;
};

test("a busy port is said to be busy", async () => void (await fails({ busy: true }, PORT_BUSY)));

test("a board that stays in its program is told the button steps", async () => {
  await fails({ noDownloadMode: true }, NO_DOWNLOAD_MODE);
  assert.match(NO_DOWNLOAD_MODE, /BOOT.*RESET/);
});

test("another chip is refused before anything is written", async () => {
  const c6 = await fails({ chip: 13 }, /This board is an ESP32-C6, .* Nothing was written/);
  const esp32 = await fails({ chip: null }, /This board is not an ESP32-C3/);
  assert.deepEqual([c6.written, esp32.written], [[], []]);
});

test("a port that never comes back says so", async () => void (await fails({ dropOnReset: 60_000 }, PORT_DID_NOT_RETURN)));

test("a board pulled out midway says to flash again", async () => void (await fails({ unplugAtBlock: 2 }, UNPLUGGED)));

test("flash that does not hold what was sent fails verification", async () => void (await fails({ corrupt: true }, NOT_VERIFIED)));

test("console lines that need saying are told apart", () => {
  const told: (string | null)[] = [];
  const read = lines((line) => told.push(verdict(line)));
  read("goat: load fai");
  read("led WASM module load failed: allocate memory failed\r\nplain output\n");
  read("goat: instantiate failed failed: x\ngoat: the stored program is damaged: flash it again\n");
  assert.match(told[0]!, /too big for this board/);
  assert.equal(told[1], null);
  assert.match(told[2]!, /too big for this board/);
  assert.match(told[3]!, /Click Flash again/);
  assert.match(verdict("rst:0x15,boot:0x5 (DOWNLOAD(USB/UART0/1))waiting for download")!, /RESET/);
});

test("md5 agrees with node's across the padding boundaries", () => {
  for (const length of [0, 1, 55, 56, 63, 64, 65, 1000, 4096]) {
    const bytes = Uint8Array.from({ length }, (_, i) => (i * 31) & 0xff);
    assert.equal(md5(bytes), createHash("md5").update(bytes).digest("hex"), `${length} bytes`);
  }
});

test("a region is magic, length, zlib's CRC-32 and the module", () => {
  assert.equal(crc32(new TextEncoder().encode("123456789")), 0xcbf43926);
  const region = moduleRegion(Uint8Array.of(1, 2, 3));
  const view = new DataView(region.buffer);
  assert.equal(new TextDecoder().decode(region.subarray(0, 4)), "GOTM");
  assert.equal(view.getUint32(4, true), 3);
  assert.equal(view.getUint32(8, true), crc32(Uint8Array.of(1, 2, 3)));
  assert.deepEqual([...region.subarray(12)], [1, 2, 3]);
});

test("slip escapes its frame and escape bytes", () => {
  assert.deepEqual([...slip(Uint8Array.of(1, 0xc0, 0xdb, 2))], [0xc0, 1, 0xdb, 0xdc, 0xdb, 0xdd, 2, 0xc0]);
});
