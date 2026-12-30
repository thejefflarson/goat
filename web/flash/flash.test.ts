import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";
import { md5 } from "./md5.ts";
import { MAX_MODULE_BYTES, crc32, moduleRegion } from "./region.ts";
import { slip } from "./rom.ts";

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
  assert.throws(() => moduleRegion(new Uint8Array(MAX_MODULE_BYTES + 1)), /the board takes/);
});

test("slip escapes its frame and escape bytes", () => {
  assert.deepEqual([...slip(Uint8Array.of(1, 0xc0, 0xdb, 2))], [0xc0, 1, 0xdb, 0xdc, 0xdb, 0xdd, 2, 0xc0]);
});
