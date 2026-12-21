import assert from "node:assert/strict";
import test from "node:test";
import { editBetween, utf16Offsets } from "./offsets.ts";

test("ASCII offsets are unchanged", () => {
  const index = utf16Offsets("abc");
  assert.deepEqual([0, 1, 2, 3].map(index), [0, 1, 2, 3]);
});

test("a multi-byte character is one UTF-16 unit, or two when astral", () => {
  // a is 1 byte, é 2, 日 3, 😀 4 (and two UTF-16 units).
  const index = utf16Offsets("aé日😀b");
  assert.deepEqual([0, 1, 3, 6, 10, 11].map(index), [0, 1, 2, 3, 5, 6]);
});

test("offsets past the end clamp to the end", () => {
  assert.equal(utf16Offsets("é")(99), 1);
  assert.equal(utf16Offsets("")(5), 0);
});

// The shared start and end by the plain character loop, which the chunked comparison must equal.
function plain(before: string, after: string) {
  const shortest = Math.min(before.length, after.length);
  let from = 0;
  while (from < shortest && before[from] === after[from]) from++;
  let tail = 0;
  while (tail < shortest - from && before[before.length - 1 - tail] === after[after.length - 1 - tail]) tail++;
  return { from, to: before.length - tail, length: after.length - tail - from };
}

test("editBetween agrees with a character loop across chunk boundaries", () => {
  let seed = 7;
  const next = (n: number) => ((seed = (seed * 1103515245 + 12345) % 2147483648), seed % n);
  const alphabet = ["a", "b", "\n", "\u00e9", "\u{1f600}"];
  for (let round = 0; round < 200; round++) {
    const base = Array.from({ length: next(7000) }, () => alphabet[next(alphabet.length)]).join("");
    const at = next(base.length + 1);
    const cut = next(Math.min(5, base.length - at + 1));
    const insert = Array.from({ length: next(4) }, () => alphabet[next(alphabet.length)]).join("");
    const after = base.slice(0, at) + insert + base.slice(at + cut);
    assert.deepEqual(editBetween(base, after), plain(base, after), `round ${round}`);
    assert.deepEqual(editBetween(after, base), plain(after, base), `round ${round} reversed`);
  }
});
