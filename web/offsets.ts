// goat_web reports positions as UTF-8 byte offsets; editors index UTF-16 code
// units. The returned function converts the former to the latter for `source`,
// clamping offsets past the end to the end.
export function utf16Offsets(source: string): (byteOffset: number) => number {
  // In ASCII the two count alike, and most programs are ASCII.
  if (!/[^\x00-\x7f]/.test(source)) return (byteOffset) => Math.min(byteOffset, source.length);
  const toIndex: number[] = [];
  let index = 0;
  for (const char of source) {
    const code = char.codePointAt(0)!;
    const bytes = code < 0x80 ? 1 : code < 0x800 ? 2 : code < 0x10000 ? 3 : 4;
    for (let i = 0; i < bytes; i++) toIndex.push(index);
    index += char.length;
  }
  toIndex.push(index);
  return (byteOffset) => toIndex[Math.min(byteOffset, toIndex.length - 1)];
}

// A change from one text to the next: `before.slice(from, to)` became `length` code units.
export interface Edit {
  from: number;
  to: number;
  length: number;
}

// Texts are compared a chunk at a time, because a character loop over a megabyte costs
// more than the rest of a keystroke while comparing slices is a memory comparison.
const CHUNK = 2048;

// The smallest single edit that turns `before` into `after`.
export function editBetween(before: string, after: string): Edit {
  const shortest = Math.min(before.length, after.length);
  let from = 0;
  while (from + CHUNK <= shortest && before.slice(from, from + CHUNK) === after.slice(from, from + CHUNK)) from += CHUNK;
  while (from < shortest && before.charCodeAt(from) === after.charCodeAt(from)) from++;
  const room = shortest - from;
  let tail = 0;
  while (
    tail + CHUNK <= room &&
    before.slice(before.length - tail - CHUNK, before.length - tail) === after.slice(after.length - tail - CHUNK, after.length - tail)
  ) {
    tail += CHUNK;
  }
  while (tail < room && before.charCodeAt(before.length - 1 - tail) === after.charCodeAt(after.length - 1 - tail)) tail++;
  return { from, to: before.length - tail, length: after.length - tail - from };
}
