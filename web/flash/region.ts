// The flash region firmware/esp32/src/stored.rs reads: magic, length and CRC-32
// (each four bytes, little-endian), then the module.
export const REGION_ADDRESS = 0x20_0000;
// The most the firmware can hold. A smaller program can still be too big for the
// board's memory, which only the board finds out.
export const MAX_MODULE_BYTES = 64 * 1024;
const HEADER = 12;

export function crc32(bytes: Uint8Array): number {
  let crc = 0xffffffff;
  for (const byte of bytes) {
    crc ^= byte;
    for (let bit = 0; bit < 8; bit++) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
  }
  return ~crc >>> 0;
}

export function moduleRegion(module: Uint8Array): Uint8Array<ArrayBuffer> {
  const region = new Uint8Array(HEADER + module.length);
  region.set(new TextEncoder().encode("GOTM"));
  const view = new DataView(region.buffer);
  view.setUint32(4, module.length, true);
  view.setUint32(8, crc32(module), true);
  region.set(module, HEADER);
  return region;
}
