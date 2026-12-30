// The flash region firmware/esp32/src/stored.rs reads: magic, length and CRC-32
// (each four bytes, little-endian), then the module.
export const REGION_ADDRESS = 0x20_0000;
export const MAX_MODULE_BYTES = 32 * 1024;
const HEADER = 12;

export function crc32(bytes: Uint8Array): number {
  let crc = 0xffffffff;
  for (const byte of bytes) {
    crc ^= byte;
    for (let bit = 0; bit < 8; bit++) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
  }
  return ~crc >>> 0;
}

export function moduleRegion(module: Uint8Array): Uint8Array {
  if (module.length > MAX_MODULE_BYTES) {
    throw new Error(`the program is ${module.length} bytes and the board takes ${MAX_MODULE_BYTES}`);
  }
  const region = new Uint8Array(HEADER + module.length);
  region.set(new TextEncoder().encode("GOTM"));
  const view = new DataView(region.buffer);
  view.setUint32(4, module.length, true);
  view.setUint32(8, crc32(module), true);
  region.set(module, HEADER);
  return region;
}
