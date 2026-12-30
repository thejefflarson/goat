#!/usr/bin/env bash
# Assembles the prototype flasher into web/flash/site: the page, a compiler that
# knows the C3, and the loader firmware. Needs `npm ci` in web/ and what
# firmware/esp32/build.sh needs.
#
#   web/flash/build.sh [LED_PIN] [jtag|uart]
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
root="$(dirname "$(dirname "$here")")"
led="${1:-10}"
console="${2:-jtag}"

# A target directory of its own, so the shipped page never picks this wasm up.
cargo build --manifest-path "$root/Cargo.toml" -p goat_web --features board --release \
  --target wasm32-unknown-unknown --target-dir "$root/target/flash"
cargo build --manifest-path "$root/Cargo.toml" -p goat_cli
LOADER=1 "$root/firmware/esp32/build.sh" c3 "$led" "$console"

rm -rf "$here/site" "$here/dist"
(cd "$here/.." && npx --no-install tsc -p flash/tsconfig.json)
mkdir -p "$here/site"
cp -R "$here/dist/." "$here/site/"
cp "$here/index.html" "$here/site/"
cp "$root/target/flash/wasm32-unknown-unknown/release/goat_web.wasm" "$here/site/"
# The merged image is padded to the flash size, and the padding need not be sent.
node -e '
  const { readFileSync, writeFileSync } = require("node:fs");
  const image = readFileSync(process.argv[1]);
  let end = image.length;
  while (image[end - 1] === 0xff) end--;
  writeFileSync(process.argv[2], image.subarray(0, (end + 3) & ~3));
' "$root/target/firmware/esp32c3/goat_esp32_loader.bin" "$here/site/firmware.bin"
