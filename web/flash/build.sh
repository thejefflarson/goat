#!/usr/bin/env bash
# Assembles the flashing page into web/flash/site: the page, a compiler that
# knows the ESP32-C3, the loader firmware and the examples. It is not part of
# the editor and is never deployed with it (ADR 0053). Needs `npm ci` in web/
# and what firmware/esp32/build.sh needs for an image with no program.
#
#   web/flash/build.sh [jtag|uart]
#
# `uart` puts the console on UART0, which the tests' QEMU emulates.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
root="$(dirname "$(dirname "$here")")"
console="${1:-jtag}"
site="$here/site"

# A target directory of its own, so the editor never picks this compiler up.
cargo build --manifest-path "$root/Cargo.toml" -p goat_web --features board --release \
  --target wasm32-unknown-unknown --target-dir "$root/target/flash"
LOADER=1 "$root/firmware/esp32/build.sh" c3 2 "$console"

rm -rf "$site"
(cd "$here/.." && npx --no-install tsc -p flash/tsconfig.json)
mkdir -p "$site/examples"
cp "$here/index.html" "$site/"
cp "$root/target/flash/wasm32-unknown-unknown/release/goat_web.wasm" "$site/"
cp "$here/hello.goat" "$root/examples/board/rainbow.goat" "$root/examples/board/button_counter.goat" \
  "$root/examples/dict.goat" "$site/examples/"
# GPIO10 is the DevKit-RUST-2's red LED.
sed "s/(2, /(10, /" "$root/examples/blink.goat" >"$site/examples/blink.goat"
# The merged image is padded to the flash size, and the padding need not be
# sent. The program's region starts at REGION_ADDRESS (region.ts).
node -e '
  const { readFileSync, writeFileSync } = require("node:fs");
  const image = readFileSync(process.argv[1]);
  let end = image.length;
  while (image[end - 1] === 0xff) end--;
  end = (end + 3) & ~3;
  if (end > 0x200000) throw new Error(`the firmware is ${end} bytes and reaches the program at 0x200000`);
  writeFileSync(process.argv[2], image.subarray(0, end));
' "$root/target/firmware/esp32c3/goat_esp32_loader.bin" "$site/firmware.bin"
