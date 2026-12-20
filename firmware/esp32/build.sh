#!/usr/bin/env bash
# Builds the ESP32-C3 or ESP32-C6 firmware with a goat program compiled for that
# board, and merges it into a flashable image.
#
#   firmware/esp32/build.sh c3|c6 [LED_PIN] [jtag|uart] [probe-a|probe-b]
#
# The program is examples/blink.goat with its pin 2 replaced by LED_PIN. The
# console is USB-Serial-JTAG (the board's USB port) unless `uart` is given, which
# is what qemu.sh uses. A probe (src/probe.rs) builds a bring-up image that runs
# no WAMR, as goat_esp32_<probe>.bin. Needs the riscv32imc and riscv32imac Rust targets, the
# Espressif riscv32-esp-elf toolchain on PATH (install it with ESP-IDF's
# install.sh or idf_tools.py), espflash, and a built goat CLI.
set -euo pipefail

chip="${1:?usage: build.sh c3|c6 [LED_PIN] [jtag|uart]}"
led="${2:-2}"
console="${3:-jtag}"
probe="${4:-}"
features="$chip,$console${probe:+,$probe}"
image="goat_esp32${probe:+_${probe//-/_}}.bin"
here="$(cd "$(dirname "$0")" && pwd)"
root="$(dirname "$(dirname "$here")")"

case "$chip" in
  c3) rust_target=riscv32imc-unknown-none-elf; espflash_chip=esp32c3 ;;
  c6) rust_target=riscv32imac-unknown-none-elf; espflash_chip=esp32c6 ;;
  *) echo "unknown chip $chip" >&2; exit 2 ;;
esac

if ! command -v riscv32-esp-elf-gcc >/dev/null; then
  tools="$(ls -d "$HOME"/.espressif/tools/riscv32-esp-elf/*/riscv32-esp-elf/bin 2>/dev/null | tail -1)"
  [ -n "$tools" ] && export PATH="$tools:$PATH"
fi

out="$root/target/firmware/esp32$chip"
goat="${GOAT:-$root/target/debug/goat}"
mkdir -p "$out"
sed "s/(2, /($led, /" "$root/examples/blink.goat" > "$out/blink.goat"
"$goat" build --wasm "$out/blink.goat" -o "$out/program.wasm" --target embedded --board "$chip"

(cd "$here" && GOAT_WASM="$out/program.wasm" \
  cargo build --release --target "$rust_target" --features "$features")
elf="$here/target/$rust_target/release/goat_esp32"
espflash save-image --chip "$espflash_chip" --merge --flash-size 4mb "$elf" "$out/$image"
echo "built $out/$image"
