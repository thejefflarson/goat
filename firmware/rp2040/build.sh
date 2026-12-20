#!/usr/bin/env bash
# Builds the Adafruit Feather RP2040 firmware: the goat blink compiled for the
# rp2040 board plus WAMR's fast interpreter and the goat_board natives, as a UF2.
#
#   firmware/rp2040/build.sh [FILE.goat]
#
# Needs the thumbv6m-none-eabi Rust target, arm-none-eabi-gcc (it compiles WAMR
# and supplies newlib), picotool (uf2 convert only, no USB), and a built goat
# CLI (target/debug/goat). The toolchain lives once, in the primary checkout's
# gitignored pico-toolchain/; see the README.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
root="$(dirname "$(dirname "$here")")"
program="${1:-$root/examples/blink_feather.goat}"
out="$root/target/firmware/rp2040"
goat="${GOAT:-$root/target/debug/goat}"

common="$(cd "$root" && git rev-parse --path-format=absolute --git-common-dir)"
toolchain="${PICO_TOOLCHAIN:-$(dirname "$common")/pico-toolchain}"
[ -d "$toolchain/arm/bin" ] && export PATH="$toolchain/arm/bin:$PATH"
picotool="${PICOTOOL:-$toolchain/picotool/picotool/picotool}"
command -v picotool >/dev/null && picotool="$(command -v picotool)"

mkdir -p "$out"
"$goat" build --wasm "$program" --target embedded --board rp2040 -o "$out/program.wasm"
(cd "$here" && GOAT_WASM="$out/program.wasm" cargo build --release)
cp "$here/target/thumbv6m-none-eabi/release/goat_rp2040" "$out/goat_rp2040.elf"
"$picotool" uf2 convert "$out/goat_rp2040.elf" "$out/goat_rp2040.uf2" --family rp2040
arm-none-eabi-size -A "$out/goat_rp2040.elf" | grep -E "^\.(text|rodata|data|bss)"
echo "built $out/goat_rp2040.uf2"
