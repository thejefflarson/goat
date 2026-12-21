#!/usr/bin/env bash
# Builds the Adafruit Feather RP2040 firmware with a goat program, as a UF2.
#
#   firmware/rp2040/build.sh [--release] [FILE.goat]
#
# Without --release the program is a wasm module that WAMR's fast interpreter
# runs (with the goat_board natives), the development build. With --release it is
# machine code: `goat build --target embedded --board rp2040` writes a Thumb-1
# object and the firmware links it in, with no interpreter (goat_rp2040_release.uf2).
# That needs llc with the ARM target (`rustup component add llvm-tools`).
#
# $PROGRAM_LL (with --release) is LLVM IR assembled in place of a goat program, for
# firmware/esp32/tests/atomics.ll.
#
# Needs the thumbv6m-none-eabi Rust target, picotool (uf2 convert only, no USB),
# and a built goat CLI (target/debug/goat). Without --release it also needs
# arm-none-eabi-gcc (it compiles WAMR and supplies newlib). The toolchain lives
# once, in the primary checkout's gitignored pico-toolchain/; see the README.
set -euo pipefail

release=0
if [ "${1:-}" = "--release" ]; then release=1; shift; fi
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
name=goat_rp2040
if [ "$release" = 1 ]; then
  name=goat_rp2040_release
  if [ -n "${PROGRAM_LL:-}" ]; then
    llc="${GOAT_LLC:-$(ls "$(rustc --print sysroot)"/lib/rustlib/*/bin/llc | head -1)}"
    "$llc" -mtriple=thumbv6m-none-eabi -mcpu=cortex-m0plus -float-abi=soft -O2 \
      -filetype=obj "$PROGRAM_LL" -o "$out/program.o"
  else
    "$goat" build --target embedded --board rp2040 "$program" -o "$out/program.o"
  fi
  (cd "$here" && GOAT_OBJECT="$out/program.o" \
    cargo build --release --no-default-features --features native)
else
  "$goat" build --wasm "$program" --target embedded --board rp2040 -o "$out/program.wasm"
  (cd "$here" && GOAT_WASM="$out/program.wasm" cargo build --release)
fi
cp "$here/target/thumbv6m-none-eabi/release/goat_rp2040" "$out/$name.elf"
"$picotool" uf2 convert "$out/$name.elf" "$out/$name.uf2" --family rp2040
arm-none-eabi-size -A "$out/$name.elf" | grep -E "^\.(text|rodata|data|bss)"
echo "built $out/$name.uf2"
