#!/usr/bin/env bash
# Builds the Adafruit Feather RP2040 firmware: the goat blink compiled for the
# rp2040 board, WAMR's fast interpreter, and the board natives, as a .uf2.
#
#   firmware/rp2040/build.sh [FILE.goat]
#
# Needs arm-none-eabi-gcc on PATH, PICO_SDK_PATH (a pico-sdk checkout with the
# tinyusb submodule), cmake and a built goat CLI (target/debug/goat). See the
# README for the pinned versions and pico-toolchain/, which holds them in-repo.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
root="$(dirname "$(dirname "$here")")"
program="${1:-$root/examples/blink_feather.goat}"
out="$root/target/firmware/rp2040"
goat="${GOAT:-$root/target/debug/goat}"

# The toolchain lives once, in the primary checkout, so every worktree shares it.
common="$(cd "$root" && git rev-parse --path-format=absolute --git-common-dir)"
toolchain="${PICO_TOOLCHAIN:-$(dirname "$common")/pico-toolchain}"
if [ -d "$toolchain/arm/bin" ]; then
  export PATH="$toolchain/arm/bin:$PATH"
  export PICO_SDK_PATH="${PICO_SDK_PATH:-$toolchain/sdk}"
fi
: "${PICO_SDK_PATH:?set PICO_SDK_PATH to a pico-sdk checkout}"

mkdir -p "$out"
"$goat" build "$program" --target embedded --board rp2040 -o "$out/program.wasm"
cmake -S "$here" -B "$out/cmake" -DGOAT_WASM="$out/program.wasm" -DCMAKE_BUILD_TYPE=MinSizeRel
cmake --build "$out/cmake" -j "${JOBS:-1}"
cp "$out/cmake/goat_rp2040.uf2" "$out/goat_rp2040.uf2"
arm-none-eabi-size "$out/cmake/goat_rp2040.elf"
echo "built $out/goat_rp2040.uf2"
