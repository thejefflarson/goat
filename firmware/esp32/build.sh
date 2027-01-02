#!/usr/bin/env bash
# Builds the ESP32-C3 or ESP32-C6 firmware with a goat program compiled for that
# board, and merges it into a flashable image.
#
#   firmware/esp32/build.sh [--release] c3|c6 [LED_PIN] [jtag|uart] [probe-a|probe-b]
#
# Without --release the program is a wasm module in the image that WAMR
# interprets, the development build. With --release it is
# machine code: `goat build --target embedded --board` writes a RISC-V object
# and the firmware links it in, with no interpreter (goat_esp32_release.bin).
# That needs llc with the RISC-V target (`rustup component add llvm-tools`).
#
# $PROGRAM_WASM (without --release) is a module WAMR runs in place of the compiled
# program, for tests/atomics.wasm.
#
# $LOADER, if set (without --release), builds the image that runs whatever module
# is flashed at 0x200000 (src/stored.rs), with no program of its own and so no
# LED_PIN or goat CLI, as goat_esp32_loader.bin. web/flash uses it.
#
# $REHEARSAL, if set, builds a program with events to take scripted presses and to
# end, as qemu.sh needs.
#
# $PROGRAM_LL (with --release) is LLVM IR assembled in place of a goat program, for
# tests/atomics.ll. The program is examples/blink.goat (or $PROGRAM) with its pin 2 replaced by LED_PIN. The
# console is USB-Serial-JTAG (the board's USB port) unless `uart` is given, which
# is what qemu.sh uses. A probe (src/probe.rs) builds a bring-up image that runs
# no WAMR, as goat_esp32_<probe>.bin. Needs the riscv32imc and riscv32imac Rust targets, the
# Espressif riscv32-esp-elf toolchain on PATH (install it with ESP-IDF's
# install.sh or idf_tools.py), espflash, and a built goat CLI.
set -euo pipefail

release=0
if [ "${1:-}" = "--release" ]; then release=1; shift; fi
chip="${1:?usage: build.sh [--release] c3|c6 [LED_PIN] [jtag|uart]}"
led="${2:-2}"
console="${3:-jtag}"
probe="${4:-}"
features="$chip,$console${probe:+,$probe}"
image="goat_esp32${probe:+_${probe//-/_}}.bin"
if [ "$release" = 1 ]; then
  [ -z "$probe" ] || { echo "a probe image runs no program: drop --release" >&2; exit 2; }
  features="$chip,$console,native"
  image="goat_esp32_release.bin"
fi
[ -z "${REHEARSAL:-}" ] || features="$features,rehearsal"
if [ -n "${LOADER:-}" ]; then
  [ "$release" = 0 ] && [ -z "$probe" ] || { echo "the loader runs modules: drop --release and the probe" >&2; exit 2; }
  features="$features,loader"
  image="goat_esp32_loader.bin"
fi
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
sed "s/(2, /($led, /" "${PROGRAM:-$root/examples/blink.goat}" > "$out/blink.goat"
if [ -n "${LOADER:-}" ]; then
  (cd "$here" && cargo build --release --target "$rust_target" --features "$features")
elif [ "$release" = 1 ]; then
  if [ -n "${PROGRAM_LL:-}" ]; then
    llc="${GOAT_LLC:-$(ls "$(rustc --print sysroot)"/lib/rustlib/*/bin/llc | head -1)}"
    case "$chip" in c3) attrs=+m,+c,+zicsr,+zifencei ;; c6) attrs=+m,+a,+c,+zicsr,+zifencei ;; esac
    "$llc" -mtriple=riscv32-unknown-none-elf -mattr="$attrs" -target-abi=ilp32 -O2 \
      -filetype=obj "$PROGRAM_LL" -o "$out/program.o"
  else
    "$goat" build "$out/blink.goat" -o "$out/program.o" --target embedded --board "$chip"
  fi
  (cd "$here" && GOAT_OBJECT="$out/program.o" \
    cargo build --release --no-default-features --target "$rust_target" --features "$features")
else
  if [ -n "${PROGRAM_WASM:-}" ]; then
    cp "$PROGRAM_WASM" "$out/program.wasm"
  else
    "$goat" build --wasm "$out/blink.goat" -o "$out/program.wasm" --target embedded --board "$chip"
  fi
  (cd "$here" && GOAT_WASM="$out/program.wasm" \
    cargo build --release --target "$rust_target" --features "$features")
fi
elf="$here/target/$rust_target/release/goat_esp32"
espflash save-image --chip "$espflash_chip" --merge --flash-size 4mb "$elf" "$out/$image"
echo "built $out/$image"
