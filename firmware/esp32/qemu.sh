#!/usr/bin/env bash
# Runs the c3 build under Espressif's QEMU and fails unless the program printed
# its line and left no live allocations. With --release it runs the machine-code
# build, with none of WAMR.
#
#   firmware/esp32/qemu.sh [--release]
#
# With PROGRAM_LL=tests/atomics.ll (and --release) it runs that IR in place of
# blink and fails unless the program's own lines match what the file documents:
# atomic operations on RV32IMC, which the board provides as `__atomic_*` calls.
#
# With PROGRAM_WASM=tests/atomics.wasm (and no --release) it runs that module
# under WAMR in place of blink, and fails unless it prints the numbers
# tests/atomics.wat documents: atomic operations on a shared memory.
#
# With PROGRAM=examples/tasks_stress.goat PROGRAM_PRINTS=900 it runs that program in place of
# blink and also fails unless it printed that line.
#
# With PROGRAM=tests/failed_task.goat PROGRAM_STOPS='a task failed' (and --release) it expects the
# program to stop with that trap instead.
#
# With PROGRAM=examples/board/button_counter.goat REHEARSAL=1 it sends the program
# ticks and scripted presses, then ends it, and fails unless it printed each of
# $PROGRAM_PRINTS (lines separated by `;`).
#
# Needs qemu-system-riscv32 with the esp32c3 machine (idf_tools.py install
# qemu-riscv32 puts it under ~/.espressif/tools/qemu-riscv32).
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
root="$(dirname "$(dirname "$here")")"
release="${1:-}"
image=goat_esp32.bin
[ "$release" = --release ] && image=goat_esp32_release.bin
"$here/build.sh" ${release:+"$release"} c3 2 uart

qemu="$(command -v qemu-system-riscv32 || true)"
if ! "${qemu:-false}" -M help 2>/dev/null | grep -q esp32c3; then
  qemu="$(ls "$HOME"/.espressif/tools/qemu-riscv32/*/qemu/bin/qemu-system-riscv32 | tail -1)"
fi

log="$(mktemp)"
trap 'rm -f "$log"' EXIT
timeout "${QEMU_SECONDS:-20}" "$qemu" -M esp32c3 -nographic -m 4M \
  -global driver=timer.esp32c3.timg,property=wdt_disable,value=true \
  -drive "file=$root/target/firmware/esp32c3/$image,if=mtd,format=raw" \
  -nic none >"$log" 2>&1 || true
grep '^goat:\|^blinking' "$log" | head -8
[ -z "${REHEARSAL:-}" ] || tr -d '\r' <"$log" | grep -v '^goat:' | tail -12
if [ -n "${PROGRAM_STOPS:-}" ]; then
  tr -d '\r' <"$log" | grep -q "^goat: trap: $PROGRAM_STOPS"
else
  grep -q '^goat: first run Ok(0)' "$log"
fi
if [ -n "${PROGRAM_PRINTS:-}" ]; then
  IFS=';' read -r -a lines <<<"$PROGRAM_PRINTS"
  for line in "${lines[@]}"; do
    tr -d '\r' <"$log" | grep -qx "$line" || { echo "missing line: $line" >&2; exit 1; }
  done
fi
if [ -n "${PROGRAM_WASM:-}" ]; then
  got="$(tr -d '\r' <"$log" | grep -E '^[0-9]+$' | head -12 | tr '\n' ' ')"
  echo "atomics: $got"
  [ "$got" = "3 3 2 1 0 5 13 4 7 7 7 9 " ]
fi
if [ -n "${PROGRAM_LL:-}" ]; then
  got="$(tr -d '\r' <"$log" | grep -E '^[0-9]+$' | head -9 | tr '\n' ' ')"
  echo "atomics: $got"
  [ "$got" = "3 3 2 1 0 10 7 0 1 " ]
fi
