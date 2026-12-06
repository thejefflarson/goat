#!/usr/bin/env bash
# Runs the c3 build under Espressif's QEMU and fails unless the program printed
# its line and left no live allocations.
#
#   firmware/esp32/qemu.sh
#
# Needs qemu-system-riscv32 with the esp32c3 machine (idf_tools.py install
# qemu-riscv32 puts it under ~/.espressif/tools/qemu-riscv32).
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
root="$(dirname "$(dirname "$here")")"
"$here/build.sh" c3 2 uart

qemu="$(command -v qemu-system-riscv32 || true)"
if ! "${qemu:-false}" -M help 2>/dev/null | grep -q esp32c3; then
  qemu="$(ls "$HOME"/.espressif/tools/qemu-riscv32/*/qemu/bin/qemu-system-riscv32 | tail -1)"
fi

log="$(mktemp)"
trap 'rm -f "$log"' EXIT
timeout "${QEMU_SECONDS:-20}" "$qemu" -M esp32c3 -nographic -m 4M \
  -global driver=timer.esp32c3.timg,property=wdt_disable,value=true \
  -drive "file=$root/target/firmware/esp32c3/goat_esp32.bin,if=mtd,format=raw" \
  -nic none >"$log" 2>&1 || true
grep '^goat:\|^blinking' "$log" | head -8
grep -q '^goat: first run Ok(0)' "$log"
