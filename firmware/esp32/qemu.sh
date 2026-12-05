#!/usr/bin/env bash
# Runs the c3 build under Espressif's QEMU (idf_tools.py install qemu-riscv32)
# and fails unless the program printed its line and live allocations read 0.
#
#   firmware/esp32/qemu.sh
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
idf="$here/build/esp32c3/idf"
flash="$idf/flash.bin"

python -m esptool --chip esp32c3 merge_bin --fill-flash-size 4MB -o "$flash" \
  --flash_mode dio --flash_freq 80m --flash_size 4MB \
  0x0 "$idf/bootloader/bootloader.bin" 0x8000 "$idf/partition_table/partition-table.bin" \
  0x10000 "$idf/goat_esp32.bin" >/dev/null

log="$(mktemp)"
trap 'rm -f "$log"' EXIT
timeout "${QEMU_SECONDS:-20}" qemu-system-riscv32 -M esp32c3 -nographic -m 4M \
  -global driver=timer.esp32c3.timg,property=wdt_disable,value=true \
  -drive "file=$flash,if=mtd,format=raw" -nic none >"$log" 2>&1 || true
grep '^goat-fw:\|^blinking' "$log"
grep -q '^goat-fw: PASS' "$log"
