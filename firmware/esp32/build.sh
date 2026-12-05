#!/usr/bin/env bash
# Builds the ESP-IDF firmware for a chip, with a goat program compiled for that
# board embedded in it.
#
#   firmware/esp32/build.sh c3|c6 [LED_PIN]
#
# Needs ESP-IDF 5.5 exported (IDF_PATH set; see README.md) and the goat CLI
# (cargo build --release -p goat_cli). The program is examples/blink.goat with
# its pin 2 replaced by LED_PIN when one is given.
set -euo pipefail

chip="${1:?usage: build.sh c3|c6 [LED_PIN]}"
led="${2:-2}"
here="$(cd "$(dirname "$0")" && pwd)"
root="$(dirname "$(dirname "$here")")"

case "$chip" in
  c3|c6) target="esp32$chip" ;;
  *) echo "unknown chip $chip" >&2; exit 2 ;;
esac

out="$here/build/$target"
mkdir -p "$out"
sed "s/(2, /($led, /" "$root/examples/blink.goat" > "$out/blink.goat"
"${GOAT:-$root/target/release/goat}" build "$out/blink.goat" \
  -o "$out/program.wasm" --target embedded --board "$chip"

GOAT_PROGRAM="$out/program.wasm" idf.py -C "$here" -B "$out/idf" \
  -DSDKCONFIG="$out/sdkconfig" -DIDF_TARGET="$target" \
  build
