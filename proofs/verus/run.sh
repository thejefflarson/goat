#!/bin/bash
# Verifies unify/src/lib.rs with the pinned Verus (see PINS, install.sh).
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
. "$here/PINS"
case "$(uname -s)-$(uname -m)" in
Darwin-arm64) platform=arm64-macos ;;
Darwin-x86_64) platform=x86-macos ;;
Linux-aarch64 | Linux-arm64) platform=arm64-linux ;;
*) platform=x86-linux ;;
esac
verus=${VERUS_HOME:-$here/../../verus-toolchain}/verus-$platform/verus
RUSTUP_TOOLCHAIN=$VERUS_RUSTC exec "$verus" --crate-type=lib --edition=2024 "$here/../../unify/src/lib.rs" "$@"
