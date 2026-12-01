#!/bin/bash
# Installs the pinned Verus release (with its bundled Z3) and its rustc.
# Usage: proofs/verus/install.sh [install-dir]   (default: <repo>/verus-toolchain)
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$here/../.." && pwd)
dest=${1:-${VERUS_HOME:-$repo/verus-toolchain}}
# shellcheck source=PINS
. "$here/PINS"

case "$(uname -s)-$(uname -m)" in
Darwin-arm64) platform=arm64-macos ;;
Darwin-x86_64) platform=x86-macos ;;
Linux-aarch64 | Linux-arm64) platform=arm64-linux ;;
Linux-x86_64) platform=x86-linux ;;
*) echo "unsupported platform $(uname -s)-$(uname -m)" >&2; exit 1 ;;
esac
want_var=VERUS_SHA256_${platform//-/_}
want=${!want_var}

zip=verus-$VERUS_VERSION-$platform.zip
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
curl -fsSL -o "$work/$zip" \
  "https://github.com/verus-lang/verus/releases/download/$VERUS_TAG/$zip"
got=$(shasum -a 256 "$work/$zip" | cut -d' ' -f1)
if [ "$got" != "$want" ]; then
  echo "sha256 mismatch for $zip: got $got, pinned $want" >&2
  exit 1
fi

rm -rf "$dest"
mkdir -p "$dest"
unzip -q "$work/$zip" -d "$dest"
bin="$dest/verus-$platform"
if [ -f "$bin/macos_allow_gatekeeper.sh" ]; then
  "$bin/macos_allow_gatekeeper.sh" >/dev/null 2>&1 || true
fi

rustup toolchain install "$VERUS_RUSTC" --profile minimal -c rustc-dev -c llvm-tools
echo "Verus installed. Run with:"
echo "  RUSTUP_TOOLCHAIN=$VERUS_RUSTC $bin/verus <file.rs>"
