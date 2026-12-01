#!/usr/bin/env bash
# Install the pinned Aeneas and Charon into a gitignored directory.
#   scripts/aeneas-toolchain.sh            -> <repo root>/aeneas-toolchain
#   AENEAS_TOOLCHAIN=/some/dir scripts/aeneas-toolchain.sh
# Result: $DIR/bin/{aeneas,charon,charon-driver}, $DIR/backends/coq/Primitives.v,
# and $DIR/env.sh, which puts bin/ on PATH and sets RUSTUP_TOOLCHAIN for charon.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
dir=${AENEAS_TOOLCHAIN:-$root/aeneas-toolchain}
# shellcheck source=../proofs/aeneas/PINS
. "$root/proofs/aeneas/PINS"

case "$(uname -s)-$(uname -m)" in
  Darwin-arm64) platform=macos_aarch64 ;;
  Linux-x86_64) platform=linux_x86_64 ;;
  *) echo "no prebuilt Aeneas for $(uname -s)-$(uname -m)" >&2; exit 1 ;;
esac
want=$(eval echo "\$AENEAS_SHA256_$platform")

sha256() { if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d' ' -f1; }

mkdir -p "$dir/bin" "$dir/backends/coq"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

if [ ! -x "$dir/bin/aeneas" ] || [ "$(cat "$dir/.aeneas-tag" 2>/dev/null)" != "$AENEAS_TAG" ]; then
  tarball="$work/aeneas.tar.gz"
  curl -fsSL -o "$tarball" "https://github.com/$AENEAS_REPO/releases/download/$AENEAS_TAG/aeneas-${platform//_/-}.tar.gz"
  got=$(sha256 "$tarball")
  [ "$got" = "$want" ] || { echo "sha256 mismatch for aeneas-$platform: got $got, pinned $want" >&2; exit 1; }
  mkdir "$work/x"
  tar -xzf "$tarball" -C "$work/x" aeneas libs backends/coq/Primitives.v
  rm -rf "$dir/bin/libs"
  cp -R "$work/x/libs" "$dir/bin/libs"
  install -m 755 "$work/x/aeneas" "$dir/bin/aeneas"
  install -m 644 "$work/x/backends/coq/Primitives.v" "$dir/backends/coq/Primitives.v"
  echo "$AENEAS_TAG" > "$dir/.aeneas-tag"
fi

# Aeneas states the Charon commit it needs; refuse a pin that disagrees.
wanted=$(curl -fsSL "https://raw.githubusercontent.com/$AENEAS_REPO/$AENEAS_COMMIT/charon-pin" | grep -E '^[0-9a-f]{40}$')
[ "$wanted" = "$CHARON_COMMIT" ] || { echo "CHARON_COMMIT $CHARON_COMMIT differs from Aeneas charon-pin $wanted" >&2; exit 1; }

if [ ! -x "$dir/bin/charon" ] || [ "$(cat "$dir/.charon-commit" 2>/dev/null)" != "$CHARON_COMMIT" ]; then
  src="$dir/charon-src"
  [ -d "$src/.git" ] || git clone -q "$CHARON_REPO" "$src"
  git -C "$src" checkout -q "$CHARON_COMMIT"
  [ "$(git -C "$src" rev-parse HEAD)" = "$CHARON_COMMIT" ]
  git -C "$src" submodule update -q --init --recursive
  # Charon's rust-toolchain lists extra targets and miri; the build needs only these.
  rustup toolchain install "$CHARON_NIGHTLY" --profile minimal \
    --component rustc-dev --component llvm-tools --component rust-src
  (cd "$src/charon" && RUSTUP_TOOLCHAIN=$CHARON_NIGHTLY cargo build --release -j 2)
  install -m 755 "$src/charon/target/release/charon" "$dir/bin/charon"
  install -m 755 "$src/charon/target/release/charon-driver" "$dir/bin/charon-driver"
  echo "$CHARON_COMMIT" > "$dir/.charon-commit"
fi

cat > "$dir/env.sh" <<ENV
export PATH="$dir/bin:\$PATH"
export RUSTUP_TOOLCHAIN=$CHARON_NIGHTLY
ENV
echo "installed: $dir (source $dir/env.sh)"
