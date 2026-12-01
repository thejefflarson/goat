#!/usr/bin/env bash
# Translate proofs/aeneas/toy with Charon and Aeneas and compile the result on Rocq next
# to metalib, printing wall time and peak RSS per step.
#   scripts/aeneas-toy.sh            compile against the patched Primitives.v
#   PATCHED=0 scripts/aeneas-toy.sh  compile against Aeneas's Primitives.v as shipped
# Needs scripts/aeneas-toolchain.sh to have run, and a rocq-9 opam switch under
# $OPAMROOT (default /coq-toolchain).
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
dir=${AENEAS_TOOLCHAIN:-$root/aeneas-toolchain}
build=$dir/toy-build
toy=$root/proofs/aeneas/toy
export OPAMROOT=${OPAMROOT:-/coq-toolchain}
# shellcheck source=/dev/null
. "$dir/env.sh"

tf=$(mktemp)
trap 'rm -f "$tf"' EXIT
case "$(uname -s)" in
  Darwin) flags=-l; keep='real|maximum resident' ;;
  *) flags=-v; keep='Elapsed|Maximum resident' ;;
esac
timed() {
  local rc=0
  /usr/bin/time "$flags" -o "$tf" "$@" || rc=$?
  grep -E "$keep" "$tf" >&2 || true
  return $rc
}
rocq() { timed opam exec --switch=rocq-9 -- rocq compile -Q . "" "$@"; }

rm -rf "$build"
mkdir -p "$build" "$toy/rocq"

echo "== charon"
(cd "$toy" && timed charon cargo --preset=aeneas --dest-file "$build/toy.llbc")

echo "== aeneas"
timed aeneas -backend coq -use-fuel -dest "$toy/rocq" "$build/toy.llbc" 2>&1 | grep -v "Primitives file\|copy it" || true

# The generated file imports the library and the module of the same name; Rocq 9 also has
# a Corelib result type, so the module has to be named in full to win name resolution.
sed -i.bak 's/^Import Primitives\.$/Import Primitives.Primitives./' "$toy/rocq/Toy.v"
rm -f "$toy/rocq/Toy.v.bak"

cp "$dir/backends/coq/Primitives.v" "$toy/rocq/Toy.v" "$toy/ToyProofs.v" "$build/"
if [ "${PATCHED:-1}" = 1 ]; then
  (cd "$build" && patch -s Primitives.v < "$root/proofs/aeneas/Primitives.patch")
fi

cd "$build"
for f in Primitives Toy ToyProofs; do
  echo "== rocq compile $f.v"
  rocq "$f.v" > "$f.log" 2>&1 || { cat "$f.log"; exit 1; }
  grep -v -E '^\[|^Warning|^File|^Use |^for compat|^at level|^at next' "$f.log" || true
  echo "warnings: $(grep -c '^Warning' "$f.log" || true)"
done
