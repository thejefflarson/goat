#!/usr/bin/env bash
# Translate the goat_unify crate with Charon and Aeneas into proofs/aeneas/unify/Unify.v
# and compile it, plus Goat_ott.v, UnifyProofs.v and UnifySound.v, on Rocq next to the patched Primitives.v, printing
# wall time and peak RSS per step.
#   scripts/aeneas-unify.sh                  translate and compile
#   NO_COMPILE=1 scripts/aeneas-unify.sh     translate only
# Needs scripts/aeneas-toolchain.sh to have run, and a rocq-9 opam switch under
# $OPAMROOT (default /coq-toolchain).
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
dir=${AENEAS_TOOLCHAIN:-$root/aeneas-toolchain}
build=$dir/unify-build
out=$root/proofs/aeneas/unify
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
mkdir -p "$build"

# `cfg(charon)` drops the derived Debug, PartialEq and Eq impls, which Aeneas cannot
# extract; the crate matches on enums instead of comparing them. `panic_in_cleanup` is an
# unwinding lang item that the model never calls.
echo "== charon"
touch "$root/unify/src/lib.rs"
(cd "$root/unify" && timed charon cargo --preset=aeneas --rustc-arg=--cfg=charon \
  --exclude core::panicking::panic_in_cleanup \
  --dest-file "$build/unify.llbc")

echo "== aeneas"
timed aeneas -backend coq -use-fuel -dest "$build" "$build/unify.llbc" 2>&1 | grep -v "Primitives file\|copy it" || true

# The generated file imports the library and the module of the same name; Rocq 9 also has
# a Corelib result type, so the module has to be named in full to win name resolution.
sed -i.bak 's/^Import Primitives\.$/Import Primitives.Primitives./' "$build/Unify.v"
# Aeneas has no model of `Vec::pop` or of `<[T]>::into_vec` (the `vec![]` macro) and declares
# them axioms; the patched Primitives.v defines both, so the declarations are dropped. It
# also declares the `MaybeUninit` type that `vec![]` mentions, which nothing refers to.
perl -0pi -e 's/\(\*\* \[alloc::(?:vec::\{alloc::vec::Vec<T>\}::pop|slice::\{\[T\]\}::into_vec)\].*?\n\.\n\n//gs; s/\(\*\* \[core::mem::maybe_uninit::MaybeUninit\].*?\nAxiom [^\n]*\n\n//s' "$build/Unify.v"
# Primitives.v's Clone record has a clone_from field that Aeneas omits from the impls it
# generates for derived Clone; every type here is Copy, so clone_from is the identity on
# its second argument, as in Primitives.v's own instances.
sed -i.bak 's/^\(  core_clone_Clone_clone := .*;\)$/\1\
  core_clone_Clone_clone_from := fun _ y => Ok y;/' "$build/Unify.v"
# For every function that loops, Aeneas takes a fuel argument `n` and then drops it: a loop
# body is defined over `n` but called without it, `loop` is not given `n`, and the loop state
# is bound as `fun ((a, b) : T)`, which Rocq does not parse (it wants `fun '(a, b)`). The patched Primitives.v's `loop`
# spends one unit of `n` per iteration.
sed -i.bak 's/^  loop$/  loop n/' "$build/Unify.v"
perl -0pi -e 's/(=>\s*\w+_loop\d*_body)(\s)/$1 n$2/g; s/\(fun \(\x27?\(([^()]*)\) : [^=]*?\)\s*=>/(fun \x27($1) =>/g' "$build/Unify.v"
# A loop that calls a function of the mutual recursion sits inside it as `with` members, and
# Rocq needs every recursive call to pass a smaller `n`. The loop and its body take `n0` and
# match it, so the `n` in their text is the predecessor.
perl -0pi -e 's/(\nwith store_\w+_loop\d+(?:_body)?\n  \()n( : nat\)(?:(?!\n\n\(\*\*).)*?:=\n)((?:(?!\n\n\(\*\*).)*)/$1n0$2  match n0 with\n  | O => Fail_ OutOfFuel\n  | S n =>\n$3\n  end/sg' "$build/Unify.v"
rm -f "$build/Unify.v.bak"
if grep -q '^Axiom' "$build/Unify.v"; then
  echo "Unify.v declares axioms" >&2
  exit 1
fi
cp "$build/Unify.v" "$out/Unify.v"

[ "${NO_COMPILE:-0}" = 1 ] && exit 0

cp "$dir/backends/coq/Primitives.v" "$out/UnifyProofs.v" "$out/UnifySound.v" "$root/proofs/Goat_ott.v" "$build/"
(cd "$build" && patch -s Primitives.v < "$root/proofs/aeneas/Primitives.patch")

cd "$build"
for f in Primitives Goat_ott Unify UnifyProofs UnifySound; do
  echo "== rocq compile $f.v"
  rocq "$f.v" > "$f.log" 2>&1 || { cat "$f.log"; exit 1; }
  grep -v -E '^\[|^Warning|^File|^Use |^for compat|^at level|^at next' "$f.log" || true
  echo "warnings: $(grep -c '^Warning' "$f.log" || true)"
done
