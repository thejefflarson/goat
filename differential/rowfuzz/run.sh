#!/bin/sh
# usage: run.sh <extracted goat_infer.ml> <work dir>
#
# Builds the row fuzzer against the extracted W and against four mutants of it
# that undo the fixes of plan stages 7.8cc, 7.8cd, 7.8ce and 7.8cg, then runs the
# checks of stage 7.8cf. The mutant runs keep the oracle from going blind: each
# mutant must fail on its own pinned example.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
src=$1
work=$2
rm -rf "$work"
mkdir -p "$work"
python3 "$here/instr.py" "$src" "$work"
for v in cur m_cc m_cd m_ce m_fl; do
  cp "$here/fuzz.ml" "$work/$v/"
  (cd "$work/$v" && ocamlfind ocamlopt -w -a -package unix -linkpkg goat_infer.ml fuzz.ml -o fuzz)
done

step() { printf -- '--- rowfuzz: %s\n' "$1"; }

step "pinned examples on W"
"$work/cur/fuzz" -pinned

step "mutant self-test"
"$work/m_cc/fuzz" -pinned -only cc -expect INCOMPLETE
# The oracle needs a larger search budget to find this example's unifier.
"$work/m_cd/fuzz" -pinned -only cd -expect INCOMPLETE -budget 2000000
"$work/m_ce/fuzz" -pinned -only ce-type,ce-row -expect INCOMPLETE

step "random inputs under the full ld"
"$work/cur/fuzz" -seed 1 -n 20000 -ld full -q

step "the full ld at W's internal calls on the fresh-tail example"
"$work/cur/fuzz" -pinned -calls -only fl -expect ld_held
"$work/m_fl/fuzz" -pinned -calls -only fl -expect ld_broken

step "the full ld at W's internal calls on random inputs"
"$work/cur/fuzz" -preserve -seed 1 -n 20000
