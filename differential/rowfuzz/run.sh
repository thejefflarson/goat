#!/bin/sh
# usage: run.sh <extracted goat_infer.ml> <work dir>
#
# Tests UnifierMostGeneral (proofs/Completeness/UnifierSpec.v) of W's unifier at the top level: the
# fuzzer runs W on small inputs and decides by brute force whether a witness in the
# admissibility class exists (INCOMPLETE if W refuses, NONPRINCIPAL if W's answer is not
# most general, UNSOUND if it does not unify).  It builds the fuzzer against the extracted W
# and against three mutants that undo fixes of plan stages 7.8cc, 7.8cd and 7.8ce; each
# mutant must fail on its own pinned example, which keeps the oracle from going blind.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
src=$1
work=$2
rm -rf "$work"
mkdir -p "$work"
python3 "$here/instr.py" "$src" "$work"
for v in cur m_cc m_cd m_ce; do
  cp "$here/fuzz.ml" "$work/$v/"
  (cd "$work/$v" && ocamlfind ocamlopt -w -a -package unix -linkpkg goat_infer.ml fuzz.ml -o fuzz)
done

step() { printf -- '--- rowfuzz: %s\n' "$1"; }

step "pinned examples on W"
"$work/cur/fuzz" -pinned -only cc,cd,ce-type,ce-row,fl,fpo,np1,fe1
"$work/cur/fuzz" -pinned -only ic1,sp1 -expect excluded_hco_fsw
# RowsAgree admits lc1's witness and W refuses it; MeetsAgree excludes the witness.
"$work/cur/fuzz" -pinned -only lc1 -agree -expect INCOMPLETE
"$work/cur/fuzz" -pinned -only lc1 -agree -meets -expect excluded_hco_fsw

step "mutant self-test"
"$work/m_cc/fuzz" -pinned -only cc -expect INCOMPLETE
# The oracle needs a larger search budget to find this example's unifier.
"$work/m_cd/fuzz" -pinned -only cd -expect INCOMPLETE -budget 2000000
"$work/m_ce/fuzz" -pinned -only ce-type,ce-row -expect INCOMPLETE

step "random inputs, RowsAgree class (hco without the scalar-clash disjunct)"
for seed in 1 2 3 4 5 6 7; do
  "$work/cur/fuzz" -seed "$seed" -n 20000 -agree -q
done

step "random inputs, one presence variable shared by every entry that has one"
for seed in 11 12 13 14 15 16 17; do
  "$work/cur/fuzz" -seed "$seed" -n 20000 -agree -sharedpres -q
done

step "random inputs, the class's witnesses that meet MeetsAgree"
"$work/cur/fuzz" -seed 1 -n 20000 -agree -meetscount
