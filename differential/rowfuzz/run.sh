#!/bin/sh
# usage: run.sh <extracted goat_infer.ml> <work dir>
#
# Builds the row fuzzer against the extracted W and against six mutants of it
# that undo the fixes of plan stages 7.8cc, 7.8cd, 7.8ce, 7.8cg, 7.8ch and 7.8co, and one
# that skips the field call, then runs the checks of stages 7.8cf, 7.8cl, 7.8cw, 7.8dd, 7.8de, 7.8df, 7.8dh, 7.8di and 7.8dj. The mutant
# runs keep the oracle from going blind: each mutant must fail on its own pinned example.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
src=$1
work=$2
rm -rf "$work"
mkdir -p "$work"
python3 "$here/instr.py" "$src" "$work"
for v in cur m_cc m_cd m_ce m_fl m_dv m_fcd m_fcs er; do
  cp "$here/fuzz.ml" "$work/$v/"
  (cd "$work/$v" && ocamlfind ocamlopt -w -a -package unix -linkpkg goat_infer.ml fuzz.ml -o fuzz)
done

step() { printf -- '--- rowfuzz: %s\n' "$1"; }

step "pinned examples on W"
"$work/cur/fuzz" -pinned -only cc,cd,ce-type,ce-row,fl,fpo
"$work/cur/fuzz" -pinned -only dv-inc,dv-np -ld tail

step "mutant self-test"
"$work/m_cc/fuzz" -pinned -only cc -expect INCOMPLETE
# The oracle needs a larger search budget to find this example's unifier.
"$work/m_cd/fuzz" -pinned -only cd -expect INCOMPLETE -budget 2000000
"$work/m_ce/fuzz" -pinned -only ce-type,ce-row -expect INCOMPLETE
"$work/m_dv/fuzz" -pinned -only dv-inc -ld tail -expect INCOMPLETE
"$work/m_dv/fuzz" -pinned -only dv-np -ld tail -expect NONPRINCIPAL

step "random inputs under the full ld"
"$work/cur/fuzz" -seed 1 -n 20000 -ld full -q

step "RowsAgree: hco without the scalar-clash disjunct (ADR 0044, amendment 2026-12-11)"
for seed in 1 2 3 4 5 6 7; do
  "$work/cur/fuzz" -seed "$seed" -n 20000 -ld full -agree -q
done

step "the full ld at W's internal calls on the fresh-tail example"
"$work/cur/fuzz" -pinned -calls -only fl -expect ld_held
"$work/m_fl/fuzz" -pinned -calls -only fl -expect ld_broken

step "the full ld at W's internal calls on random inputs"
"$work/cur/fuzz" -preserve -seed 1 -n 20000

step "OneLabel and FieldClass at W's internal calls, and FsPresOut (stage 7.8cl)"
"$work/cur/fuzz" -presnest -onelabel -seed 1 -n 20000
"$work/cur/fuzz" -presnest -onelabel -fieldclass -seed 1 -n 20000
"$work/cur/fuzz" -pinned -fpo -only fpo -expect fpo_absent

step "the field call on normal forms (stage 7.8co)"
"$work/cur/fuzz" -pinned -fpo -only fcd -expect fpo_held_fc
"$work/m_fcd/fuzz" -pinned -fpo -only fcd -expect fpo_absent_fc

step "TRISA's carried premises at W's internal calls (stage 7.8cw)"
"$work/cur/fuzz" -steps -seed 1 -n 20000
"$work/cur/fuzz" -steppinned fc -only fcs -expect fcstep_held
"$work/m_fcs/fuzz" -steppinned fc -only fcs -expect fcstep_broken
# Hk, the kind's lacks before the cut, is refuted: W cuts first.
"$work/cur/fuzz" -steppinned rv -only hk -expect hk_fails
"$work/cur/fuzz" -steppinned rv -only hkd -expect hk_fails_cut_unit

step "HkD's cuts at W's variable leaves (stage 7.8db)"
# The -steps run above checks them on random inputs.  hkd: the cut p sits only below an
# entry read absent, so the leaf can re-choose it.  hkd2: there the re-choice breaks the
# full ld, which enters the field of an entry read absent.
"$work/cur/fuzz" -steppinned hkd -only hkd -expect hkd_rechosen
"$work/cur/fuzz" -steppinned hkd -only hkd2 -expect hkd_broken_ld
"$work/cur/fuzz" -pinned -calls -loopcut -only hkd3 -expect ld_held

step "full_oa, the ld the induction carries, and BoolLacks (stage 7.8dd)"
# full_oa is the full ld less the entries whose presence is a variable occurring only in
# fields of entries read absent.  Live, which does not enter those fields at all, is too
# weak as a premise: W refuses lv, which has a Live witness.
"$work/cur/fuzz" -pinned -ld live -only lv -expect INCOMPLETE
"$work/cur/fuzz" -pinned -ld full_oa -only lv -expect nold
# full_oa admits the unifiers dv-inc and dv-np need, which the full ld excludes.
"$work/cur/fuzz" -pinned -ld full_oa -only dv-inc,dv-np
"$work/m_dv/fuzz" -pinned -ld full_oa -only dv-inc -expect INCOMPLETE
"$work/m_dv/fuzz" -pinned -ld full_oa -only dv-np -expect NONPRINCIPAL
"$work/cur/fuzz" -ld full_oa -fieldclass -seed 1 -n 20000 -q
# -preserve also checks BoolLacks: every literal Bool entry's rest lacks its label.
"$work/cur/fuzz" -preserve -fieldclass -ld full_oa -seed 1 -n 20000
"$work/cur/fuzz" -preserve -loopcut -fieldclass -ld full_oa -seed 1 -n 20000
"$work/cur/fuzz" -steps -loopcut -fieldclass -ld full_oa -seed 1 -n 20000
"$work/cur/fuzz" -steppinned hkd -ld full_oa -only hkd,hkd2 -expect hkd_rechosen
"$work/cur/fuzz" -pinned -calls -loopcut -ld full_oa -only hkd3 -expect ld_held

step "the re-choice set O as a premise (stage 7.8de)"
# O cannot be arbitrary: with every presence atom skipped, full_oa is BoolLacks alone and
# admits oa's unifier, which W cannot reach.
"$work/cur/fuzz" -pinned -ld full_oa -oa_all -only oa -expect INCOMPLETE
"$work/cur/fuzz" -pinned -ld full_oa -only oa -expect nold
# W binds an atom of O to the presence of a live entry; full_oa still holds at its calls.
"$work/cur/fuzz" -pinned -ld full_oa -only ol
"$work/cur/fuzz" -pinned -calls -ld full_oa -only ol -expect ld_held

step "candidates for the premise on O (stage 7.8df)"
# (a): every re-choice of O's atoms keeps the witness a unifier. It excludes oa, and W is
# complete under it with O every presence atom, or a random set, on both generators.
"$work/cur/fuzz" -pinned -ld full_oa -oa_all -rechoose -only oa -expect nold
"$work/cur/fuzz" -ld full_oa -fieldclass -rechoose -oa_all -seed 1 -n 20000 -q
"$work/cur/fuzz" -ld full_oa -fieldclass -rechoose -oa_rand -olgen -budget 20000 -seed 1 -n 500 -q
# Neither (a) nor (a') survives: W binds an atom of O to a live atom read absent, and the
# next call's input breaks full_oa at every witness that agrees with the top-level one.
"$work/cur/fuzz" -pinned -calls -ld full_oa -only ol2 -expect ld_broken

step "HeadClashOnly as a congruence, and the form of ld the induction carries (stage 7.8dh)"
# Found by -olgen under the full ld: W unifies the fields of entries nested inside a dead
# field.  gsim joins those nested entries too, so HeadClashOnly excludes both witnesses.
"$work/cur/fuzz" -pinned -ld full -only np1 -expect ok_some
"$work/cur/fuzz" -pinned -ld full -only ic1 -expect excluded_hco_fsw
# The image-lacks form, which holds at ol2's call, is too weak as a premise: it admits oa.
"$work/cur/fuzz" -pinned -calls -ld il -only ol2 -expect ld_held
"$work/cur/fuzz" -pinned -ld il -only oa -expect INCOMPLETE
# Option (ii): the full ld at every call, and the HkD re-choice only in the bind leaves'
# conclusion.  -steps fails if no extension of a re-chosen leaf witness meets the full ld
# at the leaf's images; -preserve checks the full ld at the calls after a cut.
"$work/cur/fuzz" -pinned -calls -ld full -only ol2 -expect no_witness
"$work/cur/fuzz" -steppinned hkd -ld full -only hkd2 -expect hkd_broken_ld
"$work/cur/fuzz" -olgen -budget 20000 -ld full -fieldclass -seed 1 -n 300 -q
"$work/cur/fuzz" -olgen -budget 20000 -preserve -loopcut -fieldclass -ld full -seed 1 -n 300
"$work/cur/fuzz" -olgen -budget 20000 -steps -loopcut -fieldclass -ld full -seed 1 -n 300

step "stage 7.8di: the cut premise at the leaves, and the full ld after a re-choice"
# The -steps runs above check the leaves' syntactic cut premise (hid_check).  hkd4: W is
# complete and principal, but a cut atom the leaf re-chooses also sits under an absent
# entry the leaf does not cut, so the full ld breaks at the next call at every witness.
"$work/cur/fuzz" -pinned -ld full -loopcut -only hkd4
"$work/cur/fuzz" -pinned -calls -ld full -loopcut -only hkd4 -expect ld_broken

step "stage 7.8dj: W's bindings skip the field of a literally absent entry"
# W with that skip (the er variant of instr.py) is complete on lv and lvr, which W refuses,
# and on hkd4, and fe (the full ld less the lack of a literal Bool entry inside a dead
# field) holds at their internal calls.  fe1: fe is still not kept, because W unifies a
# dead field with a fresh variable.  fx3 and fx4 admit lvr, which W refuses.
"$work/er/fuzz" -pinned -ld fe -loopcut -fieldclass -only lv,lvr,hkd4
"$work/er/fuzz" -pinned -calls -ld fe -loopcut -fieldclass -only hkd4,lvr -expect ld_held
"$work/er/fuzz" -pinned -calls -ld fe -only fe1 -expect ld_broken
"$work/cur/fuzz" -pinned -ld fx3 -loopcut -fieldclass -only lvr -expect INCOMPLETE
"$work/cur/fuzz" -pinned -ld fx4 -loopcut -fieldclass -only lvr -expect INCOMPLETE
