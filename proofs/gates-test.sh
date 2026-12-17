#!/bin/sh
# Self-check for check-names.py, check-axioms.sh and check-assumptions.sh: each
# must reject an injected cheat that a plain keyword scan or an unqualified
# `Print Assumptions` would miss. Runs the real scripts on a scratch project.
set -u
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
fail=0

new_project() {
  rm -rf "$work/p"; mkdir "$work/p"; cd "$work/p"
  cp "$here/check-names.py" "$here/check-axioms.sh" "$here/check-assumptions.sh" .
  : > names.allow
  : > _CoqProject
}
add() { # file contents
  printf '%s\n' "$2" > "$1"
  echo "$1" >> _CoqProject
}
compile() {
  for f in $(cat _CoqProject); do rocq compile -R . Goat "$f" >/dev/null || { echo "setup: $f does not compile"; exit 1; }; done
}
expect_fail() { # description, command...
  desc=$1; shift
  if "$@" >out.txt 2>&1; then echo "FAIL: $desc was accepted"; cat out.txt; fail=1; else echo "ok:   $desc rejected"; fi
}
expect_pass() {
  desc=$1; shift
  if "$@" >out.txt 2>&1; then echo "ok:   $desc accepted"; else echo "FAIL: $desc was rejected"; cat out.txt; fail=1; fi
}

# 1. `Example soundness : True := I.` in a later file is a second definition of `soundness`.
new_project
add Sound.v 'Theorem soundness : 1 = 1. Proof. reflexivity. Qed.'
add Decoy.v 'Require Import Goat.Sound. Example soundness : True := I.'
compile
expect_fail 'Example decoy (check-names)' python3 -I check-names.py

# 2. The decoy must not fool check-assumptions: unqualified names are refused,
#    and a qualified name prints the real theorem even when the decoy is imported later.
new_project
add Sound.v 'Theorem soundness : 1 = 1. Proof. reflexivity. Qed.'
add Open.v 'Parameter p q : nat. Theorem open : p = q -> True. Proof. intros; exact I. Qed.'
add Decoy.v 'Require Import Goat.Sound. Example soundness : True := I.'
printf 'soundness\nopen\n' > assumptions.expected
printf 'Require Import Goat.Sound.\nRequire Import Goat.Open.\nRequire Import Goat.Decoy.\nPrint Assumptions soundness.\nPrint Assumptions Goat.Open.open.\n' > Assumptions.v
compile
export OPEN_THEOREM=open OPEN_AXIOMS='p q'
expect_fail 'unqualified Print Assumptions (check-assumptions)' ./check-assumptions.sh
printf 'Require Import Goat.Sound.\nRequire Import Goat.Open.\nRequire Import Goat.Decoy.\nPrint Assumptions Goat.Sound.soundness.\nPrint Assumptions Goat.Open.open.\n' > Assumptions.v
expect_pass 'qualified Print Assumptions beside a decoy' ./check-assumptions.sh
grep -q '1 theorems closed: soundness; open rests on p q alone' out.txt || { echo "FAIL: check-assumptions did not check the real soundness"; cat out.txt; fail=1; }
unset OPEN_THEOREM OPEN_AXIOMS

# 3. A top-level Context is an assumption; inside a Section it is discharged.
new_project
add Cheat.v 'Context (cheat : False).'
expect_fail 'top-level Context (check-axioms)' ./check-axioms.sh
new_project
add Fine.v 'Section S. Context (T : Type). Definition id (x : T) := x. End S.'
expect_pass 'Context inside a Section (check-axioms)' ./check-axioms.sh

# 4. Scheme-generated names are definitions.
new_project
add A.v 'Inductive tt := ta. Scheme tt_scheme := Induction for tt Sort Prop.'
add B.v 'Inductive uu := ub. Scheme tt_scheme := Induction for uu Sort Prop.'
compile
expect_fail 'duplicate Scheme (check-names)' python3 -I check-names.py

# 5. An allowlisted pair passes; a third copy does not.
new_project
add A.v 'Lemma same : 1 = 1. Proof. reflexivity. Qed.'
add B.v 'Lemma same : 1 = 1. Proof. trivial. Qed.'
printf 'same  A.v  B.v  # stated identically\n' > names.allow
compile
expect_pass 'allowlisted pair (check-names)' python3 -I check-names.py
add C.v 'Lemma same : 1 = 1. Proof. auto. Qed.'
compile
expect_fail 'third copy of an allowlisted lemma (check-names)' python3 -I check-names.py

# 6. A gate that scans nothing must fail.
new_project
add A.v 'Definition a := 0.'
rm -f A.glob
expect_fail 'missing .glob (check-names)' python3 -I check-names.py

[ "$fail" = 0 ] && echo "gates: ok"
exit $fail
