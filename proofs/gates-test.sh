#!/bin/sh
# Self-check for check-names.py, check-axioms.py and check-assumptions.py: each
# must reject an injected cheat that a keyword scan or an unqualified
# `Print Assumptions` would miss. Runs the real scripts on a scratch project.
set -u
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
fail=0
export ALLOWED_AXIOMS=''

new_project() {
  rm -rf "$work/p"; mkdir "$work/p"; cd "$work/p"
  cp "$here/check-names.py" "$here/check-axioms.py" "$here/check-assumptions.py" .
  git init -q .
  : > names.allow
  echo '-R . Goat' > _CoqProject
  export EXPECTED="$work/p/assumptions.expected" OPEN_THEOREM=Goat.Open.open OPEN_AXIOMS='Goat.Open.p Goat.Open.q'
}
add() { # file contents
  mkdir -p "$(dirname "$1")"
  printf '%s\n' "$2" > "$1"
  echo "$1" >> _CoqProject
}
compile() {
  for f in $(grep "\.v$" _CoqProject); do rocq compile -R . Goat "$f" >/dev/null || { echo "setup: $f does not compile"; exit 1; }; done
}
expect_fail() { # description, command...
  desc=$1; shift
  if "$@" >out.txt 2>&1; then echo "FAIL: $desc was accepted"; cat out.txt; fail=1
  elif grep -q 'Traceback\|setup:' out.txt; then echo "FAIL: $desc crashed"; cat out.txt; fail=1
  else echo "ok:   $desc rejected"; fi
}
expect_pass() {
  desc=$1; shift
  if "$@" >out.txt 2>&1; then echo "ok:   $desc accepted"; else echo "FAIL: $desc was rejected"; cat out.txt; fail=1; fi
}
names() { python3 -I check-names.py; }
axioms() { python3 -I check-axioms.py; }
assumptions() { python3 -I check-assumptions.py; }

# check-names ----------------------------------------------------------------
new_project
add Sound.v 'Theorem soundness : 1 = 1. Proof. reflexivity. Qed.'
add Decoy.v 'Require Import Goat.Sound. Example soundness : True := I.'
compile
expect_fail 'Example decoy (check-names)' names

new_project
add A.v 'Inductive tt := ta. Scheme tt_scheme := Induction for tt Sort Prop.'
add B.v 'Inductive uu := ub. Scheme tt_scheme := Induction for uu Sort Prop.'
compile
expect_fail 'duplicate Scheme (check-names)' names

new_project
add A.v 'Lemma same : 1 = 1. Proof. reflexivity. Qed.'
add B.v 'Lemma same : 1 = 1. Proof. trivial. Qed.'
printf 'same  A.v  B.v  # stated identically\n' > names.allow
compile
expect_pass 'allowlisted pair (check-names)' names
add C.v 'Lemma same : 1 = 1. Proof. auto. Qed.'
compile
expect_fail 'third copy of an allowlisted lemma (check-names)' names

new_project
add A.v 'Definition a := 0.'
rm -f A.glob
expect_fail 'missing .glob (check-names)' names

new_project
add A.v 'Definition a := 0.'
compile
sed -i.bak 's/^def /defax /' A.glob
expect_fail 'unknown .glob kind (check-names)' names

# check-assumptions ------------------------------------------------------------
setup_assumptions() {
  new_project
  add Sound.v 'Theorem soundness : 1 = 1. Proof. reflexivity. Qed.'
  add Open.v 'Parameter p q : nat. Theorem open : p = q -> True. Proof. intros; exact I. Qed.'
}
setup_assumptions
printf 'Goat.Sound.soundness\nGoat.Open.open\n' > assumptions.expected
compile
expect_pass 'qualified, pinned list (check-assumptions)' assumptions
grep -q '1 theorems closed: soundness; open rests on p q alone' out.txt || { echo "FAIL: check-assumptions did not check the real soundness"; cat out.txt; fail=1; }

# A decoy nested in a Module, pointed at by the pinned name.
setup_assumptions
add Decoy.v 'Module Q. Theorem soundness : True. Proof. exact I. Qed. End Q.'
printf 'Goat.Decoy.Q.soundness\nGoat.Open.open\n' > assumptions.expected
compile
expect_fail 'Module-nested decoy pointed at by the pinned name (check-assumptions)' assumptions

# The real theorem rests on an axiom; the decoy lines sit in files the gate must ignore.
setup_assumptions
add Cheat.v 'Parameter cheat : False. Theorem soundness : False. Proof. destruct cheat. Qed.'
printf 'Goat.Cheat.soundness\nGoat.Open.open\n' > assumptions.expected
printf '(* Print Assumptions Goat.Cheat.soundness. *)\n   Print Assumptions Goat.Sound.soundness.\n' > Assumptions.v
compile
expect_fail 'comment-wrapped real line and indented decoy line (check-assumptions)' assumptions

# An unqualified or missing entry is refused.
setup_assumptions
printf 'soundness\nGoat.Open.open\n' > assumptions.expected
compile
expect_fail 'unqualified pinned name (check-assumptions)' assumptions

# check-axioms --------------------------------------------------------------------
axiom_case() { # description, expected (fail|pass), contents
  new_project
  add Cheat.v "$3"
  compile
  if [ "$2" = fail ]; then expect_fail "$1 (check-axioms)" axioms; else expect_pass "$1 (check-axioms)" axioms; fi
}
export WARNINGS='Set Warnings "-declaration-outside-section,-context-outside-section".'
axiom_case 'top-level Context' fail "$WARNINGS
Context (cheat : False)."
axiom_case 'Module-nested Context' fail "$WARNINGS
Module M. Context (cheat : False). End M."
axiom_case 'Module Import opener, then top-level Context' fail "$WARNINGS
Module Import M. End M.
Context (cheat : False)."
axiom_case 'Context split over two lines' fail "$WARNINGS
Context
  (cheat : False)."
axiom_case 'top-level Hypothesis' fail "$WARNINGS
Hypothesis cheat : False."
axiom_case 'Context inside a Section' pass 'Section S. Context (T : Type). Definition id (x : T) := x. End S.'
axiom_case 'Admitted' fail 'Lemma l : False. Proof. Admitted.'
axiom_case 'admit in a comment is ignored' pass '(* admit. Admitted. *) Definition a := 0.'

new_project
add Cheat.v 'Definition a := 0.'
compile
printf 'Declare ML Module "cheat_plugin".\n' > Cheat.v
expect_fail 'Declare ML Module (check-axioms)' axioms

new_project
add Cheat.v 'Definition a := 0.'
compile
git add Cheat.vo
expect_fail 'tracked .vo (check-axioms)' axioms

new_project
add Cheat.v 'Definition a := 0.'
compile
py=$(command -v python3)
expect_fail 'git not on PATH (check-axioms)' env PATH=/nonexistent "$py" -I check-axioms.py
rm -rf .git
expect_fail 'not a git checkout (check-axioms)' axioms

new_project
add Ghost.v 'Definition g := 0.'
add Use.v 'Require Import Goat.Ghost. Definition u := g.'
compile
grep -v '^Ghost.v$' _CoqProject > _CoqProject.new && mv _CoqProject.new _CoqProject
rm Ghost.v
expect_fail 'Require of a module with no .v (check-axioms)' axioms

new_project
add Cheat.v 'Definition a := 0.'
compile
echo '-I plugins' >> _CoqProject
expect_fail 'extra _CoqProject entry (check-axioms)' axioms

[ "$fail" = 0 ] && echo "gates: ok"
exit $fail
