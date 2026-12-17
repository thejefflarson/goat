#!/bin/sh
# Every theorem Assumptions.v lists must rest on no axiom and no admit, except
# OPEN_THEOREM, which rests on exactly OPEN_AXIOMS. Assumptions.v names each
# theorem with its module (Goat.Soundness.Sound.soundness), so a later-imported
# declaration of the same short name cannot stand in for it. The short names
# must match the pinned list in EXPECTED, so deleting a line fails.
set -u
EXPECTED=${EXPECTED:-assumptions.expected}
OPEN_THEOREM=${OPEN_THEOREM:-parse_text_denotes_xid}
OPEN_AXIOMS=${OPEN_AXIOMS:-xid_cont_hi xid_start_hi}

qualified=$(sed -n 's/^Print Assumptions \(.*\)\./\1/p' Assumptions.v)
bare=$(echo "$qualified" | grep -vE '^Goat(\.[A-Za-z_0-9]+)+\.[A-Za-z_0-9]+$')
[ -z "$bare" ] || { echo "ERROR: Assumptions.v must print fully qualified names (Goat.Module.name); not so:" $bare; exit 1; }
listed=$(echo "$qualified" | sed 's/.*\.//')
echo "$listed" | diff -u "$EXPECTED" - || { echo "ERROR: Assumptions.v disagrees with $EXPECTED; update both on purpose."; exit 1; }
closed=$(echo "$listed" | grep -vx "$OPEN_THEOREM")
[ "$closed" != "$listed" ] || { echo "ERROR: Assumptions.v does not list $OPEN_THEOREM"; exit 1; }
want=$(echo "$closed" | wc -l | tr -d '[:space:]')
out=$(rocq compile -R . Goat Assumptions.v) || { echo "$out"; exit 1; }
n=$(echo "$out" | grep -c '^Closed under the global context')
if [ "$n" != "$want" ]; then
  echo "ERROR: expected $want closed theorems, found $n; Assumptions.v lists:" $closed
  echo "$out"; exit 1
fi
axioms=$(echo "$out" | sed -n '/^Axioms:/,$p' | grep -v '^Axioms:' | sed 's/ :.*//' | sort | tr '\n' ' ')
if [ "$axioms" != "$OPEN_AXIOMS " ]; then
  echo "ERROR: $OPEN_THEOREM must rest on exactly $OPEN_AXIOMS, found: $axioms"
  echo "$out"; exit 1
fi
echo "check-assumptions: $want theorems closed: $(echo $closed | sed 's/ /, /g'); $OPEN_THEOREM rests on $OPEN_AXIOMS alone -- ok."
