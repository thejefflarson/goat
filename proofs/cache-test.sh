#!/bin/sh
# Self-check for cache.sh: an entry built against one build of a dependency
# must not be restored next to a different build of it.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export GOAT_COQ_CACHE=$work/cache

mkdir "$work/p"
cp "$here/cache.sh" "$work/p/"
cd "$work/p"
printf -- '-R . Goat\nA.v\nB.v\n' > _CoqProject
echo 'Definition a := 0.' > A.v
printf 'From Goat Require Import A.\nDefinition b := a.\n' > B.v
rocq c -R . Goat A.v
rocq c -R . Goat B.v
./cache.sh save

./cache.sh restore | grep -q 'restored 2 of 2' || { echo "FAIL: clean restore"; exit 1; }

# Another worktree built A.v differently and saved only A's entry; this tree
# must not pair that A with the B built against the original.
rm -f A.vo A.vos A.vok A.glob B.vo B.vos B.vok B.glob
a=$(find "$GOAT_COQ_CACHE" -name A.vo)
echo different >> "$a"
./cache.sh restore | grep -q 'restored 1 of 2' || { echo "FAIL: restored B beside a different A"; exit 1; }
echo "cache.sh: ok"
