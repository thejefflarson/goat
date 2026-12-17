#!/usr/bin/env bash
# Usage: changed.sh GROUP...
#
# Prints `GROUP=true` or `GROUP=false` per group, ready for $GITHUB_OUTPUT: true when a changed
# path matches one of the group's patterns in .github/path-groups.
#
# With BASE set (HEAD defaults to HEAD), the changed paths are `git diff BASE...HEAD`; every group
# is true when BASE names no commit (a new branch, a tag, a manual run), since then nothing can be
# skipped safely. Without BASE, the paths are read from stdin. A change to the groups file or to
# this script also makes every group true, because it can change any job's decision.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
groups_file=$here/../path-groups

[ $# -gt 0 ] || { echo "usage: changed.sh GROUP..." >&2; exit 2; }

patterns() {
  awk -v g="$1" '$1 == g { print $2 }' "$groups_file"
}

for group in "$@"; do
  [ -n "$(patterns "$group")" ] || { echo "changed.sh: no group '$group' in $groups_file" >&2; exit 2; }
done

all() {
  for group in "$@"; do echo "$group=true"; done
}

if [ -n "${BASE+set}" ]; then
  if ! git cat-file -e "${BASE}^{commit}" 2>/dev/null; then
    echo "changed.sh: no usable base '$BASE'; every group runs." >&2
    all "$@"
    exit 0
  fi
  files=$(git diff --name-only "$BASE...${HEAD:-HEAD}")
else
  files=$(cat)
fi

if grep -Eqx '\.github/(path-groups|scripts/changed\.sh)' <<<"$files"; then
  all "$@"
  exit 0
fi

for group in "$@"; do
  if grep -Eq -f <(patterns "$group") <<<"$files"; then
    echo "$group=true"
  else
    echo "$group=false"
  fi
done
