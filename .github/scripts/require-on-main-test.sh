#!/usr/bin/env bash
# Checks require-on-main.sh against a scratch clone: a commit on main passes, a
# commit only on a side branch fails, and a clone without origin/main fails.
set -euo pipefail

guard=$(cd "$(dirname "$0")" && pwd)/require-on-main.sh
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"

git init -q -b main origin
git -C origin -c user.name=t -c user.email=t@t commit -q --allow-empty -m on-main
git -C origin checkout -q -b side
git -C origin -c user.name=t -c user.email=t@t commit -q --allow-empty -m off-main
off_main=$(git -C origin rev-parse HEAD)
git -C origin checkout -q main
on_main=$(git -C origin rev-parse HEAD)

git clone -q origin clone
cd clone
git fetch -q origin side

fail=0
expect() { # expect <pass|fail> <description> <sha>
  if "$guard" "$3" 2>/dev/null; then got=pass; else got=fail; fi
  [[ $got == "$1" ]] && echo "ok: $2" || { echo "FAIL: $2 (got $got)"; fail=1; }
}
expect pass "commit on main passes" "$on_main"
expect fail "commit only on a side branch fails" "$off_main"

git update-ref -d refs/remotes/origin/main
expect fail "missing origin/main fails" "$on_main"
exit $fail
