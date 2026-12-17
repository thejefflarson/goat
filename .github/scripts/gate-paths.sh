#!/usr/bin/env bash
# Every proof-gate pattern and every CI path-group pattern matches at least one tracked file, so
# a rename cannot silently turn a gate or a job off.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"

tracked=$(git ls-files)
status=0

check() {
  local source=$1 pattern=$2
  grep -Eq "$pattern" <<<"$tracked" || {
    echo "::error::$source pattern '$pattern' matches no tracked file; update it to the renamed path." >&2
    status=1
  }
}

while IFS= read -r pattern; do
  check .github/scripts/proof-gate.sh "$pattern"
done < <(.github/scripts/proof-gate.sh --patterns)

while read -r group pattern; do
  check ".github/path-groups ($group)" "$pattern"
done < <(grep -Ev '^(#|$)' .github/path-groups)

[ $status -eq 0 ] && echo "gate-paths: ok"
exit $status
