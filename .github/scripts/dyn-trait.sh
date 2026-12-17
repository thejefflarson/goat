#!/usr/bin/env bash
# ADR 0046 keeps traits and `dyn` to real boundaries (FFI, hardware, host and Verus query
# interfaces). Every `trait Name` definition and `dyn Name` use in a tracked Rust file must be in
# .github/structure/dyn-trait-allowlist as `<file> trait|dyn <Name>`; a new one fails, and so does
# an entry nothing uses any more. `dyn Fn(..)` reads as `dyn Fn`, a path as its full spelling.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"

allowlist=.github/structure/dyn-trait-allowlist

found=$(git grep -nE '(trait|dyn)[[:space:]]+[A-Za-z_]' -- '*.rs' \
  | awk '
      {
        file = $0; sub(/:.*/, "", file)
        code = $0; sub(/^[^:]*:[0-9]+:/, "", code)
        if (code ~ /^[[:space:]]*\/\//) next
        sub(/\/\/.*/, "", code)
        if (match(code, /^[[:space:]]*(pub(\([^)]*\))?[[:space:]]+)?(unsafe[[:space:]]+)?trait[[:space:]]+[A-Za-z_][A-Za-z0-9_]*/)) {
          def = substr(code, RSTART, RLENGTH); sub(/.*trait[[:space:]]+/, "", def)
          print file " trait " def
        }
        while (match(code, /(^|[^A-Za-z0-9_])dyn[[:space:]]+[A-Za-z_][A-Za-z0-9_]*(::[A-Za-z_][A-Za-z0-9_]*)*/)) {
          use = substr(code, RSTART, RLENGTH); sub(/.*dyn[[:space:]]+/, "", use)
          print file " dyn " use
          code = substr(code, RSTART + RLENGTH)
        }
      }' \
  | LC_ALL=C sort -u)

allowed=$({ grep -Ev '^(#|$)' "$allowlist" || true; } | LC_ALL=C sort -u)
status=0

new=$(LC_ALL=C comm -23 <(printf '%s\n' "$found") <(printf '%s\n' "$allowed") | grep . || true)
if [ -n "$new" ]; then
  while read -r file kind name; do
    echo "::error file=$file::new \`$kind $name\`: prefer plain data and a match (ADR 0046); if this is a real boundary, add \`$file $kind $name\` to $allowlist." >&2
  done <<<"$new"
  status=1
fi

stale=$(LC_ALL=C comm -13 <(printf '%s\n' "$found") <(printf '%s\n' "$allowed") | grep . || true)
if [ -n "$stale" ]; then
  while read -r entry; do
    echo "::error file=$allowlist::'$entry' no longer occurs; delete it from the allowlist." >&2
  done <<<"$stale"
  status=1
fi

[ $status -eq 0 ] && echo "dyn-trait: $(printf '%s\n' "$found" | grep -c .) allowlisted sites"
exit $status
