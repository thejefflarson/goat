#!/usr/bin/env bash
# ADR 0046's file policy: no tracked text file is over 6,000 lines. A file over 1,000 lines, the
# target, gets a warning and nothing more.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"

# Files nobody edits by hand: lockfiles, the vendored WAMR, the table core_roundtrip.rs writes,
# and PDFs (also caught as binary, listed so the intent is plain).
excluded='(^|/)Cargo\.lock$|(^|/)package-lock\.json$|^wamr/vendor/|^proofs/Syntax/Printer/Table\.v$|\.pdf$'

git ls-files --eol \
  | awk -F'\t' '$1 !~ /^i\/-text/ { print $2 }' \
  | grep -Ev "$excluded" \
  | tr '\n' '\0' \
  | xargs -0 wc -l \
  | grep -Ev '^ *[0-9]+ total$' \
  | awk -v max=6000 -v target=1000 '
      {
        n = $1; path = $0; sub(/^ *[0-9]+ /, "", path)
        if (n > max) {
          printf "::error file=%s::%s has %d lines, over the %d-line limit (ADR 0046). Split it by responsibility.\n", path, path, n, max
          status = 1
        } else if (n > target) {
          printf "::warning file=%s::%s has %d lines, over the %d-line target (ADR 0046).\n", path, path, n, target
        }
      }
      END {
        if (!status) print "file-size: ok"
        exit status
      }'
