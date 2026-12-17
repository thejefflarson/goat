#!/usr/bin/env bash
# ADR 0046's file policy: no tracked text file is over 6,000 lines, except the files in
# .github/structure/file-size-exceptions, and an excepted file may not grow past its recorded
# count. The list only shrinks: an entry for a file now at or under the limit, or gone, fails.
# A file over 1,000 lines, the target, gets a warning and nothing more.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"

exceptions=.github/structure/file-size-exceptions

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
      FNR == NR {
        if ($0 !~ /^#/ && NF == 2) recorded[$1] = $2
        next
      }
      {
        n = $1; path = $0; sub(/^ *[0-9]+ /, "", path); seen[path] = 1
        if (path in recorded) {
          if (n > recorded[path]) {
            printf "::error file=%s::%s has %d lines, past its recorded %d. Split it by responsibility (ADR 0046); the exception never grows.\n", path, path, n, recorded[path]
            status = 1
          } else if (n <= max) {
            printf "::error file=%s::%s is down to %d lines; delete its entry from '"$exceptions"'.\n", path, path, n
            status = 1
          } else if (n < recorded[path]) {
            printf "::warning file=%s::%s shrank to %d lines; lower its entry in '"$exceptions"' from %d.\n", path, path, n, recorded[path]
          }
        } else if (n > max) {
          printf "::error file=%s::%s has %d lines, over the %d-line limit (ADR 0046). Split it by responsibility.\n", path, path, n, max
          status = 1
        } else if (n > target) {
          printf "::warning file=%s::%s has %d lines, over the %d-line target (ADR 0046).\n", path, path, n, target
        }
      }
      END {
        for (path in recorded) if (!(path in seen)) {
          printf "::error::%s is listed in '"$exceptions"' but is not a tracked text file; delete its entry.\n", path
          status = 1
        }
        if (!status) print "file-size: ok"
        exit status
      }' "$exceptions" -
