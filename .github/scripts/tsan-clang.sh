#!/usr/bin/env bash
# clang under ThreadSanitizer, for `goat build` to use as $GOAT_CLANG. It rewrites goat's IR twice
# first, so that the generated code is checked and checked correctly:
# - LLVM checks loads and stores only in functions marked sanitize_thread, which clang's C front
#   end adds and textual IR lacks.
# - ThreadSanitizer does not model `fence`, so the `fence acquire` that follows a count reaching
#   zero becomes an acquire load of that count (as Rust's `Arc` does). Each decrement must have
#   one, so that a changed emission fails here instead of quietly going unswapped.
# The link is non-PIE on Linux, for the odds tsan-run.sh works out.
set -euo pipefail

instrument() {
  awk '
    function unswapped() {
      if (pending != "") { print "no fence for the decrement at line " pending > "/dev/stderr"; bad = 1 }
      pending = ""
    }
    /^define / {
      if (!sub(/ \{$/, " sanitize_thread {")) { print "unmarked: " $0 > "/dev/stderr"; bad = 1 }
      count = ""
    }
    /^}/ { unswapped() }
    / atomicrmw sub ptr / {
      unswapped()
      pending = NR
      count = $0
      sub(/.* atomicrmw sub ptr /, "", count)
      sub(/,.*/, "", count)
    }
    /^ *fence acquire$/ {
      if (count == "") { print "fence with no decrement before it at line " NR > "/dev/stderr"; bad = 1 }
      $0 = "  %tsan.fence" NR " = load atomic i32, ptr " count " acquire, align 4"
      count = pending = ""
    }
    { print }
    END { exit bad }
  ' "$1" >"$1.tsan" && mv "$1.tsan" "$1"
}

for arg in "$@"; do
  case $arg in
    *.ll) instrument "$arg" || { echo "::error::tsan: cannot instrument $arg" >&2; exit 1; } ;;
  esac
done
if [ "$(uname)" = Linux ]; then set -- -no-pie "$@"; fi
exec "${TSAN_CLANG:-clang-23}" -fsanitize=thread -g "$@"
