#!/usr/bin/env bash
# Runs a ThreadSanitizer binary, and runs it again if its random memory layout did not fit. The
# runners' seccomp profile stops TSan from turning ASLR off, and it checks the layout before main,
# so a retry re-runs nothing of the program's. Any other outcome, a race report included, is final.
#
# With vm.mmap_rnd_bits=32, x86_64 places shared libraries in TSan's range with probability 3/8,
# and a position-independent executable with 7/24, independently. The job links non-PIE, so one
# attempt fails with probability 5/8, and 64 in a row with (5/8)^64 = 9e-14: under one run in a
# billion for a job of 500 processes.
#
# Usage: tsan-run.sh COMMAND [ARGS...]. $TSAN_ATTEMPT_LOG, if set, gets "attempts command" lines.
set -uo pipefail
attempts=64
misfit='FATAL: ThreadSanitizer: encountered an incompatible memory layout'
err=$(mktemp) || exit 1
trap 'rm -f "$err"' EXIT

record() {
  if [ -n "${TSAN_ATTEMPT_LOG:-}" ]; then echo "$1 ${2##*/}" >>"$TSAN_ATTEMPT_LOG"; fi
}

for ((n = 1; n <= attempts; n++)); do
  "$@" 2>"$err"
  status=$?
  # 66 is the exit code TSAN_OPTIONS sets, and TSan's default.
  if [ "$status" -ne 66 ] || [ "$(head -c ${#misfit} "$err")" != "$misfit" ]; then
    cat "$err" >&2
    record "$n" "$1"
    exit "$status"
  fi
done
cat "$err" >&2
record "$attempts" "$1"
echo "::error::tsan: the memory layout of $1 did not fit in any of $attempts attempts" >&2
exit 66
