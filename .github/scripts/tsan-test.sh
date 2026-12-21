#!/usr/bin/env bash
# Checks that the tsan job can fail and can pass: needs clang-23 with its ThreadSanitizer runtime,
# requires the planted race in native/tsan/race.c to be reported, and the same program with the
# race removed (-DFIXED) to run clean. A job whose sanitizer is missing or silent would otherwise
# pass without checking anything.
set -uo pipefail
cd "$(dirname "$0")/../.."

clang=${GOAT_CLANG:-clang-23}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export TSAN_OPTIONS="halt_on_error=1 exitcode=66 suppressions=$PWD/native/tsan/tsan.supp"

if ! "$clang" --version >/dev/null 2>&1; then
  echo "::error::tsan: $clang is missing: this pod runs an image older than ghcr.io/thejefflarson/runner:main. Restart the runner pod to pull the current image." >&2
  exit 1
fi
if ! "$clang" -fsanitize=thread -g native/tsan/race.c -DFIXED -o "$work/fixed" 2>"$work/build.log"; then
  cat "$work/build.log" >&2
  echo "::error::tsan: $clang cannot build with -fsanitize=thread: the runner image must ship clang's compiler-rt ThreadSanitizer runtime (thejefflarson/runner)." >&2
  exit 1
fi
"$clang" -fsanitize=thread -g native/tsan/race.c -o "$work/racy" || exit 1

if ! "$work/fixed" >"$work/fixed.log" 2>&1; then
  cat "$work/fixed.log"
  echo "::error::tsan: the race-free fixture failed under ThreadSanitizer" >&2
  exit 1
fi

"$work/racy" >"$work/racy.log" 2>&1
status=$?
cat "$work/racy.log"
if [ "$status" -eq 0 ]; then
  echo "::error::tsan: the planted race passed; ThreadSanitizer is not detecting races" >&2
  exit 1
fi
if ! grep -q "ThreadSanitizer: data race" "$work/racy.log"; then
  echo "::error::tsan: the planted race failed, but without a ThreadSanitizer data race report" >&2
  exit 1
fi
echo "tsan: the planted race was reported and the race-free fixture ran clean"
