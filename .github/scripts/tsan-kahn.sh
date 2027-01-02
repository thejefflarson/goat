#!/usr/bin/env bash
# Builds each Kahn program in native/tsan/kahn, and the examples that run tasks, with `goat build`
# under ThreadSanitizer (tsan-clang.sh), linked against a libgoat_native.a built for
# x86_64-unknown-linux-gnutsan. Each runs at 2 and 8 threads and under the deterministic
# scheduler, through tsan-run.sh. A report stops the program (halt_on_error=1) and fails the job; the output must also
# match what `goat run` prints, so a program that races to a wrong answer fails too.
#
# Usage: tsan-kahn.sh GOAT LIBGOAT_NATIVE.a
set -uo pipefail
cd "$(dirname "$0")/../.."
goat=$1
lib=$2
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

export TSAN_CLANG=${GOAT_CLANG:-clang-23}
export GOAT_CLANG=$PWD/.github/scripts/tsan-clang.sh
export GOAT_NATIVE_LIB=$lib
export TSAN_OPTIONS="halt_on_error=1 exitcode=66 suppressions=$PWD/native/tsan/tsan.supp"

status=0
for program in native/tsan/kahn/*.goat examples/{channels,creatures,tasks_stress}.goat; do
  name=$(basename "$program" .goat)
  if ! expected=$(env -u GOAT_NATIVE_LIB "$goat" run "$program"); then
    echo "::error::tsan: goat run failed for $program" >&2
    status=1
    continue
  fi
  if ! "$goat" build "$program" -o "$work/$name"; then
    echo "::error::tsan: goat build failed for $program" >&2
    status=1
    continue
  fi
  for mode in GOAT_THREADS=2 GOAT_THREADS=8 GOAT_DETERMINISTIC=1; do
    got=$(env "$mode" .github/scripts/tsan-run.sh "$work/$name" 2>"$work/$name.err")
    code=$?
    if [ "$code" -ne 0 ]; then
      cat "$work/$name.err"
      echo "::error::tsan: $name at $mode exited $code" >&2
      status=1
    elif [ "$got" != "$expected" ]; then
      echo "::error::tsan: $name at $mode printed '$got', want '$expected'" >&2
      status=1
    else
      echo "tsan: $name at $mode: clean"
    fi
  done
done
exit $status
