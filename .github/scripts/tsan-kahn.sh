#!/usr/bin/env bash
# Builds each Kahn program in native/tsan/kahn with `goat build` under clang's ThreadSanitizer,
# linked against a libgoat_native.a built for x86_64-unknown-linux-gnutsan, and runs it at 2 and 8
# threads. A report stops the program (halt_on_error=1) and fails the job; the output must also
# match what `goat run` prints, so a program that races to a wrong answer fails too.
#
# Usage: tsan-kahn.sh GOAT LIBGOAT_NATIVE.a
set -uo pipefail
cd "$(dirname "$0")/../.."
goat=$1
lib=$2
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

export GOAT_CLANG=${GOAT_CLANG:-clang-23}
export GOAT_CLANG_EXTRA="-fsanitize=thread -g"
export GOAT_NATIVE_LIB=$lib
export TSAN_OPTIONS="halt_on_error=1 exitcode=66 suppressions=$PWD/native/tsan/tsan.supp"

status=0
for program in native/tsan/kahn/*.goat; do
  name=$(basename "$program" .goat)
  if ! "$goat" build "$program" -o "$work/$name"; then
    echo "::error::tsan: goat build failed for $program" >&2
    status=1
    continue
  fi
  expected=$(env -u GOAT_CLANG_EXTRA -u GOAT_NATIVE_LIB "$goat" run "$program")
  for threads in 2 8; do
    got=$(GOAT_THREADS=$threads "$work/$name" 2>"$work/$name.err")
    code=$?
    if [ "$code" -ne 0 ]; then
      cat "$work/$name.err"
      echo "::error::tsan: $name at GOAT_THREADS=$threads exited $code" >&2
      status=1
    elif [ "$got" != "$expected" ]; then
      echo "::error::tsan: $name at GOAT_THREADS=$threads printed '$got', want '$expected'" >&2
      status=1
    else
      echo "tsan: $name at GOAT_THREADS=$threads: clean"
    fi
  done
done
exit $status
