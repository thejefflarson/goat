#!/usr/bin/env bash
# Checks that the tsan job can fail and can pass. First tsan-run.sh: it retries a layout misfit and
# nothing else. Then generated code, which needs clang-23 with its ThreadSanitizer runtime:
# native/tsan/race.ll must run clean, the same IR with its release decrement weakened must be
# reported, and IR whose fence tsan-clang.sh cannot find must be refused. A job whose sanitizer is
# missing or silent, or whose IR goes uninstrumented, would otherwise pass without checking anything.
set -uo pipefail
cd "$(dirname "$0")/../.."

clang=${GOAT_CLANG:-clang-23}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export TSAN_OPTIONS="halt_on_error=1 exitcode=66 suppressions=$PWD/native/tsan/tsan.supp"

fail() {
  echo "::error::tsan: $1" >&2
  exit 1
}

# A stand-in for a TSan binary: prints $3 and exits 66 the first $2 times it runs, then succeeds.
cat >"$work/fake" <<'FAKE'
#!/usr/bin/env bash
echo run >>"$1"
if [ "$(wc -l <"$1")" -le "$2" ]; then
  echo "$3" >&2
  exit 66
fi
echo ran
FAKE
chmod +x "$work/fake"
misfit='FATAL: ThreadSanitizer: encountered an incompatible memory layout but was unable to disable ASLR'

# check NAME TIMES MESSAGE STATUS RUNS
check() {
  : >"$work/$1.runs"
  TSAN_ATTEMPT_LOG= .github/scripts/tsan-run.sh "$work/fake" "$work/$1.runs" "$2" "$3" \
    >"$work/$1.out" 2>"$work/$1.err"
  local status=$? runs
  runs=$(($(wc -l <"$work/$1.runs")))
  [ "$status" -eq "$4" ] && [ "$runs" -eq "$5" ] || {
    cat "$work/$1.err" >&2
    fail "tsan-run.sh, $1: exit $status after $runs runs, want $4 after $5"
  }
}
check misfit-then-success 3 "$misfit" 0 4
[ "$(cat "$work/misfit-then-success.out")" = ran ] || fail "tsan-run.sh lost the output"
[ ! -s "$work/misfit-then-success.err" ] || fail "tsan-run.sh passed on a retried misfit"
check always-misfit 1000 "$misfit" 66 64
grep -q "in any of 64 attempts" "$work/always-misfit.err" || fail "tsan-run.sh gave up quietly"
check race-report 1 "WARNING: ThreadSanitizer: data race" 66 1
check misfit-not-first 1 "warning: then $misfit" 66 1

if ! "$clang" --version >/dev/null 2>&1; then
  echo "::error::tsan: $clang is missing: this pod runs an image older than ghcr.io/thejefflarson/runner:main. Restart the runner pod to pull the current image." >&2
  exit 1
fi
# tsan-clang.sh rewrites the IR it is given in place.
build() {
  TSAN_CLANG=$clang .github/scripts/tsan-clang.sh -O2 "$work/$1.ll" -o "$work/$1"
}
cp native/tsan/race.ll "$work/fixed.ll"
sed 's/i32 1 release$/i32 1 monotonic/' native/tsan/race.ll >"$work/racy.ll"
sed '/^  fence acquire$/d' native/tsan/race.ll >"$work/unfenced.ll"
sed 's/^  fence acquire$/  fence seq_cst/' native/tsan/race.ll >"$work/refenced.ll"
if ! build fixed 2>"$work/build.log"; then
  cat "$work/build.log" >&2
  fail "$clang cannot build with -fsanitize=thread: the runner image must ship clang's compiler-rt ThreadSanitizer runtime (thejefflarson/runner)."
fi
build racy || exit 1
for name in unfenced refenced; do
  if build "$name" 2>"$work/$name.log" || ! grep -q "no fence for the decrement" "$work/$name.log"; then
    cat "$work/$name.log" >&2
    fail "tsan-clang.sh did not refuse a decrement with no fence to swap ($name)"
  fi
done

if ! .github/scripts/tsan-run.sh "$work/fixed" >"$work/fixed.log" 2>&1; then
  cat "$work/fixed.log"
  fail "the race-free fixture failed under ThreadSanitizer"
fi

.github/scripts/tsan-run.sh "$work/racy" >"$work/racy.log" 2>&1
status=$?
cat "$work/racy.log"
[ "$status" -ne 0 ] || fail "the planted race passed; ThreadSanitizer is not detecting races"
[ "$(grep -c "WARNING: ThreadSanitizer: data race" "$work/racy.log")" -eq 1 ] ||
  fail "the planted race failed, but without one ThreadSanitizer data race report"
echo "tsan: the planted race was reported and the race-free fixture ran clean"
