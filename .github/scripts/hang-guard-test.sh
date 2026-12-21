#!/usr/bin/env bash
# Checks the hang guard for the native thread tests: a program whose tasks wait on each other in
# a way stuck detection misses must be killed by nextest's timeout, not left to stall CI.
#
# Runs conformance/tests/threads.rs's deadlock fixture under the `hang-guard` profile in
# .config/nextest.toml, whose timeout is seconds, and requires nextest to report it TIMEOUT. Also
# requires the default profile's override to give up within 3 minutes with no retries.
set -uo pipefail
cd "$(dirname "$0")/../.."

config=.config/nextest.toml
budget=$(awk '
  /^\[\[profile\.default\.overrides\]\]/ { on = 1; next }
  /^\[/ { on = 0 }
  on && /deadlock_fixture/ { fixture = 1 }
  on && /^retries *= *0/ { retries = 1 }
  on && /^slow-timeout/ {
    match($0, /period *= *"[0-9]+s"/); period = substr($0, RSTART, RLENGTH); gsub(/[^0-9]/, "", period)
    match($0, /terminate-after *= *[0-9]+/); count = substr($0, RSTART, RLENGTH); gsub(/[^0-9]/, "", count)
    if (fixture && retries) { print period * count; exit }
    fixture = 0; retries = 0
  }
' "$config")
if [ -z "$budget" ] || [ "$budget" -gt 180 ]; then
  echo "::error::hang-guard: the default profile must kill the deadlock fixture within 180s with retries = 0, got: '${budget:-no override}'" >&2
  exit 1
fi

export GOAT_RUNTIME=native
log=$(mktemp)
trap 'rm -f "$log"' EXIT
cargo nextest run --profile hang-guard --no-fail-fast -p goat_conformance --test threads \
  --run-ignored only -E 'test(/deadlock_fixture/)' >"$log" 2>&1
status=$?
cat "$log"
if [ "$status" -eq 0 ]; then
  echo "::error::hang-guard: the deadlock fixture passed; it must hang and be killed" >&2
  exit 1
fi
if ! grep -q "TIMEOUT" "$log"; then
  echo "::error::hang-guard: the deadlock fixture failed, but not by timeout" >&2
  exit 1
fi
echo "hang-guard: the deadlock fixture was killed by the timeout (default profile gives up in ${budget}s)"
