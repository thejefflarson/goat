#!/usr/bin/env bash
# Tests changed.sh and checks .github/path-groups against what each job builds.
set -euo pipefail
cd "$(dirname "$0")/../.."
unset BASE HEAD

changed=.github/scripts/changed.sh
groups=(rust native firmware coq verus docker apple)
status=0

fail() {
  echo "::error::changed-test: $*" >&2
  status=1
}

# expect PATH GROUP=true|false...
expect() {
  local path=$1 got want
  shift
  got=$(printf '%s\n' "$path" | "$changed" "${groups[@]}")
  for want in "$@"; do
    grep -qx "$want" <<<"$got" || fail "$path: want $want, got $(grep "^${want%%=*}=" <<<"$got")"
  done
}

expect cert/src/check.rs coq=true verus=true rust=true docker=true
expect unify/src/lib.rs docker=true coq=true verus=true
expect llvm/src/lib.rs docker=true native=true rust=true coq=false
expect native/src/lib.rs rust=true native=true
expect wit/src/lib.rs rust=true
expect board/src/lib.rs rust=true firmware=true
expect firmware/rp2040/src/main.rs firmware=true rust=false
expect hosts/apple/GoatKit/Sources/GoatCanvas/Frame.swift rust=true native=true apple=true
expect hosts/apple/App/GoatApp.swift apple=true rust=false native=false
expect differential/driver.ml coq=true rust=false
expect proofs/GoatSound.v coq=true rust=false verus=false
expect proofs/verus/PINS verus=true coq=true
expect docs/adr/0001-x.md rust=false native=false firmware=false coq=false verus=false docker=false apple=false
expect .github/path-groups rust=true native=true firmware=true coq=true verus=true docker=true apple=true

got=$(BASE=0000000000000000000000000000000000000000 "$changed" rust coq </dev/null)
[ "$got" = $'rust=true\ncoq=true' ] || fail "an unusable BASE must run every group, got: $got"

if "$changed" nosuchgroup </dev/null >/dev/null 2>&1; then
  fail "an unknown group must be an error"
fi

# A workflow that pipes changed.sh takes the pipe's last exit status, so a failing changed.sh
# would write no output and skip its jobs; and every group a workflow names must exist.
while IFS= read -r call; do
  case "$call" in
    *'|'*) fail "a workflow pipes changed.sh, which hides its failure: $call" ;;
  esac
  read -ra named < <(sed -E 's/.*changed\.sh//; s/[>|].*//' <<<"$call")
  for group in "${named[@]}"; do
    "$changed" "$group" </dev/null >/dev/null 2>&1 || fail "a workflow names unknown group '$group': $call"
  done
done < <(grep -ho 'scripts/changed\.sh.*' .github/workflows/*.yml)

# Every workspace member wakes `rust`, and every member and Dockerfile context entry wakes
# `docker`.
members=$(awk '/^members *= *\[/{on=1;next} on&&/\]/{exit} on{gsub(/[ ",]/,"");if($0)print}' Cargo.toml)
[ -n "$members" ] || fail "no workspace members parsed from Cargo.toml"
for m in $members; do
  expect "$m/Cargo.toml" rust=true docker=true
done
while read -r entry; do
  case "$entry" in
    *.*) expect "$entry" docker=true ;;
    *) expect "$entry/x" docker=true ;;
  esac
done < <(sed -n 's/^!//p' web/Dockerfile.dockerignore)

# The coq build runs goat_parser and goat_checker examples, so their path dependencies count.
for dep in parser checker unify cert; do
  expect "$dep/src/lib.rs" coq=true
done

[ $status -eq 0 ] && echo "changed-test: ok"
exit $status
