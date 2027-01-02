#!/usr/bin/env bash
# Tests changed.sh and checks .github/path-groups against what each job builds.
set -euo pipefail
cd "$(dirname "$0")/../.."
unset BASE HEAD

changed=.github/scripts/changed.sh
groups=(rust native threads firmware qemu headers editor coq verus docker apple)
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
expect llvm/src/lib.rs docker=true native=true rust=true coq=false editor=false
expect web/document.ts rust=true editor=true
expect editor/document.goat rust=true editor=true
expect board/src/lock.rs editor=false
expect native/src/lib.rs rust=true native=true
expect tasks/src/lib.rs rust=true native=true docker=true
expect conformance/tests/threads.rs rust=true native=true
expect conformance/tests/tasks.rs rust=true native=false
expect .config/nextest.toml rust=true native=true
expect .github/scripts/hang-guard-test.sh rust=true native=true
expect cli/src/wit/mod.rs rust=true
expect native/src/tasks.rs threads=true native=true
expect tasks/src/lib.rs threads=true
expect native/tsan/tsan.supp threads=true rust=true
expect native/tsan/kahn/sieve.goat threads=true rust=true native=true
expect conformance/tests/threads.rs threads=true
expect .github/scripts/tsan-test.sh threads=true rust=true native=false
expect cli/src/native_build.rs threads=true
expect examples/tasks_stress.goat threads=true
expect conformance/tests/tasks.rs threads=false
expect hosts/apple/App/GoatApp.swift threads=false
expect docs/adr/0001-x.md threads=false
expect board/src/lib.rs rust=true firmware=true
expect firmware/rp2040/src/main.rs firmware=true rust=false
expect firmware/wamr-defines.txt firmware=true rust=true
expect firmware/esp32/qemu.sh qemu=true firmware=true rust=false
expect examples/tasks_stress.goat qemu=true rust=true firmware=false
expect examples/dict.goat qemu=true
expect web/flash/rom.ts qemu=true rust=true editor=true
expect web/src/lib.rs qemu=true
expect web/document.ts qemu=false
expect mir/src/mono/tasks.rs qemu=true
expect docs/adr/0001-x.md qemu=false
expect bench/workloads/particles.goat rust=true native=false
expect bench/run.py rust=false native=false
expect web/nginx.conf headers=true docker=true rust=true
expect .github/scripts/headers-check.sh headers=true rust=true
expect .github/scripts/headers-test.sh headers=true
expect web/supervisor.ts headers=false rust=true
expect firmware/esp32/tests/atomics.wat firmware=true rust=true
expect firmware/esp32/tests/atomics.ll firmware=true rust=false
expect cli/src/ios_project.rs rust=true native=true
expect examples/canvas/catch.goat rust=true native=true
expect hosts/apple/GoatKit/Sources/GoatCanvas/Frame.swift rust=true native=true apple=true
expect hosts/apple/App/GoatApp.swift apple=true rust=false native=false
expect native/appkit/AppIcon.icns apple=true
expect native/uikit/Assets.xcassets/AppIcon.appiconset/AppIcon.png apple=true
expect native/src/uikit.rs apple=false
expect differential/lex_driver.ml coq=true rust=false
expect proofs/Soundness/Sound.v coq=true rust=false verus=false
expect proofs/verus/PINS verus=true coq=true
expect docs/adr/0001-x.md rust=false native=false threads=false firmware=false qemu=false headers=false editor=false coq=false verus=false docker=false apple=false
expect .github/path-groups rust=true native=true threads=true firmware=true qemu=true headers=true editor=true coq=true verus=true docker=true apple=true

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

# Every repo file a Rust source reads through include_str!, include_bytes! or a path off
# CARGO_MANIFEST_DIR wakes `rust`, so a change to that file alone still runs the code that reads it.
normalize() {
  local part out=()
  IFS=/ read -ra parts <<<"$1"
  for part in "${parts[@]}"; do
    case "$part" in
      . | '') ;;
      ..) unset 'out[${#out[@]}-1]' ;;
      *) out+=("$part") ;;
    esac
  done
  (IFS=/; echo "${out[*]}")
}
crate_dir() {
  local dir
  dir=$(dirname "$1")
  until [ -f "$dir/Cargo.toml" ]; do dir=$(dirname "$dir"); done
  echo "$dir"
}
read_targets() {
  local file literal
  while IFS=: read -r file literal; do
    case "$literal" in
      include_*) literal=${literal#*\"}; normalize "$(dirname "$file")/${literal%\"*}" ;;
      join*) literal=${literal#*\"}; normalize "$(crate_dir "$file")/${literal%\"*}" ;;
      *) literal=${literal#\"}; normalize "$(crate_dir "$file")${literal%\"}" ;;
    esac
  done < <(git grep -oE 'include_(str|bytes)!\("[^"]+"\)|join\("\.\./[^"]+"\)|"/\.\./[^"]+"' -- '*.rs' ':!firmware/')
}
targets=$(read_targets | sort -u)
[ -n "$targets" ] || fail "no files read by Rust sources were found"
while read -r target; do
  if [ -d "$target" ]; then
    expect "$target/x" rust=true
  elif [ -f "$target" ]; then
    expect "$target" rust=true
  else
    fail "a Rust source reads $target, which does not exist"
  fi
done <<<"$targets"

# The coq build runs the goat_parser examples and the goat_testkit corpus binary, so their path
# dependencies count.
for dep in parser checker unify cert testkit interface; do
  expect "$dep/src/lib.rs" coq=true
done

[ $status -eq 0 ] && echo "changed-test: ok"
exit $status
