#!/usr/bin/env bash
# Runs each structure lint on a small scratch repository: it passes as built, and each injected
# violation makes the matching lint fail.
set -euo pipefail
scripts=$(cd "$(dirname "$0")" && pwd)
repo=$(mktemp -d)
trap 'rm -rf "$repo"' EXIT
cd "$repo"
status=0

lines() { seq "$1" > "$2"; }

build() {
  find "$repo" -mindepth 1 -delete
  git init -q
  mkdir -p .github/scripts grammar checker/src prelude docs a/src b
  cp "$scripts"/{file-size,gate-paths,workspace-docs,proof-gate}.sh .github/scripts/
  echo 'rust ^a/' > .github/path-groups
  touch grammar/goat.peg checker/src/infer.rs checker/src/lower.rs checker/src/ty.rs prelude/prelude.goat
  printf '[workspace]\nmembers = [\n    "a",\n    "b",\n]\n' > Cargo.toml
  printf '[package]\nname = "crate_a"\n' > a/Cargo.toml
  printf '[package]\nname = "crate_b"\n' > b/Cargo.toml
  printf '`crate_a` `crate_b`\n' > docs/architecture.md
  lines 1001 long.txt
  commit
}

commit() { git add -A && git -c user.name=t -c user.email=t@t commit -qm t --allow-empty; }

# expect pass|fail LINT DESCRIPTION
expect() {
  local want=$1 lint=$2 what=$3 got
  if ".github/scripts/$lint.sh" >/dev/null 2>&1; then got=pass; else got=fail; fi
  if [ "$got" != "$want" ]; then
    echo "::error::structure-test: $lint, $what: want $want, got $got" >&2
    status=1
  fi
}

build
for lint in file-size gate-paths workspace-docs; do expect pass "$lint" "clean tree"; done

lines 6001 new.txt && commit
expect fail file-size "a file over 6,000 lines"
build && lines 6000 new.txt && commit
expect pass file-size "a file at 6,000 lines"

build && git mv checker/src/infer.rs checker/src/inference.rs && commit
expect fail gate-paths "a gated file renamed away"
build && mkdir checker/src/infer && git mv checker/src/infer.rs checker/src/infer/mod.rs && commit
expect pass gate-paths "a gated file split into its directory"
build && echo 'rust ^gone/' >> .github/path-groups && commit
expect fail gate-paths "a path group naming nothing"

build && echo '`crate_c`' > docs/architecture.md && commit
expect fail workspace-docs "a workspace member missing from architecture.md"

[ $status -eq 0 ] && echo "structure-test: ok"
exit $status
