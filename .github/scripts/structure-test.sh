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
  mkdir -p .github/scripts .github/structure grammar checker/src prelude a/src b/tests
  cp "$scripts"/{file-size,gate-paths,path-includes,dyn-trait,proof-gate}.sh .github/scripts/
  echo 'rust ^a/' > .github/path-groups
  printf '# header\nbig.txt 7000\n' > .github/structure/file-size-exceptions
  printf '# header\n1\n' > .github/structure/cross-crate-path-includes
  printf '# header\na/src/lib.rs trait Shape\n' > .github/structure/dyn-trait-allowlist
  touch grammar/goat.peg checker/src/infer.rs checker/src/lower.rs checker/src/ty.rs prelude/prelude.goat
  touch a/Cargo.toml b/Cargo.toml a/src/common.rs
  printf 'pub trait Shape {}\n// a dyn Shape in a comment is not a use\n' > a/src/lib.rs
  printf '#[path = "../../a/src/common.rs"]\nmod common;\n' > b/tests/t.rs
  lines 7000 big.txt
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
for lint in file-size gate-paths path-includes dyn-trait; do expect pass "$lint" "clean tree"; done

lines 6001 new.txt && commit
expect fail file-size "a new file over 6,000 lines"
build && lines 7001 big.txt && commit
expect fail file-size "an excepted file growing past its count"
build && lines 6000 big.txt && commit
expect fail file-size "an exception no longer needed"
build && lines 6500 big.txt && commit
expect pass file-size "an excepted file shrinking"

build && git mv checker/src/infer.rs checker/src/inference.rs && commit
expect fail gate-paths "a gated file renamed away"
build && mkdir checker/src/infer && git mv checker/src/infer.rs checker/src/infer/mod.rs && commit
expect pass gate-paths "a gated file split into its directory"
build && echo 'rust ^gone/' >> .github/path-groups && commit
expect fail gate-paths "a path group naming nothing"

build && printf '#[path = "../../a/src/common.rs"]\nmod common;\n' > b/tests/u.rs && commit
expect fail path-includes "a second cross-crate include"
build && touch b/tests/near.rs && printf '#[path = "near.rs"]\nmod near;\n' > b/tests/v.rs && commit
expect pass path-includes "an include inside the same crate"

build && echo 'pub fn area(s: &dyn Shape) {}' >> a/src/lib.rs && commit
expect fail dyn-trait "a new dyn use"
build && echo 'pub(crate) trait Paint {}' > a/src/paint.rs && commit
expect fail dyn-trait "a new trait"
build && echo '' > a/src/lib.rs && commit
expect fail dyn-trait "an allowlist entry nothing uses"

[ $status -eq 0 ] && echo "structure-test: ok"
exit $status
