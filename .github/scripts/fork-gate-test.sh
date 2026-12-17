#!/usr/bin/env bash
# Every required check must have a GitHub-hosted job of the same name that fails fork PRs: a skipped
# required check counts as passing, so without it a fork PR would merge unchecked. Run from the repo root.
set -euo pipefail
required="check wasm32 firmware web-runtime coq proof-gate native-macos native-ok verus"
status=0
for name in $required; do
  [ "$name" = proof-gate ] && continue # runs on ubuntu-latest for every PR already
  hits=$(grep -lE "^    name: $name$" .github/workflows/*.yml || true)
  if [ -z "$hits" ]; then
    echo "no fork-gate job named $name"
    status=1
    continue
  fi
  for f in $hits; do
    job=$(grep -B1 -E "^    name: $name$" "$f" | head -1)
    block=$(awk -v j="$job" '$0==j{p=1;next} p&&/^  [a-z0-9-]+:$/{exit} p' "$f")
    for want in "runs-on: ubuntu-latest" "head.repo.full_name != github.repository" "exit 1"; do
      grep -qF -- "$want" <<<"$block" || { echo "$f: $name fork-gate job lacks '$want'"; status=1; }
    done
    if grep -q "uses:" <<<"$block"; then echo "$f: $name fork-gate job must not use actions or checkout"; status=1; fi
  done
done
exit $status
