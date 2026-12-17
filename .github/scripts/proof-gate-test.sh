#!/usr/bin/env bash
# Feeds proof-gate.sh synthetic PRs and checks each verdict.
set -euo pipefail
cd "$(dirname "$0")/../.."
unset BASE HEAD

gate=.github/scripts/proof-gate.sh
status=0
reason='No semantics change: diagnostic wording only.'

# check pass|fail NAME LABELS BODY PATH...
check() {
  local want=$1 name=$2 labels=$3 body=$4 got
  shift 4
  if printf '%s\n' "$@" | LABELS=$labels BODY=$body "$gate" >/dev/null; then got=pass; else got=fail; fi
  if [ "$got" != "$want" ]; then
    echo "::error::proof-gate-test: $name: want $want, got $got" >&2
    status=1
  fi
}

check fail "a gated file" '' '' checker/src/infer.rs
check fail "a file under a gated directory" '' '' checker/src/infer/expr.rs
check fail "lower/ split" '' '' checker/src/lower/pattern.rs
check fail "ty/ split" '' '' checker/src/ty/mod.rs
check fail "the grammar" '' '' grammar/goat.peg
check fail "the prelude" '' '' prelude/prelude.goat
check pass "a name that only starts like a gated one" '' '' checker/src/inferx.rs
check pass "a sibling of a gated file" '' '' checker/src/types.rs
check pass "another prelude file" '' '' prelude/turtle.goat
check pass "no gated path" '' '' README.md docs/adr/0001.md
check pass "proofs/ changed too" '' '' checker/src/infer/expr.rs proofs/Calculus/Defs.v
check pass "label and reason" 'no-semantics-change' "$reason" checker/src/infer.rs
check pass "label among others, CRLF body" 'docs\nno-semantics-change' $'Intro\r\nNo semantics change: wording.\r\n' checker/src/ty.rs
check fail "label without reason" 'no-semantics-change' 'Just a refactor.' checker/src/infer.rs
check fail "label with an empty reason" 'no-semantics-change' 'No semantics change:   ' checker/src/infer.rs
check fail "reason without label" '' "$reason" checker/src/infer.rs
check pass "unify alone is Verus's to gate" '' '' unify/src/lib.rs
check pass "cert alone is Verus's to gate" '' '' cert/src/check.rs

notice=$(printf '%s\n' cert/src/check.rs | "$gate")
grep -q '::notice::unify/\*\* or cert/\*\*' <<<"$notice" || {
  echo "::error::proof-gate-test: a cert/ change must print the Verus notice" >&2
  status=1
}

if BASE=0000000000000000000000000000000000000000 "$gate" </dev/null >/dev/null 2>&1; then
  echo "::error::proof-gate-test: a git diff that fails must fail the gate" >&2
  status=1
fi
if ! BASE=$(git rev-parse HEAD) HEAD=HEAD "$gate" </dev/null >/dev/null; then
  echo "::error::proof-gate-test: an empty diff against BASE must pass" >&2
  status=1
fi

[ $status -eq 0 ] && echo "proof-gate-test: ok"
exit $status
