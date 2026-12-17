#!/usr/bin/env bash
# The proof gate (ADR 0037, decision 4): a PR that changes the grammar, the checker's typing or
# the prelude without touching proofs/ fails, unless it carries the `no-semantics-change` label
# and a body line `No semantics change: <reason>`.
#
# With BASE set (HEAD defaults to HEAD), the changed paths are `git diff BASE...HEAD`, and a diff
# that fails fails the gate. Without BASE, the paths are read from stdin. LABELS holds the label
# names, one per line (a literal `\n` between names, as GitHub's join() writes it, also separates
# them); BODY holds the PR body.
# `proof-gate.sh --patterns` prints the gated patterns, one per line, for the gate-path lint.
#
# A gated path is a file or a directory of the same name, so splitting checker/src/infer.rs into
# checker/src/infer/ keeps it gated.
set -euo pipefail

gated_patterns=(
  '^grammar/goat\.peg$'
  '^checker/src/infer(\.rs|/.+)$'
  '^checker/src/lower(\.rs|/.+)$'
  '^checker/src/ty(\.rs|/.+)$'
  '^prelude/prelude\.goat$'
)

if [ "${1:-}" = --patterns ]; then
  printf '%s\n' "${gated_patterns[@]}"
  exit 0
fi

if [ -n "${BASE+set}" ]; then
  changed=$(git diff --name-only "$BASE...${HEAD:-HEAD}")
else
  changed=$(cat)
fi

# ADR 0037's 2026-12-03 amendment and ADR 0045 decision 8: Verus gates these, and the label
# does not waive it.
if grep -Eq '^(unify|cert)/' <<<"$changed"; then
  echo "::notice::unify/** or cert/** changed: the verus check must pass; the no-semantics-change label does not waive it."
fi

gated=$(grep -E -f <(printf '%s\n' "${gated_patterns[@]}") <<<"$changed" || true)
if [ -z "$gated" ]; then
  echo "No gated paths changed."
  exit 0
fi

if grep -q '^proofs/' <<<"$changed"; then
  echo "Gated paths changed together with proofs/."
  exit 0
fi

body=${BODY:-}
if grep -qx 'no-semantics-change' < <(printf '%b\n' "${LABELS:-}") \
  && grep -Eq '^No semantics change:[[:space:]]*[^[:space:]]' <<<"${body//$'\r'/}"; then
  echo "Waived: no-semantics-change label and reason present."
  exit 0
fi

echo "::error::This PR changes language-defining paths without changing proofs/:"
echo "$gated"
echo "Update the proofs (ADR 0037), or add the no-semantics-change label and a body line starting 'No semantics change:' with the reason."
exit 1
