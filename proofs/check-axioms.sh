#!/bin/sh
# Fail on any axiom, parameter or admit in proofs/**/*.v beyond the lexer's two
# Unicode parameters. Variable, Hypothesis and Context are assumptions only outside a
# Section or Module, where Rocq does not discharge them.
pre='^[[:space:]]*(#\\[[^]]*\\][[:space:]]*|(Local|Global|Polymorphic|Monomorphic)[[:space:]]+)*'
bad=$(awk -v pre="$pre" '
  FNR == 1 { depth = 0 }
  $0 ~ pre "(Section[[:space:]]+[A-Za-z_0-9]+|Module[[:space:]]+[A-Za-z_0-9]+)[[:space:]]*\\." { depth++ }
  $0 ~ "^[[:space:]]*End[[:space:]]+[A-Za-z_0-9]+[[:space:]]*\\." { depth-- }
  $0 ~ pre "(Axioms?|Parameters?|Conjecture)[[:space:]]+[A-Za-z_(]" ||
  $0 ~ pre "(Admitted|Abort)[[:space:]]*\\." ||
  $0 ~ pre "Admit[[:space:]]+Obligations" ||
  $0 ~ pre "(Unset|Set)[[:space:]]+(Guard|Positivity|Universe)[[:space:]]+Checking" ||
  $0 ~ "(^|[^A-Za-z_])(admit|give_up)[[:space:]]*[.;]" ||
  (depth == 0 && $0 ~ pre "(Hypothesis|Hypotheses|Variables?|Context)[[:space:]]+[A-Za-z_({`]") {
    print FILENAME ":" FNR ":" $0 }
' $(find . -name '*.v' -not -path './_differential/*' -not -path './verus/*' | sort) | grep -vE '^\./Syntax/Lexer/Text\.v:[0-9]+:Parameter (xid_start_hi|xid_cont_hi) : nat -> bool\.$')
if [ -n "$bad" ]; then
  echo "ERROR: axiom, parameter, admit or disabled check outside the allowance:"; echo "$bad"; exit 1
fi
echo "check-axioms: no axiom, parameter or admit in proofs/**/*.v beyond the lexer's Unicode parameters -- ok."
