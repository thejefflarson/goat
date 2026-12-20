#!/usr/bin/env bash
# Every workspace member's package name appears in docs/architecture.md, so a new crate is mapped.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"

status=0
members=$(awk '/^members = \[/{p=1;next} p&&/^\]/{exit} p{gsub(/[" ,]/,""); print}' Cargo.toml)
for dir in $members; do
  name=$(sed -n 's/^name = "\(.*\)"/\1/p' "$dir/Cargo.toml" | head -n1)
  grep -Fq "\`$name\`" docs/architecture.md || {
    echo "::error::workspace member '$name' ($dir) is not named in docs/architecture.md; add it to the crate tables." >&2
    status=1
  }
done

[ $status -eq 0 ] && echo "workspace-docs: ok"
exit $status
