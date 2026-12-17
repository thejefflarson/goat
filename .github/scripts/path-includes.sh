#!/usr/bin/env bash
# A `#[path = "..."]` that reaches into another crate shares a file without a crate boundary, so
# their number may fall but never rise past the count in .github/structure/cross-crate-path-includes.
# A crate is the nearest directory above a file that holds a Cargo.toml.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"

record=.github/structure/cross-crate-path-includes
root=$(pwd -P)

crate_of() {
  local dir=$1
  while [ "$dir" != "$root" ] && [ ! -f "$dir/Cargo.toml" ]; do dir=$(dirname "$dir"); done
  echo "$dir"
}

count=0
while IFS=: read -r file line target; do
  from=$(cd "$(dirname "$file")" && pwd -P)
  to_dir=$(cd "$from/$(dirname "$target")" 2>/dev/null && pwd -P) || {
    echo "::error file=$file,line=$line::#[path] target $target does not exist" >&2
    exit 1
  }
  if [ "$(crate_of "$from")" != "$(crate_of "$to_dir")" ]; then
    echo "$file:$line -> $target"
    count=$((count + 1))
  fi
done < <(git grep -nE '#\[path *= *"[^"]+"\]' -- '*.rs' \
  | sed -E 's/^([^:]+):([0-9]+):.*#\[path *= *"([^"]+)"\].*/\1:\2:\3/')

allowed=$(grep -Ev '^(#|$)' "$record")
if [ "$count" -gt "$allowed" ]; then
  echo "::error::$count cross-crate #[path] includes, over the recorded $allowed. Share the code through a crate dependency instead (ADR 0046)." >&2
  exit 1
fi
if [ "$count" -lt "$allowed" ]; then
  echo "::warning::$count cross-crate #[path] includes, under the recorded $allowed; lower $record to $count."
fi
echo "path-includes: $count cross-crate, $allowed allowed"
