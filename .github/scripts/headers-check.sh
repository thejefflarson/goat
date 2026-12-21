#!/usr/bin/env bash
# Usage: headers-check.sh [nginx.conf]
#
# The editor page is cross-origin isolated only if every response carries COOP, COEP and CORP:
# the page (`/`), its assets (`/v/<build>/*.wasm`) and the worker script
# (`/v/<build>/dist/worker.js`), which is how SharedArrayBuffer and shared WebAssembly memory
# stay available (ADR 0021, ADR 0048). nginx drops every server-level add_header from a block
# that declares one of its own, so a single add_header inside a location silently strips the
# isolation headers from what that location serves. This fails when the three are not declared
# once, at server level, with `always`, or when any add_header sits in a location (or any other
# block below the server), so every path inherits them.
set -euo pipefail
cd "$(dirname "$0")/../.."

conf=${1:-web/nginx.conf}
status=0

fail() {
  echo "::error file=$conf::headers-check: $*" >&2
  status=1
}

# `depth|block|directive` for each add_header, where block is the innermost enclosing block's
# first word (server, location, if, ...). Comments are dropped.
declared=$(awk '
  {
    sub(/#.*/, "")
    line = $0
    while (match(line, /[{}]/)) {
      before = substr(line, 1, RSTART - 1)
      if (before ~ /add_header/) emit(before)
      if (substr(line, RSTART, 1) == "{") {
        split(before, words, " ")
        stack[++depth] = (words[1] == "" ? "?" : words[1])
      } else if (depth > 0) depth--
      line = substr(line, RSTART + 1)
    }
    if (line ~ /add_header/) emit(line)
  }
  function emit(text) {
    gsub(/^[ \t]+|[ \t;]+$/, "", text)
    print depth "|" (depth > 0 ? stack[depth] : "main") "|" text
  }
' "$conf")

while IFS='|' read -r depth block directive; do
  [ -n "$directive" ] || continue
  [ "$block" = server ] || fail "'$directive' is inside a '$block' block; nginx then drops the server-level add_header lines from what it serves. Declare headers once, at server level."
done <<<"$declared"

server_level=$(awk -F'|' '$2 == "server" { print $3 }' <<<"$declared")

require() {
  grep -Eq "^add_header +$1 +$2( +always)?;?\$" <<<"$server_level" || fail "server level lacks 'add_header $1 $2 always'"
  grep -Eq "^add_header +$1 +$2 +always;?\$" <<<"$server_level" || fail "'$1' must be sent with 'always', or error responses lose it"
}

require Cross-Origin-Opener-Policy same-origin
require Cross-Origin-Embedder-Policy require-corp
require Cross-Origin-Resource-Policy same-origin

grep -Eq '^[[:space:]]*location[[:space:]]+/[[:space:]]*\{' "$conf" || fail "no 'location /' serves the page, the /v/<build>/ assets and the worker script"

[ $status -eq 0 ] && echo "headers-check: ok"
exit $status
