#!/usr/bin/env bash
# Builds the flashing page and serves it for Chrome or Edge on this computer,
# which allows Web Serial on http://localhost.
#
#   web/flash/serve.sh [PORT]
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
[ -d "$here/../node_modules" ] || npm ci --prefix "$here/.."
"$here/build.sh"
exec node "$here/../serve.ts" "$here/site" "${1:-8000}"
