#!/usr/bin/env bash
# Tests headers-check.sh against the real web/nginx.conf and against configs that break it.
set -euo pipefail
cd "$(dirname "$0")/../.."

check=.github/scripts/headers-check.sh
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
status=0

fail() {
  echo "::error::headers-test: $*" >&2
  status=1
}

isolation='add_header Cross-Origin-Opener-Policy same-origin always;
    add_header Cross-Origin-Embedder-Policy require-corp always;
    add_header Cross-Origin-Resource-Policy same-origin always;'

# conf NAME SERVER_BODY writes a config whose server block holds SERVER_BODY.
conf() {
  printf 'server {\n    listen 8080;\n    %s\n}\n' "$2" >"$dir/$1"
}

# accepts NAME / rejects NAME: the check passes / fails on the config.
accepts() { "$check" "$dir/$1" >/dev/null 2>&1 || fail "$1 should pass"; }
rejects() { ! "$check" "$dir/$1" >/dev/null 2>&1 || fail "$1 should fail"; }

"$check" web/nginx.conf >/dev/null || fail "web/nginx.conf must pass"

conf good "$isolation
    location / { try_files \$uri =404; }"
accepts good

conf commented "$isolation
    location / {
        # add_header X-Frame-Options DENY;
        try_files \$uri =404;
    }"
accepts commented

conf in_location "$isolation
    location / { try_files \$uri =404; }
    location ~ \\.wasm\$ { add_header Cache-Control immutable; }"
rejects in_location

conf in_nested_if "$isolation
    location / {
        if (\$request_uri ~ ^/v/) {
            add_header Cache-Control immutable;
        }
    }"
rejects in_nested_if

conf no_coep "add_header Cross-Origin-Opener-Policy same-origin always;
    add_header Cross-Origin-Resource-Policy same-origin always;
    location / { try_files \$uri =404; }"
rejects no_coep

conf wrong_coep "add_header Cross-Origin-Opener-Policy same-origin always;
    add_header Cross-Origin-Embedder-Policy credentialless always;
    add_header Cross-Origin-Resource-Policy same-origin always;
    location / { try_files \$uri =404; }"
rejects wrong_coep

conf no_always "add_header Cross-Origin-Opener-Policy same-origin;
    add_header Cross-Origin-Embedder-Policy require-corp always;
    add_header Cross-Origin-Resource-Policy same-origin always;
    location / { try_files \$uri =404; }"
rejects no_always

conf no_root_location "$isolation
    location = /healthz { return 200; }"
rejects no_root_location

[ $status -eq 0 ] && echo "headers-test: ok"
exit $status
