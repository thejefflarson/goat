#!/usr/bin/env bash
# Fails unless the commit is an ancestor of origin/main, so a release tag cut
# from an unmerged branch never publishes. Usage: require-on-main.sh <sha>
set -euo pipefail

sha=${1:?usage: require-on-main.sh <sha>}

git rev-parse --verify --quiet origin/main >/dev/null \
  || { echo "origin/main is not fetched; cannot verify $sha" >&2; exit 1; }

git merge-base --is-ancestor "$sha" origin/main \
  || { echo "$sha is not an ancestor of origin/main; tag a commit on main" >&2; exit 1; }
