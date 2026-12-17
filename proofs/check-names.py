#!/usr/bin/env python3
"""Fail when a top-level name is defined in more than one proofs/**/*.v file.

Two files that define the same name cannot be imported together, and a reader
cannot tell which one a reference means. names.allow lists the duplicates that
are intentional, one `name  # reason` per line.
"""
import collections
import glob
import os
import re
import sys

KEYWORDS = (
    "Definition|Fixpoint|CoFixpoint|Inductive|CoInductive|Lemma|Theorem|Corollary|"
    "Fact|Remark|Proposition|Record|Class|Instance|Ltac|Function|Variant|Parameter|Axiom"
)
DEFINITION = re.compile(
    r"^[ \t]*(?:#\[[^\]]*\][ \t]*)*(?:Local[ \t]+)?(" + KEYWORDS + r")[ \t]+([A-Za-z_][\w']*)",
    re.M,
)
MUTUAL = re.compile(r"^[ \t]*with[ \t]+([A-Za-z_][\w']*)[ \t\n(:{]", re.M)
COMMENT = re.compile(r"\(\*.*?\*\)", re.S)


def definitions(path):
    text = COMMENT.sub("", open(path, encoding="utf-8").read())
    for m in DEFINITION.finditer(text):
        if not m.group(0).lstrip().startswith("Local"):
            yield m.group(2)
    for m in MUTUAL.finditer(text):
        yield m.group(1)


def allowed(path):
    names = set()
    for line in open(path, encoding="utf-8"):
        line = line.split("#", 1)[0].strip()
        if line:
            names.add(line)
    return names


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    os.chdir(here)
    where = collections.defaultdict(set)
    for path in sorted(glob.glob("**/*.v", recursive=True)):
        for name in definitions(path):
            where[name].add(path)
    allow = allowed("names.allow")
    clashes = {n: sorted(fs) for n, fs in where.items() if len(fs) > 1 and n not in allow}
    stale = sorted(n for n in allow if len(where.get(n, ())) < 2)
    for n, fs in sorted(clashes.items()):
        print(f"check-names: `{n}` is defined in {', '.join(fs)}", file=sys.stderr)
    for n in stale:
        print(f"check-names: names.allow lists `{n}`, which is no longer duplicated", file=sys.stderr)
    if clashes or stale:
        sys.exit(1)
    print(f"check-names: no duplicated top-level names ({len(allow)} allowed) -- ok.")


main()
