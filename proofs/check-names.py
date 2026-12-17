#!/usr/bin/env python3
"""Fail when a global name is defined in more than one proofs/**/*.v file.

Two files that define one name cannot both be imported, and a reader cannot tell
which one a reference means. The compiler's .glob files are the authority on what
a file defines: every definition, proof, inductive, constructor, projection,
scheme, abbreviation, instance and module the compiler created is listed there
with its source offset. Ltac is not in .glob and is read from the source. Entries
the compiler lists but does not export are skipped: `Local` and `#[local]`
declarations, section `Let`s, and abbreviations declared inside a section.

names.allow lists the duplicates that are intentional, one per line:
    name  FileA.v  FileB.v  # reason
The gate fails when the files that define a name differ from the allowed set.
Run it after `make coq`.
"""
import collections
import os
import re
import sys

OTHER_KINDS = {"R", "DIGEST", "binder", "modtype", "sec", "var"}
KINDS = {"def", "prf", "ind", "rec", "constr", "proj", "scheme", "abbrev", "inst", "ax", "mod"}
LOCAL = re.compile(r"^[ \t]*(?:#\[[^\]]*\][ \t]*)*(?:(?:Local|Let)\b|#\[\s*local\b)")
LOCAL_ATTR = re.compile(r"#\[[^\]]*\blocal\b[^\]]*\]")
SECTION = re.compile(r"\bSection[ \t]+[A-Za-z_]\w*[ \t]*\.|\bEnd[ \t]+[A-Za-z_]\w*[ \t]*\.")
LTAC = re.compile(
    r"^[ \t]*(?:#\[[^\]]*\][ \t]*)*((?:(?:Local|Global)[ \t]+)*)Ltac2?[ \t]+([A-Za-z_][\w']*)", re.M
)


def blank_comments(text):
    """Replace comments (nested, string-aware) with spaces, keeping offsets and newlines."""
    out = list(text)
    i, n, depth, in_str = 0, len(text), 0, False
    while i < n:
        two = text[i : i + 2]
        if depth == 0 and not in_str:
            if two == "(*":
                depth, out[i], out[i + 1] = 1, " ", " "
                i += 2
                continue
            if text[i] == '"':
                in_str = True
            i += 1
            continue
        if in_str:
            if text[i] == '"':
                if text[i + 1 : i + 2] == '"':
                    i += 2
                    continue
                in_str = False
            if depth:
                out[i] = " " if text[i] != "\n" else "\n"
            i += 1
            continue
        if two == "(*":
            depth += 1
            out[i] = out[i + 1] = " "
            i += 2
        elif two == "*)":
            depth -= 1
            out[i] = out[i + 1] = " "
            i += 2
        else:
            if text[i] == '"':
                in_str = True
            if text[i] != "\n":
                out[i] = " "
            i += 1
    return "".join(out)


def section_depth_at(text, offset):
    depth = 0
    for m in SECTION.finditer(text, 0, offset):
        depth += 1 if m.group(0).startswith("Section") else -1
    return depth


def definitions(proofs):
    """Return ({name: {file, ...}}, number of .v files scanned, number of .glob files read)."""
    where = collections.defaultdict(set)
    listed = [w for w in open(os.path.join(proofs, "_CoqProject")).read().split() if w.endswith(".v")]
    files = sorted(os.path.join(proofs, f) for f in listed)
    globs = 0
    for path in files:
        rel = os.path.relpath(path, proofs)
        raw = open(path, "rb").read()
        text = blank_comments(raw.decode("utf-8", "surrogateescape"))
        data = text.encode("utf-8", "surrogateescape")
        glob_path = path[:-2] + ".glob"
        if not os.path.exists(glob_path):
            sys.exit(f"check-names: {os.path.relpath(glob_path, proofs)} is missing; run `make coq` first")
        globs += 1
        for line in open(glob_path, encoding="utf-8", errors="replace"):
            parts = line.rstrip("\n").split(" ")
            kind = "F" if parts[0].startswith("F") else (re.match(r"[A-Za-z]*", parts[0]).group(0))
            if kind not in KINDS | OTHER_KINDS | {"F"}:
                sys.exit(f"check-names: unknown .glob kind `{parts[0]}` in {os.path.relpath(glob_path, proofs)}; teach check-names.py and check-axioms.py about it")
            if len(parts) < 4 or parts[0] not in KINDS:
                continue
            start = int(parts[1].split(":")[0])
            name = parts[3] if parts[2] == "<>" else parts[2] + "." + parts[3]
            begin = data.rfind(b"\n", 0, start) + 1
            end = data.find(b"\n", start)
            head = data[begin : end if end >= 0 else len(data)].decode("utf-8", "surrogateescape")
            if LOCAL.match(head) or LOCAL_ATTR.search(head):
                continue
            if parts[0] == "abbrev" and section_depth_at(text, len(data[:start].decode("utf-8", "surrogateescape"))) > 0:
                continue
            where[name].add(rel)
        for m in LTAC.finditer(text):
            if "Local" not in m.group(1):
                where["ltac:" + m.group(2)].add(rel)
    return where, len(files), globs


def read_allow(path):
    allow = {}
    for line in open(path, encoding="utf-8"):
        line = line.split("#", 1)[0].split()
        if line:
            allow[line[0]] = set(line[1:])
    return allow


def main():
    proofs = os.path.dirname(os.path.abspath(__file__))
    where, scanned, globs = definitions(proofs)
    if scanned == 0 or globs == 0:
        sys.exit("check-names: scanned no files")
    allow = read_allow(os.path.join(proofs, "names.allow"))
    problems = []
    for name, files in sorted(where.items()):
        if len(files) > 1 and allow.get(name) != files:
            problems.append(f"`{name}` is defined in {', '.join(sorted(files))}"
                            + (f" (names.allow says {', '.join(sorted(allow[name]))})" if name in allow else ""))
    for name in sorted(allow):
        if len(where.get(name, ())) < 2:
            problems.append(f"names.allow lists `{name}`, which is no longer defined twice")
    for p in problems:
        print("check-names: " + p, file=sys.stderr)
    if problems:
        sys.exit(1)
    print(f"check-names: {len(where)} global names from {scanned} files, none defined twice ({len(allow)} allowed) -- ok.")


if __name__ == "__main__":
    main()
