#!/usr/bin/env python3
"""Fail on any axiom, parameter or admit in proofs/**/*.v beyond the lexer's two
Unicode parameters.

The compiler's .glob files are the authority on axioms: Parameter, Axiom,
Conjecture, and a Hypothesis, Variable or Context outside a Section all become an
`ax` entry, whatever Module or Section surrounds them. (A Section variable is a
`var` entry, which the Section discharges.) The textual scan covers what the
glob cannot show: a proof closed by Admitted, admit or give_up, Abort, Admit
Obligations, or a disabled guard, positivity or universe check. Run it after
`make coq`.

It also refuses what the build would otherwise trust: a tracked .vo, .glob or plugin
source, a _CoqProject entry beyond `-R . Goat` and .v files, a .vo with no .v in the
project, and `Declare ML Module` or `Load` in a source.
"""
import glob
import importlib.util
import os
import re
import subprocess
import sys

PROOFS = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("check_names", os.path.join(PROOFS, "check-names.py"))
check_names = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check_names)

ALLOWED = os.environ.get(
    "ALLOWED_AXIOMS", "Goat.Syntax.Lexer.Text.xid_start_hi Goat.Syntax.Lexer.Text.xid_cont_hi"
).split()
TEXTUAL = re.compile(
    r"\b(?:Admitted|Abort)\s*\.|(?<![\w'])(?:admit|give_up)\b|\bAdmit\s+Obligations\b"
    r"|\b(?:Unset|Set)\s+(?:Guard|Positivity|Universe)\s+Checking\b"
    r"|\bDeclare\s+ML\s+Module\b|\bLoad\s+(?:Verbose\s+)?[\"\w]"
)
BINARIES = re.compile(r"\.(vo|vos|vok|glob|ml|mlg|mli|cmxs|cmx|cma)$")
COQ_PROJECT_FLAGS = ["-R", ".", "Goat"]


def build_artifacts(listed):
    """Problems with what the build trusts: tracked binaries, odd _CoqProject entries, stray .vo files."""
    bad = []
    words = open(os.path.join(PROOFS, "_CoqProject")).read().split()
    extra = [w for w in words if not w.endswith(".v")]
    if extra != COQ_PROJECT_FLAGS:
        bad.append(f"_CoqProject has entries other than `{' '.join(COQ_PROJECT_FLAGS)}` and .v files: {' '.join(extra)}")
    try:
        tracked = subprocess.run(["git", "ls-files", "--", "."], cwd=PROOFS, capture_output=True, text=True)
    except OSError as e:
        tracked = None
        bad.append(f"cannot list tracked files, so cannot rule out committed build output: {e}")
    if tracked is not None and tracked.returncode != 0:
        bad.append(f"cannot list tracked files, so cannot rule out committed build output: {tracked.stderr.strip()}")
    elif tracked is not None:
        bad += [f"tracked build output or plugin: {f}" for f in tracked.stdout.split() if BINARIES.search(f)]
    known = set(listed)
    for path in glob.glob(os.path.join(PROOFS, "**/*"), recursive=True):
        rel = os.path.relpath(path, PROOFS)
        if rel.startswith(("_differential/", "verus/")) or not re.search(r"\.(vo|vos|vok)$", rel):
            continue
        if rel[: rel.rindex(".")] + ".v" not in known:
            bad.append(f"compiled file without a project source: {rel}")
    return bad



def main():
    listed = [w for w in open(os.path.join(PROOFS, "_CoqProject")).read().split() if w.endswith(".v")]
    sources = sorted(
        {os.path.join(PROOFS, f) for f in listed}
        | {f for f in glob.glob(os.path.join(PROOFS, "**/*.v"), recursive=True)
           if "/_differential/" not in f and "/verus/" not in f}
    )
    if not listed:
        sys.exit("check-axioms: scanned no files")
    bad = build_artifacts(listed)
    for path in sources:
        rel = os.path.relpath(path, PROOFS)
        text = check_names.blank_comments(open(path, encoding="utf-8", errors="surrogateescape").read())
        for m in TEXTUAL.finditer(text):
            bad.append(f"{rel}:{text.count(chr(10), 0, m.start()) + 1}: {m.group(0).strip()}")
    for rel in listed:
        glob_path = os.path.join(PROOFS, rel[:-2] + ".glob")
        if not os.path.exists(glob_path):
            sys.exit(f"check-axioms: {rel[:-2]}.glob is missing; run `make coq` first")
        module = "Goat." + rel[:-2].replace("/", ".")
        for line in open(glob_path, encoding="utf-8", errors="replace"):
            parts = line.rstrip("\n").split(" ")
            if len(parts) >= 4 and parts[0] == "ax":
                name = module + "." + (parts[3] if parts[2] == "<>" else parts[2] + "." + parts[3])
                if name not in ALLOWED:
                    bad.append(f"{rel}: axiom `{name}`")
    if bad:
        print("check-axioms: ERROR: axiom, parameter, admit or disabled check outside the allowance:", file=sys.stderr)
        print("\n".join(bad), file=sys.stderr)
        sys.exit(1)
    print(f"check-axioms: no axiom, parameter or admit in {len(listed)} files beyond the lexer's Unicode parameters -- ok.")


main()
