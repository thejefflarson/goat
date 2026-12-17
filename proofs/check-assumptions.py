#!/usr/bin/env python3
"""Check the headline theorems against the pinned list in assumptions.expected.

assumptions.expected holds each theorem's fully qualified name
(Goat.Soundness.Sound.soundness), one per line. This script generates a scratch
.v from that list and nothing else: one `Require Import` per module and, per
theorem, a marker line followed by `Print Assumptions <qualified name>.` Every
block must read "Closed under the global context", except OPEN_THEOREM's, which
must list exactly the two parameters in OPEN_AXIOMS. It then re-typechecks the
defining modules and their dependencies with `rocqchk` (about 45 s), which reads
the .vo files in the kernel without plugins. Each module must be a file
of the project, so a theorem nested in `Module Q ... End Q` cannot stand in.
Compiled with the masking warning on: an absolute name another declaration
shadows is an error. Run it after `make coq`.
"""
import os
import re
import subprocess
import sys
import tempfile

PROOFS = os.path.dirname(os.path.abspath(__file__))
EXPECTED = os.environ.get("EXPECTED", os.path.join(PROOFS, "assumptions.expected"))
OPEN_THEOREM = os.environ.get("OPEN_THEOREM", "Goat.Syntax.Lexer.Text.parse_text_denotes_xid")
OPEN_AXIOMS = os.environ.get(
    "OPEN_AXIOMS", "Goat.Syntax.Lexer.Text.xid_cont_hi Goat.Syntax.Lexer.Text.xid_start_hi"
).split()
QUALIFIED = re.compile(r"^Goat(\.[A-Za-z_][A-Za-z_0-9']*)+\.[A-Za-z_][A-Za-z_0-9']*$")
MARKER = re.compile(r'^"BEGIN (\S+)"(?:%string)?$')


def fail(message, detail=""):
    print("check-assumptions: ERROR: " + message, file=sys.stderr)
    if detail:
        print(detail, file=sys.stderr)
    sys.exit(1)


def is_suffix(printed, qualified):
    return qualified == printed or qualified.endswith("." + printed)


def main():
    names = [l.strip() for l in open(EXPECTED, encoding="utf-8") if l.strip()]
    if len(set(names)) != len(names):
        fail("duplicate entries in " + EXPECTED)
    project = {w for w in open(os.path.join(PROOFS, "_CoqProject")).read().split() if w.endswith(".v")}
    modules = []
    for name in names:
        if not QUALIFIED.match(name):
            fail(f"`{name}` is not a fully qualified name (Goat.Module.name)")
        module = name.rsplit(".", 1)[0]
        if module[len("Goat."):].replace(".", "/") + ".v" not in project:
            fail(f"`{name}`: `{module}` is not a file of the project, so the theorem is nested in a Module")
        if module not in modules:
            modules.append(module)
    if OPEN_THEOREM not in names:
        fail(f"{EXPECTED} does not list {OPEN_THEOREM}")

    script = ["Require Import Stdlib.Strings.String."]
    script += [f"Require Import {m}." for m in modules]
    for name in names:
        script += [f'Check "BEGIN {name}"%string.', f"Print Assumptions {name}."]
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "Check.v")
        open(path, "w").write("\n".join(script) + "\n")
        run = subprocess.run(
            ["rocq", "compile", "-R", PROOFS, "Goat", "-w", "+masking-absolute-name", "Check.v"],
            cwd=tmp, capture_output=True, text=True,
        )
    if run.returncode != 0:
        fail("the generated check does not compile", run.stdout + run.stderr)
    if "masking-absolute-name" in run.stderr:
        fail("a qualified name is masked by another declaration", run.stderr)

    # Re-typecheck every module that defines a pinned theorem, and its
    # dependencies, from the .vo files in the kernel, without plugins.
    chk = subprocess.run(["rocqchk", "-silent", "-R", PROOFS, "Goat"] + modules, capture_output=True, text=True)
    if chk.returncode != 0:
        fail("rocqchk rejected a compiled module", chk.stdout + chk.stderr)

    blocks, current, skip = {}, None, False
    for line in run.stdout.splitlines():
        m = MARKER.match(line)
        if m:
            current, skip = m.group(1), True
            blocks[current] = []
        elif skip:
            skip = False
            if line.strip() != ": string":
                fail("unexpected output after a marker", line)
        elif current is not None:
            blocks[current].append(line.rstrip())
    if list(blocks) != names:
        fail("the markers in the output do not match the pinned list", run.stdout)
    closed = 0
    for name, block in blocks.items():
        block = [l for l in block if l]
        if name == OPEN_THEOREM:
            printed = [l.split(" : ")[0] for l in block[1:]]
            ok = block[:1] == ["Axioms:"] and len(printed) == len(OPEN_AXIOMS) and all(
                any(is_suffix(p, a) for a in OPEN_AXIOMS) for p in printed
            ) and all(any(is_suffix(p, a) for p in printed) for a in OPEN_AXIOMS)
            if not ok:
                fail(f"{name} must rest on exactly {' '.join(OPEN_AXIOMS)}", "\n".join(block))
        elif block != ["Closed under the global context"]:
            fail(f"{name} is not closed", "\n".join(block))
        else:
            closed += 1
    shorts = ", ".join(n.rsplit(".", 1)[1] for n in names if n != OPEN_THEOREM)
    print(f"check-assumptions: {closed} theorems closed: {shorts}; "
          f"{OPEN_THEOREM.rsplit('.', 1)[1]} rests on {' '.join(a.rsplit('.', 1)[1] for a in OPEN_AXIOMS)} alone -- ok.")


main()
