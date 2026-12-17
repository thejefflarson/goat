#!/usr/bin/env python3
"""Fail when a proofs/**/*.v or *.ott comment cites a docs/**/*.md file that does not exist."""
import pathlib
import re
import sys

PROOFS = pathlib.Path(__file__).resolve().parent
ROOT = PROOFS.parent
CITE = re.compile(r"docs/[A-Za-z0-9_./-]*[A-Za-z0-9_]\.md")

missing = []
for path in sorted([*PROOFS.rglob("*.v"), *PROOFS.rglob("*.ott")]):
    if "coq-toolchain" in path.parts:
        continue
    text = path.read_text(encoding="utf-8", errors="replace")
    for cited in sorted(set(CITE.findall(text))):
        if not (ROOT / cited).is_file():
            missing.append(f"{path.relative_to(PROOFS)}: {cited}")

if missing:
    print("ERROR: proofs cite docs that do not exist:")
    print("\n".join(missing))
    sys.exit(1)
print("every docs/ path cited in proofs/ exists.")
