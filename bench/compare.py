#!/usr/bin/env python3
"""Compare two harness results: a table of change per workload, engine and thread count, and the
geometric mean per engine.

    bench/compare.py BASE.json CURRENT.json [--wall-fail PCT] [--instructions-fail PCT]

It reports and exits 0 unless a threshold flag is given and a cell passes it; CI gives them only
to the nightly job, never to a pull request. Wall time is the minimum of the timed runs.
"""

import argparse
import json
import math
import sys


def load(path):
    with open(path) as f:
        return json.load(f)


def cells(document):
    return {
        (r["workload"], r["engine"], r["threads"]): r
        for r in document.get("results", [])
        if r["status"] == "ok"
    }


def percent(base, current):
    return (current / base - 1.0) * 100.0


def geomean_percent(ratios):
    return (math.exp(sum(math.log(r) for r in ratios) / len(ratios)) - 1.0) * 100.0


def compare(base, current):
    """One row per cell both runs measured, and the cells only one of them did."""
    a, b = cells(base), cells(current)
    rows = []
    for key in sorted(a.keys() & b.keys(), key=lambda k: (k[0], k[1], k[2] or 0)):
        old, new = a[key], b[key]
        wall = percent(old["min_ms"], new["min_ms"])
        instructions = None
        if old.get("instructions") and new.get("instructions"):
            instructions = percent(old["instructions"], new["instructions"])
        rows.append((key, old, new, wall, instructions))
    return rows, sorted(a.keys() ^ b.keys(), key=lambda k: (k[0], k[1], k[2] or 0))


def render(base, current, rows, unmatched):
    def load_text(doc):
        return "load " + "/".join(f"{x:.2f}" for x in doc.get("load_avg_before", []))

    out = [
        f"base:    {base.get('commit') or '?'} on {base.get('platform')} ({load_text(base)})",
        f"current: {current.get('commit') or '?'} on {current.get('platform')} ({load_text(current)})",
        "",
        "| workload | engine | threads | base ms | current ms | wall | instructions | load (base, current) |",
        "|---|---|---|---|---|---|---|---|",
    ]
    for (workload, engine, threads), old, new, wall, instructions in rows:
        ins = "n/a" if instructions is None else f"{instructions:+.1f}%"
        out.append(
            f"| {workload} | {engine} | {threads if threads else '-'} | {old['min_ms']:.1f} | "
            f"{new['min_ms']:.1f} | {wall:+.1f}% | {ins} | {old.get('load_1m')}, {new.get('load_1m')} |"
        )
    by_engine = {}
    for (_, engine, _), old, new, _, _ in rows:
        by_engine.setdefault(engine, []).append(new["min_ms"] / old["min_ms"])
    if by_engine:
        out += ["", "Geometric mean of the wall-time change per engine:"]
        out += [f"- {engine}: {geomean_percent(r):+.1f}% over {len(r)} cells" for engine, r in sorted(by_engine.items())]
    if unmatched:
        out += ["", "Measured by only one of the two runs (n/a or new): "
                + ", ".join("/".join(str(p) for p in k if p is not None) for k in unmatched)]
    return "\n".join(out)


def failures(rows, wall_fail, instructions_fail):
    bad = []
    for key, _, _, wall, instructions in rows:
        name = "/".join(str(p) for p in key if p is not None)
        if wall_fail is not None and wall > wall_fail:
            bad.append(f"{name}: wall time {wall:+.1f}% (limit {wall_fail:+.1f}%)")
        if instructions_fail is not None and instructions is not None and instructions > instructions_fail:
            bad.append(f"{name}: instructions {instructions:+.1f}% (limit {instructions_fail:+.1f}%)")
    return bad


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("base")
    parser.add_argument("current")
    parser.add_argument("--wall-fail", type=float, help="exit 1 when a cell's wall time grows more than this percent")
    parser.add_argument("--instructions-fail", type=float, help="exit 1 when a cell's instructions grow more than this percent")
    args = parser.parse_args(argv)

    base, current = load(args.base), load(args.current)
    if base.get("platform") != current.get("platform"):
        print(f"cannot compare {base.get('platform')} with {current.get('platform')}", file=sys.stderr)
        return 2
    rows, unmatched = compare(base, current)
    if not rows:
        print(f"no baseline cells for {current.get('platform')} yet: nothing to compare")
        return 0
    print(render(base, current, rows, unmatched))
    bad = failures(rows, args.wall_fail, args.instructions_fail)
    for line in bad:
        print(f"regression: {line}", file=sys.stderr)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
