"""Tests for the harness, the comparison and the board script. Run: python3 -m unittest discover bench"""

import contextlib
import io
import json
import os
import stat
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import board  # noqa: E402
import compare  # noqa: E402
import run  # noqa: E402

FAKE_GOAT = """#!/bin/sh
# A stand-in for the goat CLI: `run` and the program `build` writes print 42.
case "$1" in
  run)
    case "$*" in
      *--interpret*) {interpret} ;;
    esac
    echo 42 ;;
  build)
    {build}
    out=""
    while [ $# -gt 0 ]; do [ "$1" = "-o" ] && out="$2"; shift; done
    printf '#!/bin/sh\\necho 42\\n' > "$out"; chmod +x "$out" ;;
esac
"""
# What the new CLI does with the probe program (a turtle command): trap on the interpreter.
SUPPORTS_INTERPRET = 'case "$*" in *probe.goat*) echo trap >&2; exit 1;; esac; echo 42; exit 0'
# What an old CLI does: ignore the flag and run the program on wasmtime.
IGNORES_INTERPRET = "true"


def fake_goat(directory, interpret=SUPPORTS_INTERPRET, build="true"):
    path = os.path.join(directory, "goat")
    with open(path, "w") as f:
        f.write(FAKE_GOAT.format(interpret=interpret, build=build))
    os.chmod(path, os.stat(path).st_mode | stat.S_IXUSR)
    return path


def measure(goat, *extra):
    out = os.path.join(os.path.dirname(goat), "out.json")
    with contextlib.redirect_stderr(io.StringIO()):
        status = run.main(["--goat", goat, "--reps", "1", "--slow-reps", "1", "--out", out, *extra])
    with open(out) as f:
        return status, json.load(f)


def cell(document, engine, workload, threads=None):
    [found] = [
        r for r in document["results"]
        if (r["engine"], r["workload"], r["threads"]) == (engine, workload, threads)
    ]
    return found


class HarnessTests(unittest.TestCase):
    def test_every_engine_and_thread_count_is_measured(self):
        with tempfile.TemporaryDirectory() as d:
            status, doc = measure(fake_goat(d))
        self.assertEqual(status, 0)
        self.assertEqual(doc["platform"], run.platform_name())
        for engine in ("wasmtime", "native"):
            for threads in (1, 2, 4, 8):
                self.assertEqual(cell(doc, engine, "mandelbrot", threads)["status"], "ok")
        self.assertEqual(cell(doc, "interpreter", "mandelbrot")["status"], "ok")
        self.assertEqual(cell(doc, "pulley", "particles")["status"], "ok")
        self.assertEqual(cell(doc, "native", "rc_list")["output"], "42")
        self.assertEqual(len(doc["load_avg_before"]), 3)

    def test_a_binary_without_run_interpret_is_n_a_not_a_failure(self):
        with tempfile.TemporaryDirectory() as d:
            status, doc = measure(fake_goat(d, interpret=IGNORES_INTERPRET))
        self.assertEqual(status, 0)
        old = cell(doc, "interpreter", "particles")
        self.assertEqual(old["status"], "n/a")
        self.assertIn("--interpret", old["reason"])
        self.assertEqual(cell(doc, "wasmtime", "particles")["status"], "ok")

    def test_an_engine_that_cannot_build_is_n_a_with_the_reason(self):
        with tempfile.TemporaryDirectory() as d:
            status, doc = measure(fake_goat(d, build="echo no clang >&2; exit 1"))
        self.assertEqual(status, 0)
        native = cell(doc, "native", "particles")
        self.assertEqual(native["status"], "n/a")
        self.assertIn("no clang", native["reason"])

    def test_engines_that_disagree_fail_the_run(self):
        results = [
            {"status": "ok", "workload": "w", "output": "a"},
            {"status": "ok", "workload": "w", "output": "b"},
            {"status": "n/a", "workload": "v", "output": None},
        ]
        self.assertEqual(run.mismatches(results), ["w"])

    def test_a_workload_can_be_chosen(self):
        with tempfile.TemporaryDirectory() as d:
            _, doc = measure(fake_goat(d), "--workloads", "rc_list", "--engines", "wasmtime")
        self.assertEqual([(r["workload"], r["engine"]) for r in doc["results"]], [("rc_list", "wasmtime")])


PARTICLES = ("particles", "native", None)


def document(platform="x86_64-linux", cells=()):
    results = []
    for (workload, engine, threads), (ms, instructions) in dict(cells).items():
        results.append({
            "workload": workload, "engine": engine, "threads": threads, "status": "ok",
            "min_ms": ms, "instructions": instructions, "load_1m": 1.0,
        })
    return {"platform": platform, "load_avg_before": [1.0, 1.0, 1.0], "results": results}


def compare_files(base, current, *flags):
    with tempfile.TemporaryDirectory() as d:
        paths = []
        for name, doc in (("base", base), ("current", current)):
            paths.append(os.path.join(d, name + ".json"))
            with open(paths[-1], "w") as f:
                json.dump(doc, f)
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            status = compare.main([*paths, *flags])
    return status, out.getvalue(), err.getvalue()


class CompareTests(unittest.TestCase):
    def test_reports_the_change_and_exits_zero_without_thresholds(self):
        base = document(cells={PARTICLES: (100.0, 1000)})
        base["results"][0].update(workload="particles", engine="native", threads=None)
        current = document(cells={PARTICLES: (150.0, 1100)})
        current["results"][0].update(workload="particles", engine="native", threads=None)
        status, out, _ = compare_files(base, current)
        self.assertEqual(status, 0)
        self.assertIn("+50.0%", out)
        self.assertIn("+10.0%", out)
        self.assertIn("- native: +50.0% over 1 cells", out)

    def test_thresholds_fail_only_when_given_and_passed(self):
        base = document(cells={PARTICLES: (100.0, 1000)})
        current = document(cells={PARTICLES: (150.0, 1100)})
        self.assertEqual(compare_files(base, current, "--wall-fail", "60")[0], 0)
        status, _, err = compare_files(base, current, "--wall-fail", "30")
        self.assertEqual(status, 1)
        self.assertIn("wall time +50.0%", err)
        self.assertEqual(compare_files(base, current, "--instructions-fail", "5")[0], 1)

    def test_an_empty_baseline_has_nothing_to_compare(self):
        placeholder = {"platform": "x86_64-linux", "results": []}
        status, out, _ = compare_files(placeholder, document(cells={PARTICLES: (1.0, None)}), "--wall-fail", "1")
        self.assertEqual(status, 0)
        self.assertIn("nothing to compare", out)

    def test_platforms_do_not_compare(self):
        status, _, err = compare_files(document("aarch64-darwin"), document("x86_64-linux"))
        self.assertEqual(status, 2)
        self.assertIn("cannot compare", err)


class BoardTests(unittest.TestCase):
    SERIAL = "ESP-ROM:esp32c3-api1-20210207\r\n\x1b[0;32mI (31) boot: ok\x1b[0m\r\ngoat: pre-init\r\n900\r\n"

    def args(self, *extra):
        import argparse
        return argparse.Namespace(board="c3", program="tasks_stress", expect_lines=1, elapsed_ms=None, **dict(extra))

    def test_one_json_line_from_serial_output(self):
        record = board.summarize(self.SERIAL, self.args(), 12.5)
        self.assertEqual(record["status"], "ok")
        self.assertEqual(record["output"], "900")
        self.assertEqual(record["lines"], 1)
        self.assertEqual(record["elapsed_ms"], 12.5)
        self.assertEqual(json.loads(json.dumps(record, sort_keys=True)), record)

    def test_silence_is_n_a(self):
        record = board.summarize("goat: pre-init\r\n", self.args(), 0.0)
        self.assertEqual(record["status"], "n/a")

    def test_the_callers_clock_wins(self):
        args = self.args()
        args.elapsed_ms = 900.0
        self.assertEqual(board.summarize(self.SERIAL, args, 1.0)["elapsed_ms"], 900.0)

    def test_the_script_prints_exactly_one_line(self):
        out = io.StringIO()
        stdin = sys.stdin
        sys.stdin = io.StringIO(self.SERIAL)
        try:
            with contextlib.redirect_stdout(out):
                board.main(["--board", "c3", "--program", "tasks_stress", "--expect-lines", "1"])
        finally:
            sys.stdin = stdin
        self.assertEqual(len(out.getvalue().splitlines()), 1)


if __name__ == "__main__":
    unittest.main()
