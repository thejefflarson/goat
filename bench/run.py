#!/usr/bin/env python3
"""Time the benchmark workloads on every engine through the `goat` CLI and write one JSON file.

The harness runs only `goat run`, `goat run --interpret` and `goat build`, so any commit's binary
can be measured, including ones from before an engine or flag existed: a workload or engine the
binary cannot run is recorded as "n/a" with the reason, never as a failure.

    bench/run.py --goat target/release/goat --out results.json
"""

import argparse
import json
import os
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

SCHEMA = 1
HERE = os.path.dirname(os.path.abspath(__file__))
WORKLOADS = os.path.join(HERE, "workloads")
THREAD_COUNTS = (1, 2, 4, 8)
# Workloads that spawn tasks: only these vary with GOAT_THREADS.
THREADED = {"mandelbrot"}
# Engines that run a task to the end at `spawn`, so a thread budget changes nothing.
SERIAL_ENGINES = {"interpreter", "pulley"}
ENGINES = ("interpreter", "wasmtime", "pulley", "native")
RUN_TIMEOUT_S = 900
# A program that runs on any engine with a host and traps on the interpreter, which has none:
# an old binary ignores `--interpret`, so only this tells the two apart.
INTERPRETER_PROBE = "forward(10)\n"


def platform_name():
    machine = {"amd64": "x86_64", "arm64": "aarch64"}.get(
        platform.machine().lower(), platform.machine().lower()
    )
    system = {"darwin": "darwin", "linux": "linux"}.get(sys.platform, sys.platform)
    return f"{machine}-{system}"


def cpu_model():
    if sys.platform == "darwin":
        out = subprocess.run(
            ["sysctl", "-n", "machdep.cpu.brand_string"], capture_output=True, text=True
        )
        return out.stdout.strip() or platform.processor()
    try:
        with open("/proc/cpuinfo") as f:
            for line in f:
                if line.startswith("model name"):
                    return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.processor()


class Invocation:
    """One way to run a workload: argv plus the environment it needs."""

    def __init__(self, argv, env):
        self.argv = argv
        self.env = env

    def run(self):
        start = time.perf_counter()
        done = subprocess.run(
            self.argv,
            env=self.env,
            capture_output=True,
            text=True,
            timeout=RUN_TIMEOUT_S,
        )
        return done, (time.perf_counter() - start) * 1000.0


def environment(engine, threads):
    env = {k: v for k, v in os.environ.items() if k not in ("GOAT_RUNTIME", "GOAT_THREADS")}
    if engine == "pulley":
        env["GOAT_RUNTIME"] = "pulley"
    if threads is not None:
        env["GOAT_THREADS"] = str(threads)
    return env


def perf_instructions(invocation):
    """Instructions retired in user mode by one run, or (None, why not)."""
    if shutil.which("perf") is None:
        return None, "perf is not installed"
    with tempfile.NamedTemporaryFile("r", suffix=".perf") as out:
        done = subprocess.run(
            ["perf", "stat", "-x,", "-e", "instructions:u", "-o", out.name, "--", *invocation.argv],
            env=invocation.env,
            capture_output=True,
            text=True,
            timeout=RUN_TIMEOUT_S,
        )
        if done.returncode != 0:
            return None, "perf stat failed: " + (done.stderr.strip().splitlines() or ["?"])[-1]
        for line in out.read().splitlines():
            fields = line.split(",")
            if len(fields) > 2 and "instructions" in fields[2] and fields[0].isdigit():
                return int(fields[0]), None
    return None, "perf stat reported no instruction count (counters unavailable?)"


class Harness:
    def __init__(self, goat, reps, slow_reps, scratch):
        self.goat = goat
        self.reps = reps
        self.slow_reps = slow_reps
        self.scratch = scratch
        self.interpreter_ok = None

    def interpreter_supported(self):
        if self.interpreter_ok is None:
            probe = os.path.join(self.scratch, "probe.goat")
            with open(probe, "w") as f:
                f.write(INTERPRETER_PROBE)
            done, _ = Invocation(
                [self.goat, "run", probe, "--interpret"], environment("interpreter", None)
            ).run()
            self.interpreter_ok = done.returncode != 0
        return self.interpreter_ok

    def invocation(self, engine, workload, threads):
        """The invocation for a cell, or (None, why the engine cannot run it)."""
        source = os.path.join(WORKLOADS, workload + ".goat")
        env = environment(engine, threads)
        if engine == "interpreter":
            if not self.interpreter_supported():
                return None, "this goat has no `run --interpret`"
            return Invocation([self.goat, "run", source, "--interpret"], env), None
        if engine in ("wasmtime", "pulley"):
            return Invocation([self.goat, "run", source], env), None
        exe = os.path.join(self.scratch, workload)
        if not os.path.exists(exe):
            built = subprocess.run(
                [self.goat, "build", source, "-o", exe], capture_output=True, text=True
            )
            if built.returncode != 0:
                return None, "goat build failed: " + (built.stderr.strip().splitlines() or ["?"])[-1]
        return Invocation([exe], env), None

    def cell(self, engine, workload, threads):
        result = {"workload": workload, "engine": engine, "threads": threads}
        invocation, why = self.invocation(engine, workload, threads)
        if invocation is None:
            return {**result, "status": "n/a", "reason": why}
        reps = self.slow_reps if engine in SERIAL_ENGINES else self.reps
        samples, output = [], None
        try:
            if engine not in SERIAL_ENGINES:
                invocation.run()  # warm the file cache and the CPU's clocks
            for _ in range(reps):
                done, ms = invocation.run()
                if done.returncode != 0:
                    last = (done.stderr.strip().splitlines() or [f"exit {done.returncode}"])[-1]
                    return {**result, "status": "n/a", "reason": last}
                output = done.stdout.strip()
                samples.append(ms)
        except subprocess.TimeoutExpired:
            return {**result, "status": "n/a", "reason": f"over {RUN_TIMEOUT_S} s"}
        instructions, why = perf_instructions(invocation)
        return {
            **result,
            "status": "ok",
            "min_ms": round(min(samples), 3),
            "median_ms": round(statistics.median(samples), 3),
            "samples_ms": [round(s, 3) for s in samples],
            "instructions": instructions,
            "instructions_note": why,
            "output": output,
            "load_1m": round(os.getloadavg()[0], 2),
        }

    def cells(self, engines, workloads):
        for workload in workloads:
            for engine in engines:
                if workload in THREADED and engine not in SERIAL_ENGINES:
                    counts = THREAD_COUNTS
                else:
                    counts = (None,)
                for threads in counts:
                    yield engine, workload, threads


def mismatches(results):
    """Workloads whose engines printed different results."""
    seen = {}
    for r in results:
        if r["status"] == "ok":
            seen.setdefault(r["workload"], set()).add(r["output"])
    return sorted(w for w, outputs in seen.items() if len(outputs) > 1)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--goat", default="target/release/goat", help="the goat binary to measure")
    parser.add_argument("--out", help="write the JSON here (default: stdout)")
    parser.add_argument("--reps", type=int, default=7, help="timed runs of a fast engine")
    parser.add_argument("--slow-reps", type=int, default=3, help="timed runs of the interpreter and Pulley")
    parser.add_argument("--engines", default=",".join(ENGINES))
    parser.add_argument("--workloads", help="comma-separated names; default every file in bench/workloads")
    parser.add_argument("--commit", help="the commit the goat binary was built from; a binary cannot say")
    parser.add_argument("--label", default="", help="free text stored in the file, such as the commit's subject")
    args = parser.parse_args(argv)

    goat = os.path.abspath(args.goat)
    if not os.access(goat, os.X_OK):
        parser.error(f"{goat} is not an executable")
    engines = args.engines.split(",")
    unknown = sorted(set(engines) - set(ENGINES))
    if unknown:
        parser.error(f"unknown engine(s): {', '.join(unknown)}")
    available = sorted(f[: -len(".goat")] for f in os.listdir(WORKLOADS) if f.endswith(".goat"))
    workloads = args.workloads.split(",") if args.workloads else available

    load_before = os.getloadavg()
    results = []
    with tempfile.TemporaryDirectory() as scratch:
        harness = Harness(goat, args.reps, args.slow_reps, scratch)
        for engine, workload, threads in harness.cells(engines, workloads):
            cell = harness.cell(engine, workload, threads)
            results.append(cell)
            shown = cell.get("min_ms", cell.get("reason"))
            print(f"{workload:11} {engine:11} threads={threads}: {shown}", file=sys.stderr)
    load_after = os.getloadavg()

    document = {
        "schema": SCHEMA,
        "platform": platform_name(),
        "cpu": cpu_model(),
        "cpus": os.cpu_count(),
        "commit": args.commit,
        "label": args.label,
        "load_avg_before": [round(x, 2) for x in load_before],
        "load_avg_after": [round(x, 2) for x in load_after],
        "reps": {"fast": args.reps, "slow": args.slow_reps},
        "results": results,
    }
    wrong = mismatches(results)
    if wrong:
        document["output_mismatch"] = wrong
    text = json.dumps(document, indent=2) + "\n"
    if args.out:
        with open(args.out, "w") as f:
            f.write(text)
    else:
        sys.stdout.write(text)
    if wrong:
        print(f"engines disagree on: {', '.join(wrong)}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
