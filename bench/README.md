# Benchmarks

A harness that times three workloads on four engines through the `goat` command line, a stored baseline per platform, and a nightly job that compares a fresh run with it. It drives only `goat run`, `goat run FILE --interpret` and `goat build`, so it can measure any commit's binary, including one from before an engine or flag existed: a cell the binary cannot run is recorded as `"n/a"` with the reason, never as a failure.

| File | What it is |
|---|---|
| `run.py` | Runs every workload on every engine and writes one JSON file. |
| `compare.py` | Compares two result files: a table of change per cell, and the geometric mean per engine. |
| `board.py` | Turns a board's serial output into one JSON line. |
| `workloads/` | The programs. Each prints one checksum, and `run.py` fails if the engines disagree on it. |
| `baseline/{x86_64-linux,aarch64-darwin}.json` | The stored results. Changed only by a deliberate PR. |
| `test_bench.py` | Unit tests of the three scripts, run in CI's `check` job with `python3 -m unittest discover bench`. |

## Workloads

- `particles`: 1,000 particles stepped 1,500 frames with the record arithmetic of `examples/bench/particles.goat`. The original is a window program, which a native executable cannot run unattended, so this copy prints a checksum instead of drawing.
- `rc_list`: lists of 2,000 numbers built, mapped, joined and walked, 300 times. Nearly every operation is a reference count going up or down.
- `mandelbrot`: 360 by 270 points, a row to a task through `change_together`. The only workload with tasks, so the only one that varies with `GOAT_THREADS` (1, 2, 4 and 8) and only on the engines that give a task a thread: wasmtime and native. The interpreter and Pulley run a task to the end at `spawn`, so they run it once.

## Engines

| Engine | Command | Counts |
|---|---|---|
| interpreter | `goat run FILE --interpret` | the MIR reference interpreter: plain counts |
| wasmtime | `goat run FILE` | Cranelift, wasm threads, atomic counts |
| Pulley | `GOAT_RUNTIME=pulley goat run FILE` | Pulley bytecode, counts through a mutex-taking host call |
| native | `goat build FILE -o EXE`, then `GOAT_THREADS=n EXE` | LLVM machine code, atomic counts |

The time is the wall time of the whole command, the minimum of 15 timed runs (5 for the interpreter and Pulley, which take seconds), after one warm-up run. For `goat run` it includes starting `goat` and compiling the program (a one-line program takes under 10 ms; the workloads' own compile time is not separated out); for native only the executable's run, since the build is separate. Linux also records instructions retired in user mode with `perf stat`; where `perf` is missing or its counters are blocked (a container, a VM) the field is `null` with the reason beside it, and macOS records none. Every result carries the machine's load average when it finished, because a number without it cannot be judged.

```
cargo build --release -p goat_cli
python3 bench/run.py --goat target/release/goat --out result.json
python3 bench/compare.py bench/baseline/aarch64-darwin.json result.json
```

## What gates and what reports

Nothing here runs on a pull request, and nothing here gates one: a wall-clock number on a shared runner says little about a change. `.github/workflows/bench.yml` runs nightly and on `workflow_dispatch`, uploads the result as an artifact, and writes the comparison to the job summary.

- **Linux** runs on the shared `goat-runners` and fails on instructions retired growing more than 3% over the baseline, which are close to deterministic; wall time only reports. Gating wall time needs a dedicated amd64 runner set, and selecting it needs the fork-gate lint (`.github/scripts/fork-gate-test.sh`) to allow a variable runner in a workflow no pull request can trigger. That is an owner decision.
- **macOS** runs only when the repository variable `BENCH_MACOS_RUNNER` names an Apple silicon runner's label, and otherwise the job is skipped. It fails on wall time more than 50% over the baseline.

Owner-gated infrastructure this needs: a dedicated amd64 runner set and an Apple silicon runner, each with `python3`, clang and (Linux) `perf` with counters enabled, then those two repository variables. Neither exists today.

## Updating a baseline

Download `bench-result.json` from a nightly run on the target machine (or run the harness there), copy it to `bench/baseline/<platform>.json`, and open a PR that says why the numbers moved.

`x86_64-linux.json` is the nightly run of 2026-12-24 on the shared runner (AMD Ryzen 5 7640HS, 12 threads), at a load average of 3.8, 8.7 and 14.9 when it started. The night before, on the same kind of machine, `rc_list` took up to 29% less time on wasmtime and 25% less on Pulley, so a difference of that size between two nights says nothing by itself. It has no instruction counts, because `perf` is not installed on the runner, so the Linux job only reports for now.

`aarch64-darwin.json` was produced on an Apple M1 Pro (10 cores) at a load average of 2.9, 8.6 and 13.0 (1, 5 and 15 minutes) when it started, 2.7 at the 1-minute mark when it ended, on a laptop other agents were also building on. Treat its wall times as indicative, and replace it with a run from a quiet runner when one exists.

## Board script

`board.py` reads a board's serial output, from stdin or `--port`, drops firmware chatter (`goat: ...` lines, ESP boot logs and ANSI colors), and prints one JSON line:

```
$ firmware/esp32/qemu.sh ... | python3 bench/board.py --board c3 --program tasks_stress --expect-lines 1
{"board": "c3", "chatter_lines": 2, "elapsed_ms": 0.006, "elapsed_source": "host clock, first byte to last line", "lines": 1, "output": "900", "program": "tasks_stress", "status": "ok"}
```

A board's host-side clock mostly measures the serial link, so when the caller timed the run (or the program printed a timestamp) it passes `--elapsed-ms`. No board job runs it yet: there is no board runner.

## First report: what atomic reference counts cost

Atomic counts landed in M1 (`Concurrency M1: atomic reference counts`, commit `41a85970`). The baseline for this report is its parent, `9b5e377b`, built with the same toolchain and run by the same harness on the same machine, alternating old and new binaries, three rounds. The numbers below are round 3, the quietest. Across the three rounds the changes ranged over: wasmtime `particles` +36% to +48% and `rc_list` +3% to +4%; Pulley `particles` +294% to +313% and `rc_list` +217% to +218%; native `particles` +135% to +152% and `rc_list` +112% to +119%. Machine: Apple M1 Pro, 10 cores, load average 2.6, 8.9 and 13.1 at the start of the old binary's run and 2.9, 8.6 and 13.0 at the start of the new binary's, with per-cell load of 2.5 to 3.3 (the load average is a 1-minute figure: per-cell values are in the JSON).

Minimum wall time in milliseconds, `pre-M1 -> now`, and the change:

| Workload | wasmtime | Pulley | native |
|---|---|---|---|
| particles | 50.7 -> 75.1, +48% | 1152 -> 4759, +313% | 16.3 -> 38.5, +136% |
| rc_list | 51.4 -> 53.2, +4% | 942 -> 2995, +218% | 13.5 -> 29.4, +118% |
| geometric mean | **+24%** | **+262%** | **+127%** |

The interpreter keeps plain counts, so atomicity costs it nothing; it has no pre-M1 number because `--interpret` is new in this PR. `mandelbrot` has no pre-M1 number because tasks did not exist then. Instructions retired are not tracked on macOS.

Reading it:

- **Native** pays about 2.3 times the pre-M1 time on these two workloads. Each retain and release is an atomic read-modify-write instead of a load, add and store; on Apple silicon that is the cost, and these workloads do little else.
- **Pulley** pays about 3.6 times. Its counts are a host call that takes a mutex, which is far heavier than a hardware atomic (#1377 measured the lock against a first version at 18.0 against 29.9 ms on `tasks_stress`).
- **wasmtime** pays 24% on average but unevenly: `particles` +48%, `rc_list` +4%. The harness cannot separate compile time from run time through the CLI, so part of each wasmtime figure is fixed cost that dilutes the difference; the cause of the gap between the two workloads was not investigated.
- The v0.3.0 notes' "roughly 2x on one update-heavy benchmark, measured once" is consistent with native, and this table replaces it.

### Thread scaling (current build, `mandelbrot`, load 2.7 to 3.0)

| Threads | wasmtime ms | native ms |
|---|---|---|
| 1 | 86.0 | 34.4 |
| 2 | 57.5 | 19.9 |
| 4 | 44.5 | 12.3 |
| 8 | 42.6 | 11.6 |

The M1 Pro has 8 performance and 2 efficiency cores, which is why 4 to 8 threads buys little. The interpreter took 10,445 ms and Pulley 1,495 ms on the same program.

### Linux

The comparison above was not made on Linux, so what atomic counts cost there is not known. `baseline/x86_64-linux.json` holds the current build's times.
