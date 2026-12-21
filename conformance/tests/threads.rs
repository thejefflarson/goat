//! Kahn-shaped programs (a fixed set of channels, each with one sender, tasks that block only
//! on `receive`) print the same lines and make the same host calls however their threads
//! interleave (ADR 0048). Each program runs on the interpreter, which runs every task to the end
//! at `spawn`, and on the native backend with its tasks on threads: under a budget of 1, 2 and
//! 8 computing threads, free-running over many runs, and under the deterministic scheduler. All
//! of them must match the interpreter and leave nothing allocated.
//!
//! The hang guard at the bottom is a program whose tasks wait on each other in a way stuck
//! detection cannot see. The normal suite skips it; `.github/scripts/hang-guard-test.sh` runs it
//! and checks that nextest kills it.

use conformance::{Runtime, TestHost, interpret_hosted, run_foreign};
use goat::{HostInterface, HostKind, Profile};
use goat_native_driver::{Library, Run};
use std::fs;

/// A goat program to run everywhere.
struct Program {
    name: &'static str,
    source: String,
}

/// How the native runtime schedules a program's threads.
#[derive(Clone, Copy, Debug)]
enum Setting {
    /// At most this many threads compute at once.
    Threads(usize),
    Deterministic,
}

/// Every setting a program runs under on the native backend.
const SETTINGS: [Setting; 4] = [
    Setting::Threads(1),
    Setting::Threads(2),
    Setting::Threads(8),
    Setting::Deterministic,
];

impl Setting {
    /// How many times to run: a free-running setting may interleave differently each time.
    fn runs(self) -> usize {
        match self {
            Setting::Threads(_) => 20,
            Setting::Deterministic => 3,
        }
    }

    fn apply(self, library: Library) -> Library {
        match self {
            Setting::Threads(limit) => library.threads(limit),
            Setting::Deterministic => library.deterministic(),
        }
    }
}

/// What a run printed, the host calls it made, and what it left allocated.
#[derive(Debug, PartialEq)]
struct Observed {
    printed: Vec<String>,
    log: Vec<String>,
    live: u32,
}

const NOTE: &str = "note = foreign \"test\" \"note\" (Number) -> Unit\n";

fn example(name: &str) -> String {
    fs::read_to_string(format!("{}/../examples/{name}", env!("CARGO_MANIFEST_DIR"))).unwrap()
}

/// `source` up to the line that starts with `marker`.
fn before(source: &str, marker: &str) -> String {
    let end = source.find(marker).expect("the marker is in the example");
    source[..end].to_string()
}

/// The Mandelbrot example run once: its rows go to tasks through `change_together`, and the root
/// reports every cell to the host. The example's `Box` shape is a canvas one, so it becomes a
/// record here.
fn mandelbrot() -> Program {
    let drawing = before(&example("canvas/mandelbrot.goat"), "init = ").replace("Box({", "pixel({");
    let source = format!(
        "{NOTE}pixel = program(cell) do cell done
{drawing}
report = program(cells, count) do
  match cells do
    [cell, ...later] then note(cell.x + cell.y * 1000); report(later, count + 1)
    [] then count
  done
done
cells = join_rows(change_together(upto(rows, []), row_shapes), []);
print(cells);
print(report(cells, 0))"
    );
    Program {
        name: "mandelbrot",
        source,
    }
}

/// The creatures example, which already is a run-once program, with a host call after it.
fn creatures() -> Program {
    Program {
        name: "creatures",
        source: format!(
            "{};\nnote(11)",
            example("creatures.goat")
                .trim_end()
                .replace("listen = ", &format!("{NOTE}listen = "))
        ),
    }
}

/// The background job: the example's prime counter, spawned, and the root polling it with
/// `try_receive` the way `update` does on every frame.
fn background() -> Program {
    let counting = before(&example("canvas/background.goat"), "init = ");
    let source = format!(
        "{NOTE}{counting}
job = spawn(program() do primes_to(3000, 2, 0) done)
wait = program(job, polls) do
  match job.try_receive() do
    Found(count) then count
    Missing then wait(job, polls + 1)
  done
done
answer = wait(job, 0);
note(answer);
print(answer)"
    );
    Program {
        name: "background",
        source,
    }
}

/// The no-op `note` each Kahn program in native/tsan/kahn defines, which ThreadSanitizer's job
/// runs as a standalone binary with no test host.
const NOTE_STUB: &str = "note = program(n) do done\n";

/// A program shared with the ThreadSanitizer job, its `note` made a host call.
fn kahn(name: &'static str, shared: &str) -> Program {
    assert!(shared.contains(NOTE_STUB), "{name} defines the no-op note");
    Program {
        name,
        source: shared.replacen(NOTE_STUB, NOTE, 1),
    }
}

/// A chain of stages that each add one, fed 1 to 40 before any stage starts.
fn increment_pipeline() -> Program {
    kahn(
        "increment pipeline",
        include_str!("../../native/tsan/kahn/increment.goat"),
    )
}

/// A sieve: one stage per prime drops the multiples of its prime from what flows through.
fn filter_pipeline() -> Program {
    kahn(
        "filter pipeline",
        include_str!("../../native/tsan/kahn/sieve.goat"),
    )
}

/// Six workers with an inbox and an outbox each, dealt numbers by the root and read in lane
/// order. A worker counts the primes up to fifty times its number.
fn worker_pipeline() -> Program {
    kahn(
        "worker pipeline",
        include_str!("../../native/tsan/kahn/workers.goat"),
    )
}

/// What the interpreter, which runs each task to the end at `spawn`, says `program` does.
fn expected(program: &Program) -> Observed {
    let mut host = TestHost::default();
    let (printed, live) =
        interpret_hosted(goat::hosts::turtle::PRELUDE, &program.source, &mut host);
    Observed {
        printed,
        log: host.log,
        live: live as u32,
    }
}

fn observe(run: Run<TestHost>) -> Observed {
    if let Err(stopped) = &run.result {
        panic!("the program stopped: {}", stopped.message);
    }
    Observed {
        printed: run.printed,
        log: run.host.log,
        live: run.live_allocs,
    }
}

/// One run of `library` on a thread with room for the program's recursion.
fn run_once(library: &Library) -> Observed {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(scope, || {
                observe(library.run(TestHost::default()).expect("the program runs"))
            })
            .expect("a run thread")
            .join()
            .expect("the run does not panic")
    })
}

fn build(program: &Program) -> Library {
    let host = HostInterface::of(HostKind::Turtle);
    goat_native_driver::build(Profile::Desktop, &program.source, &host)
        .unwrap_or_else(|e| panic!("{} builds natively: {e}", program.name))
}

/// Checks `program` on `runtime` against the interpreter. The native backend runs it under every
/// setting; the other runtimes run each task at `spawn`, which `run_foreign` compares for output,
/// host calls and leaks.
fn agrees_with_the_interpreter(runtime: Runtime, program: &Program) {
    let oracle = expected(program);
    assert_eq!(oracle.live, 0, "{}: the interpreter leaked", program.name);
    assert!(!oracle.log.is_empty(), "{}: no host calls", program.name);
    if runtime != Runtime::Native {
        let (printed, log) = run_foreign(runtime, &program.source);
        assert_eq!(printed, oracle.printed.join("\n"), "{}", program.name);
        assert_eq!(log, oracle.log, "{}", program.name);
        return;
    }
    let mut library = build(program);
    for setting in SETTINGS {
        library = setting.apply(library);
        for run in 1..=setting.runs() {
            assert_eq!(
                run_once(&library),
                oracle,
                "{}: {setting:?}, run {run}",
                program.name
            );
        }
    }
}

fn mandelbrot_agrees_everywhere(runtime: Runtime) {
    agrees_with_the_interpreter(runtime, &mandelbrot());
}

fn creatures_agree_everywhere(runtime: Runtime) {
    agrees_with_the_interpreter(runtime, &creatures());
}

fn the_background_job_agrees_everywhere(runtime: Runtime) {
    agrees_with_the_interpreter(runtime, &background());
}

fn the_increment_pipeline_agrees_everywhere(runtime: Runtime) {
    agrees_with_the_interpreter(runtime, &increment_pipeline());
}

fn the_filter_pipeline_agrees_everywhere(runtime: Runtime) {
    agrees_with_the_interpreter(runtime, &filter_pipeline());
}

fn the_worker_pipeline_agrees_everywhere(runtime: Runtime) {
    agrees_with_the_interpreter(runtime, &worker_pipeline());
}

conformance::suite!(Wasmtime Wamr Native; mandelbrot_agrees_everywhere creatures_agree_everywhere the_background_job_agrees_everywhere the_increment_pipeline_agrees_everywhere the_filter_pipeline_agrees_everywhere the_worker_pipeline_agrees_everywhere);

/// Two tasks that each poll for a message only the other sends, while the root waits on the
/// first. Stuck detection counts a thread as blocked only inside `receive` or a task's `receive`,
/// and a poller never is, so it never sees every thread blocked: the program spins for good.
const DEADLOCK: &str = "relay = program(inbox, outbox) do
  match inbox.try_receive() do
    Found(n) then outbox.send(n + 1)
    Missing then relay(inbox, outbox)
  done
done
a = channel();
b = channel();
spawn(program() do relay(a, b) done);
spawn(program() do relay(b, a) done);
print(a.receive())";

/// Never returns, by design. Skipped in the normal suite; the hang-guard script runs it
/// (`--run-ignored only`, native) and checks that nextest's timeout for `deadlock_fixture` ends it.
#[test]
#[ignore = "hangs on purpose; .github/scripts/hang-guard-test.sh checks that nextest kills it"]
fn deadlock_fixture_hangs() {
    if !conformance::enabled(Runtime::Native) {
        return;
    }
    let library = build(&Program {
        name: "deadlock",
        source: DEADLOCK.to_string(),
    });
    run_once(&library);
    unreachable!("the deadlock fixture ended: stuck detection now covers it, so pick another");
}
