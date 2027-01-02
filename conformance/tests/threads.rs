//! Kahn-shaped programs (a fixed set of channels, each with one sender, tasks that block only
//! on `receive`) print the same lines and make the same host calls however their threads
//! interleave (ADR 0048). Each program runs on the interpreter, which runs every task to the end
//! at `spawn`, and with its tasks on threads, on the native backend and as a threaded module under
//! wasmtime: under a budget of 1, 2 and 8 computing threads, free-running over many runs, and
//! under the deterministic scheduler. All of them must match the interpreter and leave nothing
//! allocated.
//!
//! The hang guard at the bottom is a program whose tasks wait on each other in a way stuck
//! detection cannot see. The normal suite skips it; `.github/scripts/hang-guard-test.sh` runs it
//! and checks that nextest kills it.

use conformance::{
    OnFailure, Runtime, TestHost, compiled, failures, interpret_hosted, on_failure, run_foreign,
    task_host, trap_text,
};
use goat::{HostInterface, HostKind, NoHost, Profile, Target};
use goat_native_driver::{Library, Run};
use goat_wasmtime::Schedule;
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

    fn schedule(self) -> Schedule {
        match self {
            Setting::Threads(limit) => Schedule::Threads(limit),
            Setting::Deterministic => Schedule::Deterministic,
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
    Some(count) then unwrap(count)
    None then wait(job, polls + 1)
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

/// A chain of stages that each add one, fed 1 to 40 before any stage starts.
fn increment_pipeline() -> Program {
    let source = format!(
        "{NOTE}stage = program(inbox, outbox) do
  n = inbox.receive();
  if n == 0 then outbox.send(0) else
    outbox.send(n + 1);
    stage(inbox, outbox)
  done
done
feed = program(outbox, n) do
  if n > 40 then outbox.send(0) else
    outbox.send(n);
    feed(outbox, n + 1)
  done
done
drain = program(inbox, total) do
  n = inbox.receive();
  if n == 0 then total else
    note(n);
    drain(inbox, total + n)
  done
done
a = channel();
b = channel();
c = channel();
d = channel();
e = channel();
feed(a, 1);
spawn(program() do stage(a, b) done);
spawn(program() do stage(b, c) done);
spawn(program() do stage(c, d) done);
spawn(program() do stage(d, e) done);
print(drain(e, 0))"
    );
    Program {
        name: "increment pipeline",
        source,
    }
}

/// A sieve: one stage per prime drops the multiples of its prime from what flows through.
fn filter_pipeline() -> Program {
    let source = format!(
        "{NOTE}filter = program(prime, inbox, outbox) do
  n = inbox.receive();
  if n == 0 then outbox.send(0) else
    if n % prime == 0 and n != prime then filter(prime, inbox, outbox) else
      outbox.send(n);
      filter(prime, inbox, outbox)
    done
  done
done
feed = program(outbox, n) do
  if n > 150 then outbox.send(0) else
    outbox.send(n);
    feed(outbox, n + 1)
  done
done
drain = program(inbox, kept) do
  n = inbox.receive();
  if n == 0 then kept else
    note(n);
    drain(inbox, kept + 1)
  done
done
c0 = channel();
c1 = channel();
c2 = channel();
c3 = channel();
c4 = channel();
c5 = channel();
c6 = channel();
feed(c0, 2);
spawn(program() do filter(2, c0, c1) done);
spawn(program() do filter(3, c1, c2) done);
spawn(program() do filter(5, c2, c3) done);
spawn(program() do filter(7, c3, c4) done);
spawn(program() do filter(11, c4, c5) done);
spawn(program() do filter(13, c5, c6) done);
print(drain(c6, 0))"
    );
    Program {
        name: "filter pipeline",
        source,
    }
}

/// Six workers with an inbox and an outbox each, dealt numbers by the root and read in lane
/// order. A worker counts the primes up to fifty times its number.
fn worker_pipeline() -> Program {
    let counting = before(&example("canvas/background.goat"), "init = ");
    let source = format!(
        "{NOTE}{counting}
worker = program(inbox, outbox) do
  n = inbox.receive();
  if n == 0 then outbox.send(0) else
    outbox.send(primes_to(n * 50, 2, 0));
    worker(inbox, outbox)
  done
done
lane = program() do {{inbox: channel(), outbox: channel()}} done
deal = program(inbox, n) do
  if n > 60 then inbox.send(0) else
    inbox.send(n);
    deal(inbox, n + 6)
  done
done
feed = program(lanes, first) do
  match lanes do
    [one, ...rest] then deal(one.inbox, first); feed(rest, first + 1)
    [] then 0
  done
done
start = program(lanes) do
  match lanes do
    [one, ...rest] then spawn(program() do worker(one.inbox, one.outbox) done); start(rest)
    [] then 0
  done
done
collect = program(outbox, total) do
  n = outbox.receive();
  if n == 0 then total else
    note(n);
    collect(outbox, total + n)
  done
done
collect_all = program(lanes, total) do
  match lanes do
    [one, ...rest] then collect_all(rest, collect(one.outbox, total))
    [] then total
  done
done
lanes = [lane(), lane(), lane(), lane(), lane(), lane()];
feed(lanes, 1);
start(lanes);
print(collect_all(lanes, 0))"
    );
    Program {
        name: "worker pipeline",
        source,
    }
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
fn run_library<H: goat::Host + Send + 'static>(library: &Library, host: H) -> Run<H> {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(scope, || library.run(host).expect("the program runs"))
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

/// One run of `module`, a threaded module, under wasmtime on a thread with room for the program's
/// recursion.
fn run_threaded_once(module: &[u8], setting: Setting) -> Observed {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(scope, || {
                let finished = goat_wasmtime::run_to_end_scheduled(
                    module,
                    TestHost::default(),
                    setting.schedule(),
                )
                .expect("the module runs");
                let live = finished
                    .result
                    .unwrap_or_else(|stopped| panic!("the program stopped: {}", stopped.message));
                Observed {
                    printed: finished.printed,
                    log: finished.host.log,
                    live,
                }
            })
            .expect("a run thread")
            .join()
            .expect("the run does not panic")
    })
}

/// `program` as a threaded module under wasmtime agrees with `oracle` under every setting.
fn threaded_wasm_agrees(program: &Program, oracle: &Observed) {
    let host = HostInterface::of(HostKind::Turtle);
    let module = goat::compile(&program.source, Target::WasmThreads, &host)
        .unwrap_or_else(|e| panic!("{} compiles for wasm threads: {e:?}", program.name))
        .code;
    for setting in SETTINGS {
        for run in 1..=setting.runs() {
            assert_eq!(
                &run_threaded_once(&module, setting),
                oracle,
                "{}: wasm threads, {setting:?}, run {run}",
                program.name
            );
        }
    }
}

/// `program` with locked counts on the Pulley interpreter, whatever `GOAT_RUNTIME` says, runs each
/// task at `spawn` and agrees with `oracle`.
fn pulley_agrees(program: &Program, oracle: &Observed) {
    let host = HostInterface::of(HostKind::Turtle);
    let module = goat::compile(&program.source, Target::Pulley, &host)
        .unwrap_or_else(|e| panic!("{} compiles for pulley: {e:?}", program.name))
        .code;
    let mut config = goat_wasmtime::engine_config();
    goat_wasmtime::pulley(&mut config).expect("pulley config");
    let engine = goat_wasmtime::build_engine(&config).expect("pulley engine");
    assert!(engine.is_pulley());
    let finished = goat_wasmtime::run_to_end_in(&engine, &module, TestHost::default(), None, None)
        .expect("the module runs");
    let live = finished
        .result
        .unwrap_or_else(|stopped| panic!("{}: stopped: {}", program.name, stopped.message));
    let observed = Observed {
        printed: finished.printed,
        log: finished.host.log,
        live,
    };
    assert_eq!(&observed, oracle, "{}: pulley, locked counts", program.name);
}

/// Checks `program` on `runtime` against the interpreter. The native backend runs it under every
/// setting, and so does wasmtime with a threaded module, after the plain one; the other runtimes
/// run each task at `spawn`, which `run_foreign` compares for output, host calls and leaks.
fn agrees_with_the_interpreter(runtime: Runtime, program: &Program) {
    let oracle = expected(program);
    assert_eq!(oracle.live, 0, "{}: the interpreter leaked", program.name);
    assert!(!oracle.log.is_empty(), "{}: no host calls", program.name);
    if runtime != Runtime::Native {
        let (printed, log) = run_foreign(runtime, &program.source);
        assert_eq!(printed, oracle.printed.join("\n"), "{}", program.name);
        assert_eq!(log, oracle.log, "{}", program.name);
        if runtime == Runtime::Wasmtime {
            threaded_wasm_agrees(program, &oracle);
            pulley_agrees(program, &oracle);
        }
        return;
    }
    native_agrees(program, &oracle);
}

/// `program` built natively agrees with `oracle` under every setting.
fn native_agrees(program: &Program, oracle: &Observed) {
    let mut library = build(program);
    for setting in SETTINGS {
        library = setting.apply(library);
        for run in 1..=setting.runs() {
            assert_eq!(
                &observe(run_library(&library, TestHost::default())),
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

/// Tasks walk the same list at once, so each cell is unpacked while others hold it.
fn shared_walk() -> Program {
    Program {
        name: "shared walk",
        source: format!(
            "{NOTE}build = program(i, acc) do
  if i == 0 then acc else build(i - 1, link({{v: i}}, acc)) done
done
walk = program(xs, sum) do
  match xs do
    [q, ...later] then walk(later, sum + q.v)
    [] then sum
  done
done
xs = build(500, [])
walker = program() do walk(xs, 0) done
one = spawn(walker)
two = spawn(walker)
three = spawn(walker)
note(walk(xs, 0) + unwrap(one.receive()) + unwrap(two.receive()) + unwrap(three.receive()))"
        ),
    }
}

fn a_list_walked_by_several_tasks_agrees_everywhere(runtime: Runtime) {
    agrees_with_the_interpreter(runtime, &shared_walk());
}

/// Tasks take apart the same records at once, so their fields are read while others hold them.
fn shared_records() -> Program {
    Program {
        name: "shared records",
        source: format!(
            "{NOTE}build = program(i, acc) do
  if i == 0 then acc else
    build(i - 1, link({{a: link(i, []), b: link(i, []), c: link(i, [])}}, acc))
  done
done
head = program(xs) do
  match xs do
    [x, ...later] then x
    [] then 0
  done
done
step = program(r) do {{a: r.b, b: r.a, c: r.c}} done
walk = program(xs, sum) do
  match xs do
    [r, ...later] then
      s = step(r)
      walk(later, sum + head(s.a) + head(s.c))
    [] then sum
  done
done
xs = build(500, [])
walker = program() do walk(xs, 0) done
one = spawn(walker)
two = spawn(walker)
three = spawn(walker)
note(walk(xs, 0) + unwrap(one.receive()) + unwrap(two.receive()) + unwrap(three.receive()))"
        ),
    }
}

fn records_read_by_several_tasks_agree_everywhere(runtime: Runtime) {
    agrees_with_the_interpreter(runtime, &shared_records());
}

/// Tasks lend the same records to a leaf function at once, so none of them counts what it reads.
fn shared_lenders() -> Program {
    Program {
        name: "shared lenders",
        source: format!(
            "{NOTE}norm = program(r) do r.v.x + r.w.x done
walk = program(n, sum, r) do
  if n == 0 then sum else walk(n - 1, sum + norm(r), r) done
done
r = {{v: {{x: 1}}, w: {{x: 2}}}}
walker = program() do walk(20000, 0, r) done
one = spawn(walker)
two = spawn(walker)
three = spawn(walker)
note(walk(20000, 0, r) + unwrap(one.receive()) + unwrap(two.receive()) + unwrap(three.receive()))"
        ),
    }
}

fn records_lent_by_several_tasks_agree_everywhere(runtime: Runtime) {
    agrees_with_the_interpreter(runtime, &shared_lenders());
}

/// `n` rounds of tasks that fail holding nothing of their own: one whose closure captures
/// nothing, one that captures, and one that traps, each heard twice.
fn failed_tasks(n: usize) -> Program {
    Program {
        name: "failed tasks that hold nothing",
        source: format!(
            "always = program() do true done
hear = program(job) do
  ignored = job.receive();
  ignored_again = job.try_receive();
  0
done
go = program(i, n) do
  if i < n then
    hear(spawn(program() do 1 // 0 done));
    hear(spawn(program() do i // 0 done));
    hear(spawn(program() do if always() then trap(\"no\") else 1 done done));
    go(i + 1, n)
  else n done
done
print(go(0, {n}))"
        ),
    }
}

fn a_failed_task_leaves_nothing_of_its_own_allocated(runtime: Runtime) {
    if on_failure(task_host(runtime)) == OnFailure::Stops {
        return;
    }
    for n in [1, 200] {
        let program = failed_tasks(n);
        let oracle = Observed {
            printed: vec![n.to_string()],
            log: Vec::new(),
            live: 0,
        };
        assert_eq!(expected(&program), oracle, "{n} rounds, the interpreter");
        let (printed, live) = compiled(runtime, &program.source);
        assert_eq!((printed, live), (oracle.printed.clone(), 0), "{n} rounds");
        if runtime == Runtime::Wasmtime {
            threaded_wasm_agrees(&program, &oracle);
            pulley_agrees(&program, &oracle);
        }
        if runtime == Runtime::Native {
            native_agrees(&program, &oracle);
        }
    }
}

fn a_failed_task_does_what_its_host_says(runtime: Runtime) {
    let (source, printed, first) = failures::contained();
    match on_failure(task_host(runtime)) {
        OnFailure::Contains => assert_eq!(compiled(runtime, &source).0, printed),
        OnFailure::Stops => assert_eq!(trap_text(runtime, &source), format!("trap: {first}")),
    }
    if runtime != Runtime::Native {
        return;
    }
    let mut library = build(&Program {
        name: "failed tasks",
        source,
    });
    for setting in SETTINGS {
        library = setting.apply(library);
        for run in 1..=setting.runs() {
            let printed_now = run_library(&library, NoHost).printed;
            assert_eq!(printed_now, printed, "{setting:?}, run {run}");
        }
    }
}

fn a_failed_task_that_must_stop_the_program_does(runtime: Runtime) {
    for (source, message) in failures::stopping() {
        assert_eq!(
            trap_text(runtime, &source),
            format!("trap: {message}"),
            "{source}"
        );
    }
}

conformance::suite!(Wasmtime Wamr Native; a_failed_task_does_what_its_host_says a_failed_task_leaves_nothing_of_its_own_allocated a_failed_task_that_must_stop_the_program_does mandelbrot_agrees_everywhere creatures_agree_everywhere the_background_job_agrees_everywhere the_increment_pipeline_agrees_everywhere the_filter_pipeline_agrees_everywhere the_worker_pipeline_agrees_everywhere a_list_walked_by_several_tasks_agrees_everywhere records_read_by_several_tasks_agree_everywhere records_lent_by_several_tasks_agree_everywhere);

/// Two tasks that each poll for a message only the other sends, while the root waits on the
/// first. Stuck detection counts a thread as blocked only inside `receive` or a task's `receive`,
/// and a poller never is, so it never sees every thread blocked: the program spins for good.
const DEADLOCK: &str = "relay = program(inbox, outbox) do
  match inbox.try_receive() do
    Some(n) then outbox.send(n + 1)
    None then relay(inbox, outbox)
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
    observe(run_library(&library, TestHost::default()));
    unreachable!("the deadlock fixture ended: stuck detection now covers it, so pick another");
}
