//! `channel`, `bounded_channel` and `spawn` (ADR 0048) with each task on a thread of wasmtime's
//! Cranelift engine over a shared memory: the module `Target::WasmThreads` emits. Kahn-shaped
//! programs (each channel has one sender, tasks block only on `receive`, at most one task
//! prints) must print what the interpreter prints on every run, and leave nothing allocated.

use conformance::interpret_on;
use goat::{HostInterface, HostKind, NoHost, Profile, Target};
use goat_wasmtime::Schedule;
use std::fs;

/// Runs per program: enough for the scheduler to interleave differently.
const RUNS: usize = 20;

fn threaded(src: &str) -> goat_wasmtime::Finished<NoHost> {
    let host = HostInterface::of(HostKind::Turtle);
    let module = goat::compile(src, Target::WasmThreads, &host)
        .unwrap_or_else(|e| panic!("compiles {src:?}: {e:?}"))
        .code;
    goat_wasmtime::run_to_end_scheduled(&module, NoHost, Schedule::Free).expect("module runs")
}

/// What the program prints under the interpreter, which must also leave nothing allocated.
fn oracle(src: &str) -> Vec<String> {
    let (printed, live) = interpret_on(
        Profile::Desktop,
        goat::hosts::turtle::PRELUDE,
        src,
        &mut NoHost,
    );
    assert_eq!(live, 0, "the interpreter leaked: {src}");
    printed
}

/// Runs `src` `RUNS` times on threads; each must print what the interpreter prints and end with
/// no live allocation.
fn agrees(src: &str) {
    let expected = oracle(src);
    for run in 0..RUNS {
        let finished = threaded(src);
        let live = finished
            .result
            .unwrap_or_else(|stopped| panic!("run {run} stopped: {}: {src}", stopped.message));
        assert_eq!(finished.printed, expected, "run {run} differs: {src}");
        assert_eq!(live, 0, "run {run} leaked: {src}");
    }
}

/// The interpreter's output for a program that leaves a failed task's blocks behind.
fn oracle_leaking(src: &str) -> Vec<String> {
    interpret_on(
        Profile::Desktop,
        goat::hosts::turtle::PRELUDE,
        src,
        &mut NoHost,
    )
    .0
}

fn oracle_stop(src: &str) -> String {
    let stop = conformance::trap_text(conformance::Runtime::Interp, src);
    stop.strip_prefix("trap: ").unwrap_or(&stop).to_string()
}

/// How `src` stops: the message of the trap that ends it.
fn halts(src: &str) -> String {
    let finished = threaded(src);
    match finished.result {
        Ok(_) => panic!("the program should halt: {src}"),
        Err(stopped) => stopped.message,
    }
}

const STUCK: &str = "waiting for a message nobody can send";

fn example(name: &str) -> String {
    fs::read_to_string(format!("{}/../examples/{name}", env!("CARGO_MANIFEST_DIR"))).unwrap()
}

#[test]
fn messages_come_out_oldest_first() {
    agrees(
        "talk = channel();
talk.send(1);
talk.send(2);
talk.send(3);
print(talk.receive());
print(talk.receive());
print(talk.receive())",
    );
}

#[test]
fn try_receive_never_waits() {
    agrees(
        "talk = channel();
print(talk.try_receive());
talk.send(\"hi\");
print(talk.try_receive());
print(talk.try_receive())",
    );
}

#[test]
fn a_task_hands_back_its_result() {
    agrees(
        "job = spawn(program() do 6 * 7 done);\nprint(job.receive());\nprint(job.try_receive())",
    );
}

#[test]
fn tasks_that_update_one_record_at_once_leave_nothing_allocated() {
    agrees(
        "again = program(i, p, sum) do
  if i == 0 then sum
  else
    q = {...p, n: p.n + i};
    r = {n: p.n, xs: p.xs};
    again(i - 1, p, sum + q.n + r.n)
  done
done
step = program(p) do {...p, n: p.n + 1} done
rebuild = program(p) do {n: p.n + 1, xs: p.xs} done
p = {n: 1, xs: link(1, [])}
work = program() do again(100, p, 0) + step(p).n + rebuild(p).n done
one = spawn(work)
two = spawn(work)
print(work() + unwrap(one.receive()) + unwrap(two.receive()))",
    );
}

#[test]
fn a_task_sends_on_a_channel_it_is_handed() {
    agrees(
        "answer = program(outbox, n) do outbox.send(n * 2) done;
talk = channel();
spawn(program() do answer(talk, 21) done);
print(talk.receive())",
    );
}

#[test]
fn tasks_pass_messages_along_a_pipeline() {
    agrees(
        "stage = program(inbox, outbox) do outbox.send(inbox.receive() + 1) done;
a = channel();
b = channel();
c = channel();
a.send(1);
spawn(program() do stage(a, b) done);
spawn(program() do stage(b, c) done);
print(c.receive())",
    );
}

/// Tasks that start before anything is sent wait on threads; a host that runs each task to the
/// end at `spawn` cannot run this, so the answer is stated rather than taken from the interpreter.
#[test]
fn a_long_pipeline_of_tasks_waits_on_each_other() {
    let src = "stage = program(inbox, outbox) do outbox.send(inbox.receive() + 1) done;
build = program(inbox, n) do
  if n == 0 then inbox else
    outbox = channel();
    spawn(program() do stage(inbox, outbox) done);
    build(outbox, n - 1)
  done
done;
first = channel();
last = build(first, 40);
first.send(0);
print(last.receive())";
    for run in 0..RUNS {
        let finished = threaded(src);
        assert_eq!(finished.printed, ["40"], "run {run}");
        assert_eq!(finished.result.ok(), Some(0), "run {run}");
    }
}

#[test]
fn a_bounded_channel_takes_its_capacity_and_a_full_one_nobody_reads_is_stuck() {
    agrees(
        "small = bounded_channel(2);
small.send(1);
small.send(2);
print(small.receive());
small.send(3);
print(small.receive());
print(small.receive())",
    );
    assert_eq!(
        halts("full = bounded_channel(1);\nfull.send(1);\nfull.send(2)"),
        STUCK
    );
}

#[test]
fn a_sender_waits_for_room_on_a_bounded_channel() {
    let src = "small = bounded_channel(1);
spawn(program() do
  small.send(1);
  small.send(2);
  small.send(3)
done);
print(small.receive());
print(small.receive());
print(small.receive())";
    for run in 0..RUNS {
        let finished = threaded(src);
        assert_eq!(finished.printed, ["1", "2", "3"], "run {run}");
        assert_eq!(finished.result.ok(), Some(0), "run {run}");
    }
}

#[test]
fn channels_of_every_kind_of_message_leave_nothing_allocated() {
    agrees(
        "texts = channel();
records = channel();
lists = channel();
texts.send(\"one\");
records.send({x: 1, y: [2, 3]});
lists.send([\"a\", \"b\"]);
texts.send(\"two\");
print(texts.receive());
print(records.receive());
print(lists.receive())",
    );
}

#[test]
fn a_channel_may_carry_a_channel() {
    agrees(
        "requests = channel();
reply = channel();
requests.send(reply);
requests.receive().send(\"answered\");
print(reply.receive())",
    );
}

#[test]
fn the_built_ins_work_as_values() {
    agrees(
        "make = channel;
talk = make();
talk.send(5);
start = spawn;
job = start(program() do talk.receive() * 2 done);
print(unwrap(job.receive()))",
    );
}

#[test]
fn many_channels_and_tasks_are_freed() {
    agrees(
        "total = program(n, sum) do
  if n == 0 then sum else
    talk = channel();
    talk.send(n);
    job = spawn(program() do talk.receive() done);
    total(n - 1, sum + unwrap(job.receive()))
  done
done
print(total(200, 0))",
    );
}

#[test]
fn the_examples_print_what_they_say() {
    for name in ["channels.goat", "tasks_stress.goat", "creatures.goat"] {
        agrees(conformance::failures::without_failures(&example(name)));
    }
}

#[test]
fn change_together_gives_the_results_of_change_each_in_order() {
    agrees(
        "square = program(n) do n * n done
numbers = program(n, acc) do if n == 0 then acc else numbers(n - 1, link(n, acc)) done done
print(change_together([7], square));
print(change_together(numbers(5, []), square));
print(change_together(numbers(100, []), square) == change_each(numbers(100, []), square));
print(sum(change_together(numbers(1000, []), square)))",
    );
}

#[test]
fn rows_of_the_mandelbrot_set_computed_by_tasks_match_the_interpreter() {
    agrees(
        "steps = program(re, im, x, y, n) do
  if n == 24 or x * x + y * y > 4 then n else
    steps(re, im, x * x - y * y + re, 2 * x * y + im, n + 1)
  done
done
upto = program(n, acc) do if n == 0 then acc else upto(n - 1, link(n - 1, acc)) done done
row = program(r) do
  sum(change_each(upto(40, []), program(c) do
    steps(c / 40 * 3.5 - 2.5, r / 30 * 2 - 1, 0, 0, 0)
  done))
done
print(sum(change_together(upto(30, []), row)))",
    );
}

#[test]
fn an_agent_ends_with_the_state_it_stopped_at() {
    agrees(
        "inbox = channel();
inbox.send(1);
inbox.send(2);
inbox.send(3);
inbox.send(0);
inbox.send(100);
add = program(total, n) do if n == 0 then None else Some(total + n) done done
worker = agent(inbox, 10, add);
print(unwrap(worker.receive()));
print(inbox.receive())",
    );
}

#[test]
fn a_receive_nobody_can_answer_stops_the_root() {
    assert_eq!(halts("talk = channel();\ntalk.receive()"), STUCK);
}

#[test]
fn a_stuck_task_ends_and_the_program_goes_on() {
    let finished = threaded(
        "talk = channel();
spawn(program() do talk.receive() done);
print(\"root done\")",
    );
    assert_eq!(finished.printed, ["root done"]);
    assert!(finished.result.is_ok(), "{:?}", finished.result.err());
}

#[test]
fn a_task_nobody_holds_that_traps_stops_the_program() {
    let message = halts(
        "spawn(program() do trap(\"boom\") done);
talk = channel();
talk.receive()",
    );
    assert_eq!(message, "boom");
}

#[test]
fn a_failed_task_answers_err_and_the_program_carries_on() {
    let (src, printed, _) = conformance::failures::contained();
    assert_eq!(oracle_leaking(&src), printed);
    for run in 0..RUNS {
        let finished = threaded(&src);
        assert_eq!(finished.printed, printed, "run {run}");
        assert!(finished.result.is_ok(), "run {run}: {:?}", finished.result);
    }
}

#[test]
fn a_failed_task_that_must_stop_the_program_does() {
    for (src, message) in conformance::failures::stopping() {
        assert_eq!(oracle_stop(&src), message, "{src}");
        for _ in 0..RUNS {
            assert_eq!(halts(&src), message, "{src}");
        }
    }
}

#[test]
fn a_failed_task_keeps_what_its_unfinished_calls_held() {
    let finished = threaded(
        "fail = program(n) do
  if n > 0 then
    job = spawn(program() do trap(join_text(\"n\", \"o\")) done);
    ignored = job.receive();
    fail(n - 1)
  else 0 done
done
print(fail(100))",
    );
    assert_eq!(finished.printed, ["0"]);
    // One block each: the text `trap` was given, which the stopped call still held.
    assert_eq!(finished.result.expect("finishes"), 100);
}

#[test]
fn a_failed_task_out_of_memory_still_stops_the_program() {
    let host = HostInterface::of(HostKind::Turtle);
    let src = "grow = program(xs) do grow(link(join_text(\"a long enough line\", \"to fill the heap\"), xs)) done
job = spawn(program() do grow([]) done)
match job.receive() do Ok(n) then print(n) Err(why) then print(why) done";
    let module = goat::compile(src, Target::WasmThreads, &host).unwrap().code;
    let engine = goat_wasmtime::build_engine(&goat_wasmtime::threaded_config()).unwrap();
    let finished =
        goat_wasmtime::run_to_end_in(&engine, &module, NoHost, None, Some(16 << 20)).unwrap();
    assert_eq!(finished.printed, Vec::<String>::new());
    let message = finished.result.expect_err("the program stops").message;
    assert_eq!(message, goat_wasmtime::OUT_OF_MEMORY);
}

#[test]
fn a_task_that_traps_is_heard_by_whoever_receives_from_it() {
    assert_eq!(
        halts("job = spawn(program() do trap(\"boom\") done);\nunwrap(job.receive())"),
        "boom"
    );
    assert_eq!(
        halts(
            "job = spawn(program() do trap(\"quiet\") done);\nignored = job.try_receive();\nunwrap(job.receive())"
        ),
        "quiet"
    );
}

// Not `agrees`: the interpreter runs a task at its spawn, where this one would wait for ever.
#[test]
fn goat_sets_no_cap_on_the_tasks_running_at_once() {
    let finished = threaded(
        "waits = program(n) do
  if n == 0 then 0 else
    gate = channel();
    job = spawn(program() do gate.receive() done);
    rest = waits(n - 1);
    gate.send(1);
    rest + unwrap(job.receive())
  done
done
print(waits(300))",
    );
    assert_eq!(finished.result.expect("finishes"), 0, "leaked");
    assert_eq!(finished.printed, ["300"]);
}

#[test]
fn a_task_cannot_use_the_hosts_functions_but_the_root_can() {
    let host = HostInterface::of(HostKind::Turtle);
    let declare = "note = foreign \"test\" \"note\" (Number) -> Unit\n";
    let run = |body: &str| {
        let module = goat::compile(&format!("{declare}{body}"), Target::WasmThreads, &host)
            .unwrap()
            .code;
        goat_wasmtime::run_to_end_scheduled(
            &module,
            conformance::TestHost::default(),
            Schedule::Free,
        )
        .unwrap()
    };
    let root = run("note(1);\nprint(\"root noted\")");
    assert_eq!(root.host.log, ["note(1)"]);
    let task = run("job = spawn(program() do note(2) done);\nunwrap(job.receive())");
    let message = task
        .result
        .expect_err("the task cannot call the host")
        .message;
    assert!(
        message.contains("a task can compute and print"),
        "{message}"
    );
    assert!(task.host.log.is_empty());
}

#[test]
fn deep_recursion_in_a_task_ends_in_the_stack_overflow_trap() {
    let message = halts(
        "down = program(n) do 1 + down(n + 1) done
job = spawn(program() do down(0) done);
unwrap(job.receive())",
    );
    assert_eq!(message, goat::STACK_OVERFLOW);
}

#[test]
fn the_deterministic_scheduler_repeats_the_prints_of_tasks() {
    let src = "a = spawn(program() do print(\"task a\") done);
b = spawn(program() do print(\"task b\") done);
print(\"root\");
ignored = a.receive();
also = b.receive();
print(\"root again\")";
    let host = HostInterface::of(HostKind::Turtle);
    let module = goat::compile(src, Target::WasmThreads, &host).unwrap().code;
    for _ in 0..RUNS {
        let finished = goat_wasmtime::run_to_end_deterministic(&module, NoHost).unwrap();
        assert_eq!(finished.printed, ["root", "task a", "task b", "root again"]);
        assert_eq!(finished.result.ok(), Some(0));
    }
}

#[test]
fn a_plain_module_still_runs_each_task_at_spawn() {
    let host = HostInterface::of(HostKind::Turtle);
    let plain = goat::compile(
        "job = spawn(program() do print(\"working\");\n6 * 7 done);\nprint(\"spawned\");\nprint(job.receive())",
        Target::Wasm(Profile::Desktop),
        &host,
    )
    .unwrap()
    .code;
    let finished = goat_wasmtime::run_to_end(&plain, NoHost).unwrap();
    assert_eq!(finished.printed, ["working", "spawned", "Ok(42)"]);
}

#[test]
fn a_trap_with_a_computed_message_in_a_task_reports_that_text() {
    let src = "why = program(who) do join_text(\"no 日本 \", who) done
job = spawn(program() do trap(why(\"here\")) done);
unwrap(job.receive())";
    for _ in 0..RUNS {
        assert_eq!(halts(src), "no 日本 here");
    }
}

#[test]
fn a_computed_message_of_the_root_thread_names_its_call() {
    let src = "name = \"goat\"
trap(join_text(\"bad \", name))";
    let stopped = threaded(src).result.expect_err("the program traps");
    assert_eq!(
        goat::render_trap(src, &stopped.message, stopped.site)
            .lines()
            .next(),
        Some("trap: 2:1: bad goat")
    );
}
