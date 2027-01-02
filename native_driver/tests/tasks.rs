//! Tasks and channels on threads (ADR 0048), run through the native driver. A program here is
//! Kahn-shaped (each channel has one sender, tasks block only on `receive`, and only the root
//! prints), so what it prints does not depend on how the threads interleave.

use goat::{HostInterface, NoHost, Profile};
use goat_native_driver::{Run, build, clang_available};

macro_rules! need_clang {
    () => {
        if !clang_available() {
            eprintln!("skipping: clang is not available");
            return;
        }
    };
}

fn run(source: &str) -> Run<NoHost> {
    let host = HostInterface::new(goat::hosts::turtle::PRELUDE);
    // A task's recursion needs the room a test thread's stack does not have.
    let library =
        build(Profile::Desktop, source, &host).unwrap_or_else(|e| panic!("{source}: {e}"));
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(1 << 28)
            .spawn_scoped(scope, || library.run(NoHost).unwrap())
            .unwrap()
            .join()
            .unwrap()
    })
}

fn stopped(source: &str) -> String {
    let run = run(source);
    match run.result {
        Err(stopped) => stopped.message,
        Ok(()) => panic!("the program should stop: {source}"),
    }
}

const STUCK: &str = "waiting for a message nobody can send";

#[test]
fn a_task_computes_on_its_own_thread_and_the_root_receives_its_result() {
    need_clang!();
    let run = run(
        "job = spawn(program() do 6 * 7 done);\nprint(job.receive());\nprint(job.try_receive())",
    );
    assert_eq!(run.result, Ok(()));
    assert_eq!(run.printed, ["Ok(42)", "Some(Ok(42))"]);
    assert_eq!(run.live_allocs, 0);
}

#[test]
fn a_task_of_every_kind_of_result_hands_it_back() {
    need_clang!();
    let run = run("words = spawn(program() do \"a task says\" done);
nothing = spawn(program() do print(\"quiet\") done);
pair = spawn(program() do {x: 1, y: [2, 3]} done);
print(unwrap(words.receive()));
print(pair.receive());
print(pair.receive());
print(nothing.try_receive() == nothing.try_receive())");
    assert_eq!(run.result, Ok(()));
    assert_eq!(run.live_allocs, 0, "{:?}", run.printed);
    assert!(run.printed.contains(&"a task says".to_string()));
    assert_eq!(
        run.printed
            .iter()
            .filter(|l| *l == "Ok({x: 1, y: [2, 3]})")
            .count(),
        2
    );
}

const SUM: &str = "sum = program(talk, n, total) do
  if n == 0 then total else sum(talk, n - 1, total + talk.receive()) done
done\n";

#[test]
fn a_producer_task_feeds_the_root_through_a_channel() {
    need_clang!();
    let run = run(&format!(
        "{SUM}talk = channel();
produce = program(n) do
  if n > 0 then
    talk.send(n);
    produce(n - 1)
  else 0 done
done;
spawn(program() do produce(1000) done);
print(sum(talk, 1000, 0))"
    ));
    assert_eq!(run.result, Ok(()));
    assert_eq!(run.printed, ["500500"]);
    assert_eq!(run.live_allocs, 0);
}

#[test]
fn a_bounded_channel_makes_a_fast_producer_wait_for_a_slow_consumer() {
    need_clang!();
    let run = run(&format!(
        "{SUM}talk = bounded_channel(2);
produce = program(n) do
  if n > 0 then
    talk.send(n);
    produce(n - 1)
  else 0 done
done;
job = spawn(program() do produce(300) done);
print(sum(talk, 300, 0));
print(unwrap(job.receive()))"
    ));
    assert_eq!(run.result, Ok(()));
    assert_eq!(run.printed, ["45150", "0"]);
    assert_eq!(run.live_allocs, 0);
}

#[test]
fn tasks_pass_messages_along_a_pipeline() {
    need_clang!();
    let run = run("stage = program(inbox, outbox) do
  value = inbox.receive();
  if value < 0 then 0 else
    outbox.send(value + 1);
    stage(inbox, outbox)
  done
done
a = channel();
b = channel();
c = channel();
d = channel();
spawn(program() do stage(a, b) done);
spawn(program() do stage(b, c) done);
spawn(program() do stage(c, d) done);
a.send(10);
a.send(20);
print(d.receive());
print(d.receive());
a.send(-1)");
    assert_eq!(run.result, Ok(()));
    assert_eq!(run.printed, ["13", "23"]);
}

#[test]
fn a_parallel_map_gives_the_results_in_list_order() {
    need_clang!();
    let run = run("square = program(n) do n * n done
start = program(list, jobs) do
  if length(list) == 0 then jobs else
    head = expect(first(list), \"more\");
    start(expect(rest(list), \"more\"), add(jobs, spawn(program() do square(head) done)))
  done
done
collect = program(jobs, results) do
  if length(jobs) == 0 then results else
    collect(expect(rest(jobs), \"more\"), add(results, unwrap(expect(first(jobs), \"more\").receive())))
  done
done
print(collect(start([1, 2, 3, 4, 5, 6, 7, 8], []), []))");
    assert_eq!(run.result, Ok(()));
    assert_eq!(run.printed, ["[1, 4, 9, 16, 25, 36, 49, 64]"]);
    assert_eq!(run.live_allocs, 0);
}

#[test]
fn a_receive_nobody_can_answer_stops_the_root() {
    need_clang!();
    assert_eq!(stopped("talk = channel();\ntalk.receive()"), STUCK);
    assert_eq!(
        stopped("full = bounded_channel(1);\nfull.send(1);\nfull.send(2)"),
        STUCK
    );
}

#[test]
fn a_root_and_a_task_that_wait_on_each_other_are_stuck_at_the_root() {
    need_clang!();
    assert_eq!(
        stopped(
            "a = channel();\nb = channel();\n\
             spawn(program() do a.send(b.receive()) done);\n\
             a.receive()"
        ),
        STUCK
    );
}

#[test]
fn a_task_that_is_stuck_just_ends_and_the_root_goes_on() {
    need_clang!();
    let run =
        run("talk = channel();\nspawn(program() do talk.receive() done);\nprint(\"root went on\")");
    assert_eq!(run.result, Ok(()));
    assert_eq!(run.printed, ["root went on"]);
}

#[test]
fn a_failed_task_answers_err_and_the_program_carries_on() {
    need_clang!();
    let (source, printed, _) = conformance::failures::contained();
    for limit in [1, 2, 8] {
        let run = run_with_threads(&source, limit);
        assert_eq!(run.result, Ok(()), "{limit} threads");
        assert_eq!(run.printed, printed, "{limit} threads");
    }
    let run = run_deterministically(&source);
    assert_eq!(run.result, Ok(()));
    assert_eq!(run.printed, printed);
}

#[test]
fn a_failed_task_that_must_stop_the_program_does() {
    need_clang!();
    for (source, message) in conformance::failures::stopping() {
        assert_eq!(stopped(&source), message, "{source}");
    }
}

#[test]
fn a_failed_task_out_of_memory_still_stops_the_program() {
    need_clang!();
    let source = "grow = program(xs) do grow(link(join_text(\"a long enough line\", \"to fill the heap\"), xs)) done
job = spawn(program() do grow([]) done)
match job.receive() do Ok(n) then print(n) Err(why) then print(why) done";
    assert_eq!(stopped(source), goat::HEAP_BUDGET_EXHAUSTED);
}

#[test]
fn a_failed_task_keeps_what_its_unfinished_calls_held() {
    need_clang!();
    let run = run("fail = program(n) do
  if n > 0 then
    job = spawn(program() do trap(join_text(\"n\", \"o\")) done);
    ignored = job.receive();
    fail(n - 1)
  else 0 done
done
print(fail(100))");
    assert_eq!(run.printed, ["0"]);
    // One block each: the text `trap` was given, which the stopped call still held.
    assert_eq!(run.live_allocs, 100);
}

#[test]
fn a_failed_task_and_two_waiting_on_it_stress() {
    need_clang!();
    let source = "always = program() do true done
fail = program() do spawn(program() do if always() then trap(\"boom\") else 1 done done) done
words = program(job) do match job.receive() do Ok(n) then \"ok\" Err(why) then why done done
once = program(n, total) do
  if n == 0 then total else
    job = fail();
    other = spawn(program() do words(job) done);
    third = spawn(program() do words(job) done);
    heard = [words(job), unwrap(other.receive()), unwrap(third.receive())];
    once(n - 1, total + length(heard))
  done
done
print(once(200, 0))";
    let run = run(source);
    assert_eq!(run.result, Ok(()));
    assert_eq!(run.printed, ["600"]);
}

#[test]
fn a_parallel_map_reports_the_trap_a_sequential_one_would() {
    need_clang!();
    let source =
        "inverse = program(n) do if n == 0 then trap(\"twelve over zero\") else 12 // n done done
start = program(list, jobs) do
  if length(list) == 0 then jobs else
    head = expect(first(list), \"more\");
    start(expect(rest(list), \"more\"), add(jobs, spawn(program() do inverse(head) done)))
  done
done
collect = program(jobs, results) do
  if length(jobs) == 0 then results else
    collect(expect(rest(jobs), \"more\"), add(results, unwrap(expect(first(jobs), \"more\").receive())))
  done
done
print(collect(start([4, 3, 0, 2], []), []))";
    assert_eq!(stopped(source), "twelve over zero");
}

#[test]
fn a_trap_in_a_task_nobody_holds_stops_the_program() {
    need_clang!();
    assert_eq!(
        stopped("spawn(program() do trap(\"boom\") done);\ntalk = channel();\ntalk.receive()"),
        "boom"
    );
}

#[test]
fn a_trap_in_a_task_whose_handle_is_dropped_unheard_stops_the_program() {
    need_clang!();
    let source = "job = spawn(program() do trap(\"boom\") done);\nprint(\"never looked\")";
    assert_eq!(stopped(source), "boom");
}

#[test]
fn goat_sets_no_cap_on_the_tasks_running_at_once() {
    need_clang!();
    let source = "gate = channel();
wait = program() do gate.receive() done;
start = program(n) do
  if n == 0 then 0 else
    spawn(wait);
    start(n - 1)
  done
done
start(300);
gate.receive()";
    assert_eq!(stopped(source), "waiting for a message nobody can send");
}

/// Tasks still running the program's code when the root traps must be parked before the run
/// returns, since the caller may unload the library the moment it does.
#[test]
fn a_root_trap_waits_for_tasks_still_running_program_code_to_park() {
    need_clang!();
    let source = "gate = channel();
spin = program(n) do if n == 0 then gate.receive() else spin(n - 1) done done;
start = program(n) do
  if n == 0 then 0 else
    spawn(program() do spin(30000000) done);
    start(n - 1)
  done
done
start(4);
trap(\"root gave up\")";
    assert_eq!(stopped(source), "root gave up");
}

#[test]
fn many_tasks_one_after_another_reuse_the_instances_and_free_everything() {
    need_clang!();
    let run = run("total = program(n, sum) do
  if n == 0 then sum else
    talk = channel();
    talk.send(n);
    job = spawn(program() do talk.receive() done);
    total(n - 1, sum + unwrap(job.receive()))
  done
done
print(total(600, 0))");
    assert_eq!(run.result, Ok(()));
    assert_eq!(run.printed, ["180300"]);
    assert_eq!(run.live_allocs, 0);
}

/// Several tasks send strings on one channel while the root receives: the channel's lock, the
/// counts that stuck detection reads and the atomic reference counts of the messages all run at
/// once, and nothing may be lost, doubled or leaked.
#[test]
fn many_senders_one_receiver_stress_channels_and_reference_counts() {
    need_clang!();
    let run = run(&format!(
        "{SUM}talk = channel();
done_channel = channel();
shout = program(who, n) do
  if n > 0 then
    talk.send(who * 1000 + n);
    shout(who, n - 1)
  else 0 done
done
start = program(who) do
  if who == 0 then 0 else
    spawn(program() do shout(who, 500) done);
    start(who - 1)
  done
done
start(16);
print(sum(talk, 16 * 500, 0))"
    ));
    assert_eq!(run.result, Ok(()));
    // Each sender `who` sends who*1000 + n for n in 1..=500.
    let expected: i64 = (1..=16)
        .map(|who: i64| who * 1000 * 500 + 500 * 501 / 2)
        .sum();
    assert_eq!(run.printed, [expected.to_string()]);
    assert_eq!(run.live_allocs, 0);
}

/// Strings are reference-counted heap objects shared across threads by `send` and `receive`.
#[test]
fn shared_strings_cross_threads_without_leaking() {
    need_clang!();
    let run = run("echo = program(inbox, outbox, n) do
  if n > 0 then
    outbox.send(inbox.receive());
    echo(inbox, outbox, n - 1)
  else 0 done
done
count = program(box, n, total) do
  if n == 0 then total else count(box, n - 1, total + 1) done
done
requests = channel();
replies = channel();
spawn(program() do echo(requests, replies, 400) done);
fill = program(n) do
  if n > 0 then
    requests.send(\"a message that lives on the heap, number\");
    fill(n - 1)
  else 0 done
done
fill(400);
drain = program(n, last) do
  if n == 0 then last else drain(n - 1, replies.receive()) done
done
print(drain(400, \"\"))");
    assert_eq!(run.result, Ok(()));
    assert_eq!(run.printed, ["a message that lives on the heap, number"]);
    assert_eq!(run.live_allocs, 0);
}

/// Like `run`, with the deterministic scheduler on.
fn run_deterministically(source: &str) -> Run<NoHost> {
    let host = HostInterface::new(goat::hosts::turtle::PRELUDE);
    let library = build(Profile::Desktop, source, &host)
        .unwrap_or_else(|e| panic!("{source}: {e}"))
        .deterministic();
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(1 << 28)
            .spawn_scoped(scope, || library.run(NoHost).unwrap())
            .unwrap()
            .join()
            .unwrap()
    })
}

/// Two tasks that print and then poll, so the baton passes at every poll. Their lines interleave,
/// which free-running threads would do in any order.
const INTERLEAVED: &str = "idle = channel();
count = program(name, n) do
  if n == 0 then 0 else
    print({task: name, step: n});
    idle.try_receive();
    count(name, n - 1)
  done
done
a = spawn(program() do count(\"a\", 3) done);
b = spawn(program() do count(\"b\", 3) done);
print(\"root\");
ignored = a.receive();
also = b.receive()";

#[test]
fn the_deterministic_scheduler_runs_tasks_in_spawn_order_and_hands_over_at_a_wait() {
    need_clang!();
    let run = run_deterministically(
        "a = spawn(program() do print(\"task a\") done);
b = spawn(program() do print(\"task b\") done);
print(\"root\");
ignored = a.receive();
also = b.receive();
print(\"root again\")",
    );
    assert_eq!(run.result, Ok(()));
    assert_eq!(run.printed, ["root", "task a", "task b", "root again"]);
    assert_eq!(run.live_allocs, 0);
}

#[test]
fn deterministic_runs_of_a_program_with_several_printing_tasks_repeat_exactly() {
    need_clang!();
    let first = run_deterministically(INTERLEAVED);
    assert_eq!(first.result, Ok(()));
    assert_eq!(first.live_allocs, 0);
    for _ in 0..10 {
        let again = run_deterministically(INTERLEAVED);
        assert_eq!(again.printed, first.printed);
    }
    assert_eq!(
        first.printed,
        [
            "root",
            "{step: 3, task: \"a\"}",
            "{step: 3, task: \"b\"}",
            "{step: 2, task: \"a\"}",
            "{step: 2, task: \"b\"}",
            "{step: 1, task: \"a\"}",
            "{step: 1, task: \"b\"}",
            "Ok(0)",
        ]
    );
}

#[test]
fn the_deterministic_scheduler_lets_a_polling_root_see_a_task_finish() {
    need_clang!();
    let run = run_deterministically(
        "job = spawn(program() do 6 * 7 done);
wait = program(job) do
  match job.try_receive() do
    Some(answer) then unwrap(answer)
    None then wait(job)
  done
done
print(wait(job))",
    );
    assert_eq!(run.result, Ok(()));
    assert_eq!(run.printed, ["42"]);
}

#[test]
fn the_deterministic_scheduler_still_finds_a_stuck_program_and_a_trap() {
    need_clang!();
    let run = run_deterministically(
        "talk = channel();\nspawn(program() do talk.receive() done);\ntalk.receive()",
    );
    match run.result {
        Err(stopped) => assert_eq!(stopped.message, STUCK),
        Ok(()) => panic!("a receive nobody can answer stops the program"),
    }
    let run = run_deterministically(
        "job = spawn(program() do trap(\"boom\") done);\nprint(\"before\");\nunwrap(job.receive())",
    );
    assert_eq!(run.printed, ["before"]);
    match run.result {
        Err(stopped) => assert_eq!(stopped.message, "boom"),
        Ok(()) => panic!("unwrapping a failed task stops the program"),
    }
}

/// Like `run`, with at most `limit` threads computing at once.
fn run_with_threads(source: &str, limit: usize) -> Run<NoHost> {
    let host = HostInterface::new(goat::hosts::turtle::PRELUDE);
    let library = build(Profile::Desktop, source, &host)
        .unwrap_or_else(|e| panic!("{source}: {e}"))
        .threads(limit);
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(1 << 28)
            .spawn_scoped(scope, || library.run(NoHost).unwrap())
            .unwrap()
            .join()
            .unwrap()
    })
}

#[test]
fn a_thread_budget_of_one_still_runs_tasks_that_wait_on_each_other() {
    need_clang!();
    let run = run_with_threads(
        "stage = program(inbox, outbox) do outbox.send(inbox.receive() + 1) done;
a = channel();
b = channel();
c = channel();
d = channel();
spawn(program() do stage(c, d) done);
spawn(program() do stage(b, c) done);
spawn(program() do stage(a, b) done);
a.send(1);
print(d.receive())",
        1,
    );
    assert_eq!(run.result, Ok(()));
    assert_eq!(run.printed, ["4"]);
    assert_eq!(run.live_allocs, 0);
}

#[test]
fn a_thread_budget_of_one_lets_a_polling_root_see_a_task_finish() {
    need_clang!();
    let run = run_with_threads(
        "job = spawn(program() do 6 * 7 done);
wait = program(job) do
  match job.try_receive() do
    Some(answer) then unwrap(answer)
    None then wait(job)
  done
done
print(wait(job))",
        1,
    );
    assert_eq!(run.result, Ok(()));
    assert_eq!(run.printed, ["42"]);
}

#[test]
fn a_thread_budget_still_finds_a_stuck_program() {
    need_clang!();
    let run = run_with_threads(
        "talk = channel();\nspawn(program() do talk.receive() done);\ntalk.receive()",
        1,
    );
    match run.result {
        Err(stopped) => assert_eq!(stopped.message, STUCK),
        Ok(()) => panic!("a receive nobody can answer stops the program"),
    }
}
