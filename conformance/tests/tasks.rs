//! `channel`, `bounded_channel` and `spawn` (ADR 0048) on a host that runs a task to the end when
//! it is spawned. Every program runs on the MIR interpreter and as wasm, and the backends must
//! agree and leave nothing allocated.

use conformance::{
    OnFailure, Runtime, compiled_on, failures, interpret_on, on_failure, task_host, trap_text,
};
use goat::Profile::{self, Desktop, Embedded};
use std::fs;

fn run_on(runtime: Runtime, profile: Profile, src: &str) -> String {
    let (expected, live) = interpret_on(
        profile,
        goat::hosts::turtle::PRELUDE,
        src,
        &mut goat::NoHost,
    );
    assert_eq!(live, 0, "interpreter leaked on {profile:?}: {src}");
    let (printed, wasm_live) = compiled_on(runtime, profile, goat::hosts::turtle::PRELUDE, src);
    assert_eq!(wasm_live, 0, "compiled code leaked on {profile:?}: {src}");
    assert_eq!(
        printed, expected,
        "compiled code differs from interp on {profile:?}: {src}"
    );
    expected.join("\n")
}

/// Runs `src` on the interpreter and on `runtime`, on both profiles, which must print the same.
fn run(runtime: Runtime, src: &str) -> String {
    let desktop = run_on(runtime, Desktop, src);
    assert_eq!(
        run_on(runtime, Embedded, src),
        desktop,
        "profiles differ: {src}"
    );
    desktop
}

const STUCK: &str = "trap: waiting for a message nobody can send";

fn messages_come_out_oldest_first(runtime: Runtime) {
    let src = "talk = channel();
talk.send(1);
talk.send(2);
talk.send(3);
print(talk.receive());
print(talk.receive());
print(talk.receive())";
    assert_eq!(run(runtime, src), "1\n2\n3");
}

fn try_receive_never_waits(runtime: Runtime) {
    let src = "talk = channel();
print(talk.try_receive());
talk.send(\"hi\");
print(talk.try_receive());
print(talk.try_receive())";
    assert_eq!(run(runtime, src), "None\nSome(\"hi\")\nNone");
}

fn a_task_runs_at_spawn_and_its_handle_holds_the_result(runtime: Runtime) {
    if runtime == Runtime::Native {
        // A native task runs on a thread of its own, so its print may fall either side of the
        // root's; the root prints only what it receives.
        let src = "job = spawn(program() do 6 * 7 done);\nprint(job.receive());\nprint(job.try_receive())";
        assert_eq!(run(runtime, src), "Ok(42)\nSome(Ok(42))");
        return;
    }
    let src = "job = spawn(program() do print(\"working\");\n6 * 7 done);
print(\"spawned\");
print(job.receive());
print(job.try_receive())";
    assert_eq!(run(runtime, src), "working\nspawned\nOk(42)\nSome(Ok(42))");
}

fn a_finished_task_answers_ok_whatever_it_gives(runtime: Runtime) {
    let src = "text = spawn(program() do join_text(\"go\", \"at\") done);
half = spawn(program() do 1 / 2 done);
list = spawn(program() do [1, 2] done);
pair = spawn(program() do {x: 1, y: [\"a\"]} done);
tagged = spawn(program() do Err(\"the task's own\") done);
print(text.receive());
print(half.receive());
print(list.receive());
print(pair.receive());
print(tagged.receive());
print(list.try_receive());
print(length(unwrap(list.receive())) + unwrap(pair.receive()).x)";
    assert_eq!(
        run(runtime, src),
        "Ok(\"goat\")\nOk(0.5)\nOk([1, 2])\nOk({x: 1, y: [\"a\"]})\nOk(Err(\"the task's own\"))\nSome(Ok([1, 2]))\n3"
    );
}

fn a_task_sends_on_a_channel_it_is_handed(runtime: Runtime) {
    let src = "answer = program(outbox, n) do outbox.send(n * 2) done;
talk = channel();
spawn(program() do answer(talk, 21) done);
print(talk.receive())";
    assert_eq!(run(runtime, src), "42");
}

fn tasks_pass_messages_along_a_pipeline(runtime: Runtime) {
    let src = "stage = program(inbox, outbox) do outbox.send(inbox.receive() + 1) done;
a = channel();
b = channel();
c = channel();
a.send(1);
spawn(program() do stage(a, b) done);
spawn(program() do stage(b, c) done);
print(c.receive())";
    assert_eq!(run(runtime, src), "3");
}

fn a_bounded_channel_takes_its_capacity_and_no_more(runtime: Runtime) {
    let src = "small = bounded_channel(2);
small.send(1);
small.send(2);
print(small.receive());
small.send(3);
print(small.receive());
print(small.receive())";
    assert_eq!(run(runtime, src), "1\n2\n3");
    assert_eq!(
        trap_text(
            runtime,
            "full = bounded_channel(1);\nfull.send(1);\nfull.send(2)"
        ),
        STUCK
    );
}

fn a_receive_that_would_wait_stops_the_program(runtime: Runtime) {
    assert_eq!(
        trap_text(runtime, "talk = channel();\ntalk.receive()"),
        STUCK
    );
    if runtime == Runtime::Native {
        // A stuck task on a thread of its own just ends, and the root goes on.
        return;
    }
    assert_eq!(
        trap_text(
            runtime,
            "talk = channel();\nspawn(program() do talk.receive() done)"
        ),
        STUCK
    );
}

fn channels_of_every_kind_of_message_leave_nothing_allocated(runtime: Runtime) {
    let src = "texts = channel();
records = channel();
lists = channel();
texts.send(\"one\");
records.send({x: 1, y: [2, 3]});
lists.send([\"a\", \"b\"]);
texts.send(\"two\");
print(texts.receive());
print(records.receive());
print(lists.receive())";
    assert_eq!(run(runtime, src), "one\n{x: 1, y: [2, 3]}\n[\"a\", \"b\"]");
}

fn a_channel_may_carry_a_channel(runtime: Runtime) {
    let src = "requests = channel();
reply = channel();
requests.send(reply);
requests.receive().send(\"answered\");
print(reply.receive())";
    assert_eq!(run(runtime, src), "answered");
}

fn the_built_ins_work_as_values(runtime: Runtime) {
    let src = "make = channel;
talk = make();
talk.send(5);
start = spawn;
job = start(program() do talk.receive() * 2 done);
print(unwrap(job.receive()))";
    assert_eq!(run(runtime, src), "10");
}

fn many_channels_and_tasks_are_freed(runtime: Runtime) {
    let src = "total = program(n, sum) do
  if n == 0 then sum else
    talk = channel();
    talk.send(n);
    job = spawn(program() do talk.receive() done);
    total(n - 1, sum + unwrap(job.receive()))
  done
done
print(total(200, 0))";
    assert_eq!(run(runtime, src), "20100");
}

fn the_channels_example_prints_what_it_says(runtime: Runtime) {
    let path = format!("{}/../examples/channels.goat", env!("CARGO_MANIFEST_DIR"));
    let source = fs::read_to_string(path).unwrap();
    let said = "25\nhello\ngoat\nNone\nfrom a task\n3";
    let before = failures::without_failures(&source);
    assert_ne!(before, source, "the example has a task that fails");
    assert_eq!(run_on(runtime, Embedded, before), said);
    if on_failure(task_host(runtime)) == OnFailure::Contains {
        // What the failed task's unfinished calls held stays allocated (ADR 0050).
        let prelude = goat::hosts::turtle::PRELUDE;
        let (printed, _) = compiled_on(runtime, Desktop, prelude, &source);
        assert_eq!(
            printed.join("\n"),
            format!("{said}\nthe oven is too hot\nstill baking")
        );
    } else {
        assert_eq!(run_on(runtime, Desktop, before), said);
    }
}

fn the_tasks_stress_example_prints_its_total(runtime: Runtime) {
    let path = format!(
        "{}/../examples/tasks_stress.goat",
        env!("CARGO_MANIFEST_DIR")
    );
    assert_eq!(run(runtime, &fs::read_to_string(path).unwrap()), "900");
}

fn change_together_gives_the_results_of_change_each_in_order(runtime: Runtime) {
    let src = "square = program(n) do n * n done
numbers = program(n, acc) do if n == 0 then acc else numbers(n - 1, link(n, acc)) done done
print(change_together([7], square));
print(change_together(numbers(5, []), square));
print(change_together(numbers(100, []), square) == change_each(numbers(100, []), square));
print(sum(change_together(numbers(1000, []), square)))";
    assert_eq!(
        run(runtime, src),
        "[49]\n[1, 4, 9, 16, 25]\ntrue\n333833500"
    );
}

fn change_together_reports_the_trap_change_each_would(runtime: Runtime) {
    let src = "check = program(n) do if n == 3 then trap(\"three is unlucky\") else n done done
change_together([1, 2, 3, 4], check)";
    assert_eq!(trap_text(runtime, src), "trap: three is unlucky");
}

fn a_task_handle_with_an_unresolved_type_variable_lowers(runtime: Runtime) {
    let src =
        "go = program(xs) do change_each(xs, program(p) do spawn(program() do p done) done) done
x = go([])
print(length(go([1])))";
    assert_eq!(run(runtime, src), "1");
}

fn change_together_on_an_empty_list_then_a_full_one(runtime: Runtime) {
    let src = "square = program(n) do n * n done
print(change_together([], square));
print(change_together([3, 4], square))";
    assert_eq!(run(runtime, src), "[]\n[9, 16]");
}

fn an_agent_ends_with_the_state_it_stopped_at(runtime: Runtime) {
    let src = "inbox = channel();
inbox.send(1);
inbox.send(2);
inbox.send(3);
inbox.send(0);
inbox.send(100);
add = program(total, n) do if n == 0 then None else Some(total + n) done done
worker = agent(inbox, 10, add);
print(unwrap(worker.receive()));
print(inbox.receive())";
    assert_eq!(run(runtime, src), "16\n100");
}

fn the_creatures_example_prints_what_it_says(runtime: Runtime) {
    let path = format!("{}/../examples/creatures.goat", env!("CARGO_MANIFEST_DIR"));
    assert_eq!(
        run(runtime, &fs::read_to_string(path).unwrap()),
        "{energy: 3, name: \"Fido\"}\n{energy: 7, name: \"Fido\"}\n{energy: 10, name: \"Tilly\"}\n{energy: 11, name: \"Tilly\"}\n{energy: 7, name: \"Fido\"}\n{energy: 11, name: \"Tilly\"}"
    );
}

conformance::suite!(Wasmtime Wamr Native; messages_come_out_oldest_first try_receive_never_waits a_task_runs_at_spawn_and_its_handle_holds_the_result a_finished_task_answers_ok_whatever_it_gives a_task_sends_on_a_channel_it_is_handed tasks_pass_messages_along_a_pipeline a_bounded_channel_takes_its_capacity_and_no_more a_receive_that_would_wait_stops_the_program channels_of_every_kind_of_message_leave_nothing_allocated a_channel_may_carry_a_channel the_built_ins_work_as_values many_channels_and_tasks_are_freed the_channels_example_prints_what_it_says the_tasks_stress_example_prints_its_total change_together_gives_the_results_of_change_each_in_order change_together_reports_the_trap_change_each_would a_task_handle_with_an_unresolved_type_variable_lowers change_together_on_an_empty_list_then_a_full_one an_agent_ends_with_the_state_it_stopped_at the_creatures_example_prints_what_it_says);
