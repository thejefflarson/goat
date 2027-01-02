//! `channel`, `bounded_channel` and `spawn` (ADR 0048): handles are records of methods that take
//! the handle first, one channel has one message type, and the two kid-facing messages.

use goat_checker::export::{Failure, certify};
use goat_testkit::turtle::{PRELUDE, check};
use goat_testkit::{accepted, first_error, shown_type_of};

fn message_of(prelude: &str, source: &str) -> String {
    first_error(prelude, source).message
}

fn certified(source: &str) -> Result<(), Failure> {
    certify(&check(source).expect("the program is accepted"))
}

#[test]
fn a_channel_is_written_without_the_handle_it_passes_itself() {
    assert_eq!(
        shown_type_of(PRELUDE, "talk = channel();\ntalk.send(3);\ntalk"),
        "{receive: () -> Number, send: (Number) -> Unit, try_receive: () -> Option(Number)}"
    );
}

#[test]
fn a_task_handle_has_receive_and_try_receive() {
    assert_eq!(
        shown_type_of(PRELUDE, "job = spawn(program() do \"done\" done);\njob"),
        "{receive: () -> Result(String, String), try_receive: () -> Option(Result(String, String))}"
    );
}

#[test]
fn the_built_ins_are_functions() {
    assert_eq!(
        shown_type_of(PRELUDE, "channel"),
        "() -> {receive: () -> a, send: (a) -> Unit, try_receive: () -> Option(a)}"
    );
    assert_eq!(
        shown_type_of(PRELUDE, "bounded_channel"),
        "(Number) -> {receive: () -> a, send: (a) -> Unit, try_receive: () -> Option(a)}"
    );
    assert_eq!(
        shown_type_of(PRELUDE, "spawn"),
        "(() -> a) -> {receive: () -> Result(a, String), try_receive: () -> Option(Result(a, String))}"
    );
}

#[test]
fn what_a_receive_gives_is_what_was_sent() {
    let ty = |src: &str| goat_testkit::exact_type_of(PRELUDE, src);
    assert_eq!(ty("c = channel();\nc.send(1);\nc.receive()"), "Int");
    assert_eq!(ty("c = channel();\nc.send(\"hi\");\nc.receive()"), "String");
    assert_eq!(
        ty("job = spawn(program() do true done);\nunwrap(job.receive())"),
        "Bool"
    );
    assert_eq!(
        shown_type_of(
            PRELUDE,
            "job = spawn(program() do true done);\nx = job.receive();\n{x: x}"
        ),
        "{x: Result(Bool, String)}"
    );
    assert_eq!(
        shown_type_of(
            PRELUDE,
            "job = spawn(program() do true done);\nx = job.try_receive();\n{x: x}"
        ),
        "{x: Option(Result(Bool, String))}"
    );
    assert_eq!(
        ty(
            "c = bounded_channel(2);\nc.send(1);\nmatch c.try_receive() do Some(v) then v None then 0 done"
        ),
        "Int"
    );
}

#[test]
fn a_computed_channel_keeps_one_message_type() {
    let message = message_of(
        PRELUDE,
        "talk = channel();\ntalk.send(3);\ntalk.send(\"three\")",
    );
    assert!(
        message.starts_with("`talk` is one channel, so all its messages have one type"),
        "{message}"
    );
    assert!(message.contains("Number"), "{message}");
}

#[test]
fn a_name_for_a_channel_is_still_that_channel() {
    let message = message_of(
        PRELUDE,
        "talk = channel();\nalias = talk;\nalias.send(1);\ntalk.send(true)",
    );
    assert!(
        message.starts_with("`talk` is one channel, so all its messages have one type"),
        "{message}"
    );
}

#[test]
fn two_channels_have_two_message_types() {
    accepted(
        PRELUDE,
        "numbers = channel();\nwords = channel();\nnumbers.send(1);\nwords.send(\"one\");\nnumbers.receive()",
    );
}

#[test]
fn the_function_is_polymorphic_though_a_channel_is_not() {
    accepted(
        PRELUDE,
        "make = channel;\nnumbers = make();\nwords = make();\nnumbers.send(1);\nwords.send(\"one\");\nwords.receive()",
    );
}

#[test]
fn a_function_can_take_a_channel() {
    assert_eq!(
        goat_testkit::exact_type_of(
            PRELUDE,
            "double = program(inbox, outbox) do outbox.send(inbox.receive() * 2) done;\n\
             a = channel();\nb = channel();\na.send(21);\ndouble(a, b);\nb.receive()"
        ),
        "Int"
    );
}

#[test]
fn spawning_a_value_says_what_spawn_takes() {
    let message = message_of(PRELUDE, "spawn(3)");
    assert!(
        message.starts_with("`spawn` takes a program to run"),
        "{message}"
    );
}

#[test]
fn spawning_a_call_says_to_wrap_it_in_a_program() {
    let message = message_of(PRELUDE, "work = program() do 1 done;\nspawn(work())");
    assert!(
        message.starts_with("`spawn` takes a program to run"),
        "{message}"
    );
    assert!(
        message.contains("spawn(program() do work() done)"),
        "{message}"
    );
}

#[test]
fn spawn_takes_a_program_with_no_parameters() {
    assert!(goat_testkit::checks(PRELUDE, "spawn(program() do 1 done)"));
    assert!(!goat_testkit::checks(
        PRELUDE,
        "spawn(program(x) do x done)"
    ));
}

#[test]
fn a_capacity_is_a_whole_number() {
    assert!(goat_testkit::checks(PRELUDE, "bounded_channel(2)"));
    assert!(!goat_testkit::checks(PRELUDE, "bounded_channel(\"two\")"));
}

#[test]
fn a_prelude_without_lookup_cannot_make_a_channel() {
    let message = message_of(goat_testkit::NO_PRELUDE, "channel()");
    assert!(message.contains("`Option`"), "{message}");
}

#[test]
fn a_program_that_defines_the_name_keeps_its_own() {
    assert_eq!(
        goat_testkit::exact_type_of(PRELUDE, "spawn = program(n) do n + 1 done;\nspawn(1)"),
        "Int"
    );
}

#[test]
fn programs_that_use_handles_certify() {
    for source in [
        "talk = channel();\ntalk.send(3);\ntalk.receive()",
        "talk = channel();\ntalk",
        "job = spawn(program() do 6 * 7 done);\nx = job.receive();\n{x: x}",
        "job = spawn(program() do 6 * 7 done);\nunwrap(job.receive()) + 1",
        "job = spawn(program() do [1, 2] done);\nunwrap(job.receive())",
        "job = spawn(program() do {x: 1, y: \"a\"} done);\nunwrap(job.receive()).x",
        "start = program(n) do spawn(program() do n done) done;\na = start(1);\nb = start(\"b\");\nunwrap(b.receive())",
        "job = spawn(program() do 6 * 7 done);\nignored = job.try_receive()",
        "c = bounded_channel(2);\nc.send(1);\nmatch c.try_receive() do Some(v) then v None then 0 done",
        "c = channel();\nc.send(c)",
    ] {
        if let Err(failure) = certified(source) {
            panic!("{source:?} does not certify: {failure}");
        }
    }
}

#[test]
fn a_built_in_used_as_a_value_certifies() {
    for source in [
        "channel",
        "spawn",
        "make = bounded_channel;\nmake(1)",
        "make = channel;\na = make();\nb = make();\na.send(1);\nb.send(\"one\");\nb.receive()",
    ] {
        if let Err(failure) = certified(source) {
            panic!("{source:?} does not certify: {failure}");
        }
    }
}

#[test]
fn a_function_that_takes_a_handle_certifies() {
    for source in [
        "ping = program(c) do c.send(1) done;\nc = channel();\nping(c);\nc.receive()",
        "print(change_together([1, 2], program(n) do n * n done))",
    ] {
        if let Err(failure) = certified(source) {
            panic!("{source:?} does not certify: {failure}");
        }
    }
}
