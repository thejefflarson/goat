//! `SetField`, the node a channel's queue is replaced with, and the lowering of `channel`,
//! `bounded_channel` and `spawn` (ADR 0048): the verifier, the interpreter, and what mono makes.

use goat_mir::*;
use goat_testkit::mir_build::*;
use goat_testkit::turtle::{PRELUDE, check_with_prelude};

/// A program whose layout 2 is a cell holding a pointer to a one-field record.
fn with_cell(body: Expr, ret: MTy) -> Program {
    let mut p = program(vec![func(ret, body)]);
    p.layouts.push(Layout::Record(vec![record_ty()]));
    p
}

fn kinds(p: &Program) -> Vec<ErrorKind> {
    verify(p)
        .expect_err("expected verification to fail")
        .into_iter()
        .map(|e| e.kind)
        .collect()
}

fn run_verified(p: &Program) -> Outcome {
    assert_eq!(verify(p), Ok(()));
    run(p).expect("program runs")
}

#[test]
fn set_field_overwrites_a_field_of_a_shared_record() {
    // let a = {1}; a is held twice; a.0 := 5; a.0
    let body = let_(
        0,
        alloc_record(1),
        let_(
            1,
            Expr::Dup(Local(0)),
            let_(
                2,
                Expr::SetField(Local(0), 0, Box::new(int(5))),
                let_(
                    3,
                    Expr::Field(Local(0), 0),
                    let_(4, drop_(0), let_(5, drop_(0), local(3))),
                ),
            ),
        ),
    );
    let out = run_verified(&program(vec![func(MTy::Int, body)]));
    assert_eq!(out.value, Value::Int(5));
    assert_eq!(out.live_allocations, 0);
}

#[test]
fn set_field_releases_the_value_it_replaces() {
    // let cell = {{1}}; let held = cell.0; cell.0 := {2}; the first record lives on in `held`
    let body = let_(
        0,
        Expr::AllocRecord(CELL, vec![alloc_record(1)]),
        let_(
            1,
            Expr::Field(Local(0), 0),
            let_(
                2,
                Expr::SetField(Local(0), 0, Box::new(alloc_record(2))),
                let_(
                    3,
                    Expr::Field(Local(1), 0),
                    let_(4, drop_(1), let_(5, drop_(0), local(3))),
                ),
            ),
        ),
    );
    let out = run_verified(&with_cell(body, MTy::Int));
    assert_eq!(out.value, Value::Int(1));
    assert_eq!(out.live_allocations, 0);
}

#[test]
fn the_shared_field_replacement_program_runs_as_documented() {
    let out = run_verified(&field_replacement());
    assert_eq!(out.value, Value::Int(12));
    assert_eq!(out.allocations, 3);
    assert_eq!(out.live_allocations, 0);
}

#[test]
fn set_field_frees_a_replaced_value_nothing_else_holds() {
    let body = let_(
        0,
        Expr::AllocRecord(CELL, vec![alloc_record(1)]),
        let_(
            1,
            Expr::SetField(Local(0), 0, Box::new(alloc_record(2))),
            let_(2, drop_(0), int(0)),
        ),
    );
    let out = run_verified(&with_cell(body, MTy::Int));
    assert_eq!(out.allocations, 3);
    assert_eq!(out.live_allocations, 0);
}

#[test]
fn set_field_is_an_effect_that_a_pass_must_keep() {
    let body = let_(
        0,
        alloc_record(1),
        let_(
            1,
            Expr::SetField(Local(0), 0, Box::new(int(2))),
            let_(2, drop_(0), int(0)),
        ),
    );
    assert_eq!(effects(&body), [Effect::Store]);
}

#[test]
fn set_field_checks_its_record_its_field_and_its_value() {
    let set = |record: Expr, at: usize, value: Expr| {
        program(vec![func(
            MTy::Int,
            let_(
                0,
                record,
                let_(
                    1,
                    Expr::SetField(Local(0), at, Box::new(value)),
                    let_(2, drop_(0), int(0)),
                ),
            ),
        )])
    };
    assert_eq!(verify(&set(alloc_record(1), 0, int(2))), Ok(()));
    assert!(kinds(&set(alloc_record(1), 1, int(2))).contains(&ErrorKind::BadFieldIndex(1)));
    assert!(
        kinds(&set(alloc_record(1), 0, float(2.0))).contains(&ErrorKind::TypeMismatch {
            expected: MTy::Int,
            found: MTy::Float
        })
    );
    let on_a_number = program(vec![func(
        MTy::Int,
        let_(
            0,
            int(1),
            let_(1, Expr::SetField(Local(0), 0, Box::new(int(2))), int(0)),
        ),
    )]);
    assert!(kinds(&on_a_number).contains(&ErrorKind::NotAPointer(MTy::Int)));
}

fn lower(src: &str) -> Program {
    let checked = check_with_prelude(PRELUDE, src).expect("checks");
    let p = mono(&checked).expect("lowers");
    assert_eq!(verify(&p), Ok(()), "{src}");
    p
}

fn printed(src: &str) -> (Vec<String>, usize) {
    let out = run(&lower(src)).expect("runs");
    let lines = out
        .printed
        .iter()
        .map(|line| {
            line.iter()
                .map(|piece| match piece {
                    Piece::Text(bytes) => String::from_utf8_lossy(bytes).into_owned(),
                    Piece::Int(n) => n.to_string(),
                    Piece::Number(n) => n.to_string(),
                })
                .collect::<String>()
        })
        .collect();
    (lines, out.live_allocations)
}

#[test]
fn a_channel_hands_messages_back_oldest_first() {
    let (lines, live) = printed(
        "talk = channel();\ntalk.send(1);\ntalk.send(2);\ntalk.send(3);\n\
         print(talk.receive());\nprint(talk.receive());\nprint(talk.receive())",
    );
    assert_eq!(lines, ["1", "2", "3"]);
    assert_eq!(live, 0);
}

#[test]
fn try_receive_takes_a_message_only_when_one_is_there() {
    let (lines, live) = printed(
        "talk = channel();\nprint(talk.try_receive());\ntalk.send(7);\n\
         print(talk.try_receive());\nprint(talk.try_receive())",
    );
    assert_eq!(lines, ["None", "Some(7)", "None"]);
    assert_eq!(live, 0);
}

#[test]
fn two_channels_keep_their_own_messages() {
    let (lines, _) = printed(
        "a = channel();\nb = channel();\na.send(1);\nb.send(2);\n\
         print(b.receive());\nprint(a.receive())",
    );
    assert_eq!(lines, ["2", "1"]);
}

#[test]
fn a_channel_of_strings_frees_what_it_holds() {
    let (lines, live) = printed(
        "talk = channel();\ntalk.send(\"one\");\ntalk.send(\"two\");\nprint(talk.receive())",
    );
    assert_eq!(lines, ["one"]);
    assert_eq!(live, 0);
}

#[test]
fn a_task_runs_when_it_is_spawned() {
    let (lines, live) = printed(
        "job = spawn(program() do print(\"working\");\n6 * 7 done);\nprint(\"spawned\");\n\
         print(job.receive());\nprint(job.try_receive())",
    );
    assert_eq!(lines, ["working", "spawned", "Ok(42)", "Some(Ok(42))"]);
    assert_eq!(live, 0);
}

#[test]
fn a_task_can_send_on_a_channel_it_is_handed() {
    let (lines, _) = printed(
        "talk = channel();\nspawn(program() do talk.send(\"from a task\") done);\n\
         print(talk.receive())",
    );
    assert_eq!(lines, ["from a task"]);
}

#[test]
fn a_bounded_channel_holds_what_its_capacity_allows() {
    let (lines, live) = printed(
        "small = bounded_channel(2);\nsmall.send(1);\nsmall.send(2);\n\
         print(small.receive());\nsmall.send(3);\nprint(small.receive());\nprint(small.receive())",
    );
    assert_eq!(lines, ["1", "2", "3"]);
    assert_eq!(live, 0);
}

fn trap_of(src: &str) -> String {
    match run(&lower(src)) {
        Err(InterpError::Trap(message)) => message,
        other => panic!("expected a trap, got {other:?}"),
    }
}

#[test]
fn a_receive_that_would_wait_stops_the_program() {
    assert_eq!(
        trap_of("talk = channel();\ntalk.receive()"),
        "waiting for a message nobody can send"
    );
    assert_eq!(
        trap_of("talk = channel();\ntalk.send(1);\ntalk.receive();\ntalk.receive()"),
        "waiting for a message nobody can send"
    );
}

#[test]
fn a_send_that_would_wait_stops_the_program() {
    assert_eq!(
        trap_of("full = bounded_channel(1);\nfull.send(1);\nfull.send(2)"),
        "waiting for a message nobody can send"
    );
    assert_eq!(
        trap_of("none = bounded_channel(0);\nnone.send(1)"),
        "waiting for a message nobody can send"
    );
}

fn board_trap_of(src: &str) -> String {
    let checked = check_with_prelude(PRELUDE, src).expect("checks");
    let p = mono_for(&checked, Profile::Embedded).expect("lowers");
    assert_eq!(verify(&p), Ok(()), "{src}");
    match run(&p) {
        Err(InterpError::Trap(message)) => message,
        other => panic!("expected a trap, got {other:?}"),
    }
}

#[test]
fn a_task_that_would_wait_says_the_device_cannot_yet_on_the_embedded_profile() {
    let board = "tasks can't wait for messages on this device yet";
    assert_eq!(board_trap_of("talk = channel();\ntalk.receive()"), board);
    assert_eq!(
        board_trap_of("full = bounded_channel(1);\nfull.send(1);\nfull.send(2)"),
        board
    );
    assert_eq!(
        board_trap_of("talk = channel();\nspawn(program() do talk.receive() done)"),
        board
    );
}

#[test]
fn a_task_that_would_wait_says_it_cannot_here_on_a_page_without_threads() {
    for src in [
        "talk = channel();\ntalk.receive()",
        "full = bounded_channel(1);\nfull.send(1);\nfull.send(2)",
        "talk = channel();\nspawn(program() do talk.receive() done)",
    ] {
        let checked = check_with_prelude(PRELUDE, src).expect("checks");
        let p = mono_with(&checked, Profile::Desktop, Tasks::InPage).expect("lowers");
        assert_eq!(verify(&p), Ok(()), "{src}");
        match run(&p) {
            Err(InterpError::Trap(message)) => {
                assert_eq!(message, "tasks can't wait for messages here", "{src}")
            }
            other => panic!("expected a trap, got {other:?}"),
        }
    }
}

#[test]
fn a_task_that_does_not_wait_runs_on_the_embedded_profile() {
    let checked = check_with_prelude(
        PRELUDE,
        "talk = channel();\nspawn(program() do talk.send(7) done);\ntalk.receive()",
    )
    .expect("checks");
    let p = mono_for(&checked, Profile::Embedded).expect("lowers");
    assert_eq!(verify(&p), Ok(()));
    let out = run(&p).expect("runs");
    assert_eq!(out.value, Value::Int(7));
    assert_eq!(out.live_allocations, 0);
}

#[test]
fn a_receive_in_a_task_stops_the_program_too() {
    assert_eq!(
        trap_of("talk = channel();\nspawn(program() do talk.receive() done)"),
        "waiting for a message nobody can send"
    );
}

#[test]
fn every_handle_call_names_its_place_in_the_source() {
    let p = lower("talk = channel();\ntalk.receive()");
    let mut sites = 0;
    for func in &p.funcs {
        func.body
            .for_each_node(&mut |e| sites += usize::from(matches!(e, Expr::Site(..))));
    }
    assert!(
        sites >= 1,
        "a trap in the handle's function is blamed on the call"
    );
}

fn functions_that_replace_a_field(p: &Program) -> usize {
    p.funcs
        .iter()
        .filter(|f| effects(&f.body).contains(&Effect::Store))
        .count()
}

#[test]
fn a_channels_three_methods_each_replace_the_queue_and_a_task_replaces_nothing() {
    let channel = lower(
        "talk = channel();
talk.send(1);
talk.receive()",
    );
    assert_eq!(
        functions_that_replace_a_field(&channel),
        3,
        "send, receive, try_receive"
    );
    let task = lower(
        "job = spawn(program() do 1 done);
unwrap(job.receive())",
    );
    assert_eq!(functions_that_replace_a_field(&task), 0);
}

#[test]
fn a_channel_made_in_a_loop_is_a_new_channel_each_time() {
    let (lines, live) =
        printed("for i from 1 to 3 do\n  c = channel();\n  c.send(i);\n  print(c.receive())\ndone");
    assert_eq!(lines, ["1", "2", "3"]);
    assert_eq!(live, 0);
}

#[test]
fn the_built_ins_work_as_values() {
    let (lines, _) = printed(
        "make = channel;\nc = make();\nc.send(5);\nprint(c.receive());\n\
         start = spawn;\nj = start(program() do 9 done);\nprint(unwrap(j.receive()))",
    );
    assert_eq!(lines, ["5", "9"]);
}

fn threaded(src: &str, tasks: Tasks, profile: Profile) -> Program {
    let checked = check_with_prelude(PRELUDE, src).expect("checks");
    let p = mono_with(&checked, profile, tasks).expect("monomorphizes");
    assert_eq!(verify(&p), Ok(()), "{src}");
    p
}

fn host_calls(p: &Program) -> Vec<&str> {
    p.foreign
        .iter()
        .filter(|f| f.module == "goat")
        .map(|f| f.name.as_str())
        .collect()
}

#[test]
fn spawn_on_threads_calls_the_host_and_names_the_entry_a_thread_starts_at() {
    let src = "job = spawn(program() do 6 * 7 done);\nunwrap(job.receive())";
    let p = threaded(src, Tasks::Threads, Profile::Desktop);
    assert!(p.task_main.is_some());
    let calls = host_calls(&p);
    for name in [
        "task-new",
        "task-start",
        "task-wait",
        "task-ready",
        "task-drop",
    ] {
        assert!(calls.contains(&name), "{name} in {calls:?}");
    }
    let at_spawn = threaded(src, Tasks::AtSpawn, Profile::Desktop);
    assert!(at_spawn.task_main.is_none() && host_calls(&at_spawn).is_empty());
}

#[test]
fn channels_on_threads_lock_around_every_queue_change() {
    let src = "talk = channel();\ntalk.send(1);\ntalk.receive() + 1";
    let p = threaded(src, Tasks::Threads, Profile::Desktop);
    let calls = host_calls(&p);
    for name in [
        "channel-new",
        "channel-send",
        "channel-receive",
        "channel-poll",
        "channel-done",
        "channel-drop",
    ] {
        assert!(calls.contains(&name), "{name} in {calls:?}");
    }
    assert!(p.task_main.is_none(), "a channel alone starts no thread");
}

#[test]
fn the_embedded_profile_keeps_running_tasks_at_spawn() {
    let p = threaded(
        "unwrap(spawn(program() do 1 done).receive())",
        Tasks::Threads,
        Profile::Embedded,
    );
    assert!(p.task_main.is_none() && host_calls(&p).is_empty());
}
