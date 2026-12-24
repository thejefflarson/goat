//! What the checker says about a task's `Result` (ADR 0050) where something else is needed, and
//! about a pattern inside a pattern.

use goat_testkit::turtle::check;

const JOB: &str = "job = spawn(program() do 1 done)\n";

/// Each error of `body`, with the text it underlines.
fn said(body: &str) -> Vec<(String, String)> {
    let source = format!("{JOB}{body}");
    check(&source)
        .err()
        .unwrap_or_default()
        .into_iter()
        .map(|e| (source[e.span.start..e.span.end].to_string(), e.message))
        .collect()
}

fn assert_says(body: &str, underlined: &str, message: &str) {
    assert_eq!(
        said(body),
        [(underlined.to_string(), message.to_string())],
        "{body}"
    );
}

fn received(not: &str) -> String {
    format!(
        "The task may have failed, so `job.receive()` answers `Ok(…)` or `Err(why)`, not {not}. \
         Write `unwrap(job.receive())` to stop the program if it failed, or `match` it."
    )
}

const TRIED: &str = "The task may not be done, or may have failed, so `job.try_receive()` answers \
                     `None`, `Some(Ok(…))` or `Some(Err(why))`. `match` it to find out which.";

#[test]
fn a_jobs_answer_used_as_a_value_says_it_may_have_failed() {
    for (body, not) in [
        ("print(job.receive() + 1)", "a number"),
        ("print(1 - job.receive())", "a number"),
        (
            "double = program(n) do n * 2 done;\nprint(double(job.receive()))",
            "a number",
        ),
        ("print(job.receive().x)", "a record"),
        ("if job.receive() then 1 else 2 done", "a Bool"),
    ] {
        assert_says(body, "job.receive()", &received(not));
    }
}

#[test]
fn trying_a_job_used_as_a_value_says_it_may_not_be_done() {
    for body in [
        "print(job.try_receive() + 1)",
        "double = program(n) do n * 2 done;\nprint(double(job.try_receive()))",
    ] {
        assert_says(body, "job.try_receive()", TRIED);
    }
}

#[test]
fn a_channels_messages_are_not_blamed_on_a_task() {
    let body = "talk = channel();\ntalk.send(1);\nprint(talk.try_receive() + 1)";
    let [(_, message)] = &said(body)[..] else {
        panic!("one error");
    };
    assert!(
        message.starts_with("There may be no message yet"),
        "{message}"
    );
}

#[test]
fn a_dropped_job_answer_is_refused() {
    assert_says(
        "job.receive();\n1",
        "job.receive()",
        "`job.receive()` can fail, and nothing checks whether it did. `match` it, or write \
         `unwrap(job.receive())` to stop the program if it failed. To ignore it on purpose, give \
         it a name: `ignored = job.receive()`.",
    );
    assert!(said("ignored = job.receive();\n1").is_empty());
}

#[test]
fn a_pattern_inside_a_pattern_says_to_match_twice() {
    for (body, underlined, tag) in [
        (
            "match job.try_receive() do\n  Some(Ok(x)) then x\n  None then 0\ndone",
            "Some(Ok(x))",
            "Some",
        ),
        (
            "match job.receive() do\n  Ok(Some (x)) then x\n  Err(why) then 0\ndone",
            "Ok(Some (x))",
            "Ok",
        ),
    ] {
        assert_says(
            body,
            underlined,
            &format!(
                "An arm opens one tag at a time. Write `{tag}(answer) then`, and `match answer` \
                 inside it."
            ),
        );
    }
}

#[test]
fn a_call_in_a_condition_is_not_taken_for_a_pattern() {
    let body = "f = program(a) do if a(f(1) 2) then 1 else 2 done done";
    let [(_, message)] = &said(body)[..] else {
        panic!("one error");
    };
    assert!(message.starts_with("parse error"), "{message}");
}
