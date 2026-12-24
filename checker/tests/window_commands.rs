//! A window program (ADR 0015) may not name a turtle command, wherever it names it.

use goat_testkit::turtle::PRELUDE;
use goat_testkit::{accepted, errors_of};

const INIT: &str = "init = {n: 1}\n";

const UPDATE: &str = "update = program(m, e) do
  match e do
    Tick(dt) then {n: m.n + 1}
    else m
  done
done
";

const DRAW: &str =
    "draw = program(m) do [Line({x1: 0, y1: 0, x2: 5, y2: 5, color: \"black\"})] done\n";

fn message(name: &str) -> String {
    format!(
        "`{name}` is a turtle command, and a window program (one with `init`, `update` and \
         `draw`) has no turtle. Return shapes such as `Line` from `draw` instead."
    )
}

/// Each error's source text, having checked that each says the right thing about it.
fn refused(source: &str) -> Vec<String> {
    errors_of(PRELUDE, source)
        .into_iter()
        .map(|error| {
            let name = source[error.span.start..error.span.end].to_string();
            assert_eq!(error.message, message(&name), "{source}");
            name
        })
        .collect()
}

fn window(before: &str) -> String {
    format!("{before}{INIT}{UPDATE}{DRAW}")
}

#[test]
fn every_command_is_refused() {
    for call in [
        "forward(1)",
        "back(1)",
        "left(1)",
        "right(1)",
        "pen_up()",
        "pen_down()",
        "color(\"red\")",
    ] {
        let name = call.split('(').next().unwrap();
        assert_eq!(refused(&window(&format!("{call};\n"))), [name], "{call}");
    }
}

#[test]
fn a_command_is_refused_in_each_of_the_three_functions() {
    let init = format!("init = {{n: if true then forward(1); 1 else 2 done}}\n{UPDATE}{DRAW}");
    let update = format!(
        "{INIT}{}{DRAW}",
        UPDATE.replace("{n: m.n + 1}", "forward(1); {n: m.n + 1}")
    );
    let draw = format!("{INIT}{UPDATE}{}", DRAW.replace("do [", "do forward(1); ["));
    for source in [init, update, draw] {
        assert_eq!(refused(&source), ["forward"], "{source}");
    }
}

#[test]
fn a_command_in_a_function_is_refused_whether_or_not_anything_calls_it() {
    let square = "square = program() do repeat 4 times do forward(10); right(90) done done\n";
    assert_eq!(refused(&window(square)), ["forward", "right"]);
    let called = format!(
        "{square}{INIT}{UPDATE}{}",
        DRAW.replace("do [", "do square(); [")
    );
    assert_eq!(refused(&called), ["forward", "right"]);
}

#[test]
fn a_command_passed_as_a_value_is_refused() {
    for before in [
        "go = forward\n",
        "steps = {walk: forward}\n",
        "apply = program(f) do f(1) done\napply(forward);\n",
    ] {
        assert_eq!(refused(&window(before)), ["forward"], "{before}");
    }
}

#[test]
fn the_order_of_statements_does_not_change_the_verdict() {
    let helper = "step = program() do forward(1) done\n";
    for source in [
        format!("{helper}{INIT}{UPDATE}{DRAW}"),
        format!("{DRAW}{helper}{UPDATE}{INIT}"),
        format!("{INIT}{UPDATE}{DRAW}{helper}"),
        format!("{INIT}{UPDATE}{DRAW}forward(1)"),
    ] {
        assert_eq!(refused(&source), ["forward"], "{source}");
    }
}

#[test]
fn a_window_programs_own_forward_is_its_own() {
    let own = "forward = program(n) do n + 1 done\nstep = forward(1)\n";
    assert!(accepted(PRELUDE, &window(own)).interactive.is_some());
}

#[test]
fn print_math_strings_and_a_programs_foreign_functions_stay() {
    let before = "beep = foreign \"speaker\" \"beep\" (Number) -> Unit
print(\"hello\");
beep(sqrt(4));
words = join_text(\"a\", \"b\")\n";
    assert!(accepted(PRELUDE, &window(before)).interactive.is_some());
}

#[test]
fn a_program_that_runs_once_keeps_its_turtle() {
    let source = "go = forward\ngo(1);\nsquare = program() do right(90) done\nsquare()";
    assert!(accepted(PRELUDE, source).interactive.is_none());
    let two_of_three = format!("forward(1);\n{INIT}{DRAW}");
    assert!(accepted(PRELUDE, &two_of_three).interactive.is_none());
}
