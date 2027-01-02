//! The vocabulary a program is written in is read from the names it uses.

use goat::{GoatError, HostKind};
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

fn detect(source: &str) -> Result<HostKind, GoatError> {
    goat::hosts::detect::detect(source)
        .host()
        .map(HostKind::from)
}

fn goat(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_goat"))
        .args(args)
        .output()
        .expect("run goat")
}

fn example(name: &str) -> String {
    fs::read_to_string(Path::new("../examples").join(name)).unwrap()
}

const BOTH: &str =
    "forward(10)\nupdate = program(m, e) do match e do Frame(d) then m else m done done\n";

fn run_file(name: &str, source: &str, flags: &[&str]) -> Output {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join(name);
    fs::write(&path, source).unwrap();
    goat(&[&["run", path.to_str().unwrap()], flags].concat())
}

#[test]
fn the_canvas_examples_are_canvas_programs() {
    for name in ["bounce", "catch", "sky"] {
        let source = example(&format!("canvas/{name}.goat"));
        assert_eq!(detect(&source), Ok(HostKind::Canvas), "{name}");
    }
}

#[test]
fn turtle_events_and_calls_make_a_turtle_program() {
    assert_eq!(detect(&example("interactive.goat")), Ok(HostKind::Turtle));
    assert_eq!(detect(&example("spiral.goat")), Ok(HostKind::Turtle));
}

#[test]
fn a_program_naming_neither_vocabulary_is_a_turtle_program() {
    assert_eq!(detect("print(1 + 2)\n"), Ok(HostKind::Turtle));
}

#[test]
fn names_in_strings_and_comments_and_a_programs_own_bindings_do_not_count() {
    let source = "# Frame\nforward = program(n) do n done\nprint(\"Frame\")\nforward(1)\n";
    assert_eq!(detect(source), Ok(HostKind::Turtle));
    let own_tag = "tag Shape = Frame | Dot\nprint(1)\n";
    assert_eq!(detect(own_tag), Ok(HostKind::Turtle));
}

const CANVAS_UPDATE: &str =
    "update = program(m, e) do match e do Frame(d) then m else m done done\n";

#[test]
fn a_name_the_program_binds_is_not_a_hosts_wherever_it_is_bound() {
    for source in [
        "Dot = 5;\nforward(Dot)",
        "dot = 5;\nforward(dot)",
        "f = program() do forward(Dot) done\nDot = 5;\nf()",
        "f = program(Dot) do forward(Dot) done\nf(1)",
        "f = program({Dot}) do forward(Dot) done\nf({Dot: 1})",
        "{Label, ...Segment} = {Label: 1, b: 2}; forward(Label); print(Segment)",
        "[Dot, ...Segment] = [1, 2]; forward(Dot); print(Segment)",
        "for Dot from 1 to 3 do forward(Dot) done",
        "for Label in [1, 2] do forward(Label) done",
        "match [1] do [Dot, ...Label] then forward(Dot); print(Label) else forward(1) done",
        "tag Box = Boxed(Number)\nmatch Boxed(1) do Boxed(Dot) then forward(Dot) done",
        "tag Dot\nforward(1); print(Dot)",
        "tag Frame\nforward(1); match Frame do Frame then 1 done",
        "tag Label = Nil | Cons(_, Label)\nforward(1); print(Cons(1, Nil))",
    ] {
        assert_eq!(detect(source), Ok(HostKind::Turtle), "{source}");
    }
}

#[test]
fn a_records_labels_and_fields_are_not_a_hosts_names() {
    for source in [
        "r = {Label: 1};\nforward(r.Label)",
        "r = {label: 1};\nforward(r.label)",
        "f = program(r) do forward(r::Label(1)) done\nprint(f)",
        "tag Box = Boxed({Dot: Number})\nforward(1); print(Boxed({Dot: 1}))",
    ] {
        assert_eq!(detect(source), Ok(HostKind::Turtle), "{source}");
    }
}

#[test]
fn a_programs_own_forward_leaves_the_canvas_to_be_detected() {
    let source = format!("forward = program(n) do n done\nx = forward(1);\n{CANVAS_UPDATE}");
    assert_eq!(detect(&source), Ok(HostKind::Canvas));
}

#[test]
fn a_hosts_tag_stays_its_own_beside_a_binding_of_the_same_name() {
    let source = format!("Frame = 1;\n{CANVAS_UPDATE}");
    assert_eq!(detect(&source), Ok(HostKind::Canvas));
}

#[test]
fn a_program_that_does_not_parse_is_read_from_its_tokens() {
    let error = detect("Dot = 5;\nforward(Dot").unwrap_err();
    assert!(
        error.message.contains("`forward`") && error.message.contains("`Dot`"),
        "{}",
        error.message
    );
}

#[test]
fn goat_runs_a_program_with_its_own_names_without_a_flag() {
    for source in [
        "Dot = 5;\nforward(Dot)\n",
        "r = {Label: 1};\nforward(r.Label)\n",
    ] {
        let out = run_file("own.goat", source, &[]);
        assert!(
            out.status.success(),
            "{source}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn a_program_naming_both_is_an_error_at_the_first_name_of_each() {
    let source = "forward(10)\nupdate = program(m, e) do match e do Tick(d) then m Frame(d) then m else m done done\n";
    let error = detect(source).unwrap_err();
    assert_eq!(&source[error.span.start..error.span.end], "forward");
    assert!(
        error.message.contains("`forward`, `Tick`"),
        "{}",
        error.message
    );
    assert!(error.message.contains("`Frame`"), "{}", error.message);
    assert!(error.message.contains("--turtle or --canvas"));
    let label = &error.labels[0];
    assert_eq!(&source[label.span.start..label.span.end], "Frame");
}

#[test]
fn goat_run_draws_a_canvas_program_without_a_flag() {
    let dir = tempfile::tempdir().unwrap();
    let svg = dir.path().join("sky.svg");
    let out = goat(&[
        "run",
        "../examples/canvas/sky.goat",
        "-o",
        svg.to_str().unwrap(),
    ]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "");
    assert!(String::from_utf8_lossy(&out.stderr).contains("goat: ran 60 frames\n"));
    let svg = fs::read_to_string(svg).unwrap();
    assert!(
        svg.contains("<circle") && svg.contains("fill=\"gold\""),
        "{svg}"
    );
}

#[test]
fn goat_run_reports_the_ambiguity_with_spans() {
    let out = run_file("both.goat", BOTH, &[]);
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("1:1:") && stderr.contains("`forward`"),
        "{stderr}"
    );
    assert!(
        stderr.contains("2:") && stderr.contains("`Frame`"),
        "{stderr}"
    );
    assert!(stderr.contains("--turtle or --canvas"), "{stderr}");
}

#[test]
fn the_flags_override_the_detection() {
    let canvas = example("canvas/sky.goat");
    let forced = run_file("sky.goat", &canvas, &["--turtle"]);
    assert!(!forced.status.success());
    let stderr = String::from_utf8_lossy(&forced.stderr);
    assert!(stderr.contains("error(s)"), "{stderr}");

    let both = run_file("both.goat", BOTH, &["--turtle"]);
    assert!(!String::from_utf8_lossy(&both.stderr).contains("--turtle or --canvas"));
}

#[test]
fn asking_for_both_flags_is_an_error() {
    let out = run_file("p.goat", "print(1)\n", &["--turtle", "--canvas"]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("conflict"));
}
