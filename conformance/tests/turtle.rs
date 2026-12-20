//! The headless turtle: a program's turtle calls drive the interpreter and
//! wasmtime to the same command log, and that log renders to the committed
//! golden SVG. Run with `GOAT_BLESS=1` to rewrite the goldens.

use conformance::Runtime;
use conformance::interpret_hosted;
use goat_cli::turtle::{Command, TurtleHost, to_svg};
use std::{env, fs};

const SQUARE: &str = "\
color(\"red\");
repeat 4 times do forward(100); right(90) done
";

/// Run `src` on the interpreter and on wasm against a fresh `TurtleHost` each,
/// assert the two drew the same thing without leaking, and return the drawing.
fn draw(runtime: Runtime, src: &str) -> TurtleHost {
    let mut oracle = TurtleHost::default();
    let (printed, live) = interpret_hosted(goat::hosts::turtle::PRELUDE, src, &mut oracle);
    assert_eq!(live, 0, "interpreter leaked allocations for: {src}");
    let wasm = goat::compile(
        src,
        goat::Target::Wasm(goat::Profile::Desktop),
        &goat::HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .expect("program compiles");
    let (run, compiled) =
        conformance::execute_with_host(runtime, &wasm, TurtleHost::default()).expect("wasm runs");
    assert_eq!(run.live_allocs, 0, "wasm leaked allocations for: {src}");
    assert_eq!(run.printed, printed, "wasm printed differently: {src}");
    assert_eq!(compiled, oracle, "turtle commands differ for: {src}");
    assert_eq!(to_svg(&compiled), to_svg(&oracle));
    oracle
}

fn assert_golden(name: &str, svg: &str) {
    let path = format!("{}/tests/golden/{name}", env!("CARGO_MANIFEST_DIR"));
    if env::var_os("GOAT_BLESS").is_some() {
        fs::write(&path, svg).unwrap();
    }
    let expected = fs::read_to_string(&path).expect("golden file exists");
    assert_eq!(svg, expected, "{name} differs from its golden");
}

fn example(file: &str) -> String {
    let path = format!("{}/../examples/{file}", env!("CARGO_MANIFEST_DIR"));
    fs::read_to_string(path).unwrap()
}

fn a_square_has_the_same_commands_on_both_backends(runtime: Runtime) {
    let turtle = draw(runtime, SQUARE);
    let mut expected = vec![Command::Color("red".into())];
    for _ in 0..4 {
        expected.extend([Command::Forward(100.0), Command::Right(90.0)]);
    }
    assert_eq!(turtle.commands, expected);
}

fn a_square_renders_to_its_golden(runtime: Runtime) {
    assert_golden("square.svg", &to_svg(&draw(runtime, SQUARE)));
}

fn the_spiral_example_renders_to_its_golden(runtime: Runtime) {
    assert_golden(
        "spiral.svg",
        &to_svg(&draw(runtime, &example("spiral.goat"))),
    );
}

fn the_circle_example_renders_to_its_golden(runtime: Runtime) {
    assert_golden(
        "circle.svg",
        &to_svg(&draw(runtime, &example("circle.goat"))),
    );
}

fn every_command_reaches_the_host_in_order(runtime: Runtime) {
    let src = "color(\"#ff8800\"); forward(1); back(2); left(3); right(4); pen_up(); \
               pen_down(); pen_up()";
    assert_eq!(
        draw(runtime, src).commands,
        [
            Command::Color("#ff8800".into()),
            Command::Forward(1.0),
            Command::Back(2.0),
            Command::Left(3.0),
            Command::Right(4.0),
            Command::PenUp,
            Command::PenDown,
            Command::PenUp,
        ]
    );
}

fn turtle_commands_are_values_and_work_inside_functions(runtime: Runtime) {
    let src = "side = program(n) do forward(n); left(120) done\n\
               step = left\nrepeat 3 times do side(10) done;\nstep(5)";
    let turtle = draw(runtime, src);
    assert_eq!(turtle.commands.len(), 7);
    assert_eq!(turtle.commands[6], Command::Left(5.0));
}

#[test]
fn printing_works_alongside_the_turtle() {
    let (printed, _) = interpret_hosted(
        goat::hosts::turtle::PRELUDE,
        "print(1); forward(2); print(3)",
        &mut TurtleHost::default(),
    );
    assert_eq!(printed, ["1", "3"]);
}

fn a_bad_color_stops_the_program(runtime: Runtime) {
    let wasm = goat::compile(
        "color(\"not a color\")",
        goat::Target::Wasm(goat::Profile::Desktop),
        &goat::HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .expect("compiles");
    let err = conformance::execute_with_host(runtime, &wasm, TurtleHost::default()).err();
    assert!(err.expect("traps").contains("color wants a name"));
}

conformance::suite!(Wasmtime Wamr Native; a_square_has_the_same_commands_on_both_backends a_square_renders_to_its_golden the_spiral_example_renders_to_its_golden the_circle_example_renders_to_its_golden every_command_reaches_the_host_in_order turtle_commands_are_values_and_work_inside_functions a_bad_color_stops_the_program);
