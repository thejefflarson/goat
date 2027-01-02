//! A board registers the natives in `goat_board::TABLE`, so every host import a
//! compiled embedded module has must appear there with the module's own wasm
//! type. A mismatch leaves the import unlinked on the board, where the program
//! traps on its first call to it.

use goat::{HostInterface, Profile};
use goat_board::TABLE;
use goat_wamr::imports::function_imports;
use std::fs;
use std::path::Path;
use wasmparser::ValType;

/// The module's own types in the table's notation.
fn signature(params: &[ValType], result: Option<ValType>) -> String {
    let letter = |ty: &ValType| match ty {
        ValType::I32 => 'i',
        ValType::I64 => 'I',
        ValType::F32 => 'f',
        ValType::F64 => 'F',
        other => panic!("no signature letter for {other:?}"),
    };
    let params: String = params.iter().map(letter).collect();
    let result: String = result.iter().map(letter).collect();
    format!("({params}){result}")
}

/// Board modules are the ones a firmware backs; any other import (the turtle's
/// `scene`, say) belongs to a different host.
const BOARD_MODULES: [&str; 5] = ["goat", "gpio", "timer", "serial", "strip"];

/// Checks the imports of `src` built for a board; false if it has no embedded build.
fn check(label: &str, src: &str, host: goat::HostKind) -> bool {
    let Ok((wasm, _)) = goat::compile(
        src,
        goat::Target::Wasm(Profile::Embedded),
        &HostInterface::of(host),
    )
    .map(|c| (c.code, c.warnings)) else {
        return false;
    };
    for import in function_imports(&wasm).expect("imports read") {
        if !BOARD_MODULES.contains(&import.module.as_str()) {
            continue;
        }
        let want = signature(&import.params, import.result);
        let found = TABLE
            .iter()
            .find(|n| n.module() == import.module && n.name() == import.name);
        let Some(found) = found else {
            panic!(
                "{label}: the board has no {}.{}",
                import.module, import.name
            );
        };
        let mut have = String::new();
        found.signature(&mut have).unwrap();
        assert_eq!(
            have, want,
            "{label}: {}.{} is registered with the module's import type",
            import.module, import.name
        );
    }
    true
}

#[test]
fn every_example_links_against_the_board_table() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples");
    let mut checked = 0;
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|x| x == "goat") {
            let src = fs::read_to_string(&path).unwrap();
            if check(&path.display().to_string(), &src, goat::HostKind::Turtle) {
                checked += 1;
            }
        }
    }
    assert!(checked > 10, "found the examples");
}

#[test]
fn the_runtime_imports_a_program_always_has_are_in_the_table() {
    assert!(check(
        "print",
        "print(1); print(1.5); print(true); print(\"s\")",
        goat::HostKind::Turtle
    ));
    assert!(check(
        "millis",
        "now = foreign \"timer\" \"millis\" () -> Int\nprint(now())",
        goat::HostKind::Turtle
    ));
}

#[test]
fn the_table_is_grouped_by_module() {
    let mut seen: Vec<&str> = Vec::new();
    for native in &TABLE {
        if seen.last() != Some(&native.module()) {
            assert!(
                !seen.contains(&native.module()),
                "{:?} is split",
                native.module()
            );
            seen.push(native.module());
        }
    }
}

#[test]
fn board_numbers_print_as_goat_numbers_do() {
    struct Text(String);
    impl std::fmt::Write for Text {
        fn write_str(&mut self, s: &str) -> std::fmt::Result {
            self.0.push_str(s);
            Ok(())
        }
    }
    let values = [
        0.0,
        -0.0,
        1.0,
        -7.0,
        2.5,
        -2.5,
        0.1 + 0.2,
        1.0 / 3.0,
        -1.0 / 3.0,
        1e-4,
        5e-5,
        1.5e-10,
        123456789.123456,
        999999999999999.0,
        1e15,
        1.5e15,
        1e17,
        1e18,
        -1e18,
        123456789012345678.0,
        1.7976931348623157e308,
        5e-324,
        std::f64::consts::PI,
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
    ];
    for x in values {
        let mut board = Text(String::new());
        goat_abi::number::write_number(&mut board, x).unwrap();
        assert_eq!(board.0, goat::format_number(x), "{x:e}");
    }
}

fn run_for_board(src: &str) -> goat_wamr::Finished<goat_wamr::NoHost> {
    let wasm = goat::compile(
        src,
        goat::Target::Wasm(Profile::Embedded),
        &HostInterface::of(goat::HostKind::Turtle),
    )
    .expect("compiles for a board")
    .code;
    goat_wamr::run_to_end(&wasm, goat_wamr::NoHost).expect("runs")
}

#[test]
fn a_task_runs_at_spawn_on_a_board() {
    let finished = run_for_board(
        "talk = channel();\nspawn(program() do talk.send(7) done);\nprint(talk.receive())",
    );
    assert_eq!(finished.result.map_err(|s| s.message), Ok(0));
    assert_eq!(finished.printed, ["7"]);
}

#[test]
fn a_task_that_would_wait_traps_on_a_board_and_is_not_a_checker_error() {
    let finished = run_for_board("talk = channel();\ntalk.receive()");
    let message = finished.result.expect_err("traps").message;
    assert!(
        message.contains("tasks can't wait for messages on this device yet"),
        "{message}"
    );
}

#[test]
fn a_failed_task_stops_a_board() {
    let finished = run_for_board(
        &std::fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../firmware/esp32/tests/failed_task.goat"),
        )
        .expect("the program the board runs under QEMU"),
    );
    assert_eq!(finished.printed, Vec::<String>::new());
    let message = finished.result.expect_err("traps").message;
    assert_eq!(message, "a task failed");
}

#[test]
fn the_event_example_links_against_the_board_table() {
    let source = include_str!("../../examples/board/button_counter.goat");
    assert!(check("button_counter", source, goat::HostKind::Board));
}

#[test]
fn the_strip_example_links_against_the_board_table() {
    let source = include_str!("../../examples/board/rainbow.goat");
    assert!(check("rainbow", source, goat::HostKind::Turtle));
}
