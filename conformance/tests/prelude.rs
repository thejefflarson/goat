//! Programs run the same with a prelude wrapped around them, and prelude
//! definitions run through the interpreter and wasm alike.

use conformance::Runtime;
use std::fs;

use conformance::{run, run_with_prelude};

/// The built-in prelude, which has `print`, and some definitions of its own.
fn prelude() -> String {
    format!(
        "tag Wrapped(_)\n{}\ndouble = program(n) do n * 2 done\n\
         apply = program(f, x) do f(x) done\n\
         fib = program(n) do if n < 2 then n else fib(n - 1) + fib(n - 2) done done\n\
         sum_to = program(n, acc) do if n < 1 then acc else sum_to(n - 1, acc + n) done done\n\
         pair = program(a, b) do {{first: a, second: b}} done\n\
         wrap = program(x) do Wrapped(x) done\n",
        goat::hosts::turtle::PRELUDE
    )
}

fn prelude_definitions_run(runtime: Runtime) {
    assert_eq!(run_with_prelude(runtime, &prelude(), "double(21)"), "42");
    assert_eq!(
        run_with_prelude(runtime, &prelude(), "apply(double, 4)"),
        "8"
    );
    assert_eq!(run_with_prelude(runtime, &prelude(), "fib(10)"), "55");
    assert_eq!(
        run_with_prelude(runtime, &prelude(), "sum_to(1000000, 0)"),
        "500000500000"
    );
    assert_eq!(
        run_with_prelude(runtime, &prelude(), "pair(1, true).second"),
        "true"
    );
    let src = "match wrap(3) do Wrapped(n) then n + 1 done";
    assert_eq!(run_with_prelude(runtime, &prelude(), src), "4");
}

fn a_user_definition_shadows_a_prelude_one(runtime: Runtime) {
    let src = "double = program(n) do n * 3 done  double(5)";
    assert_eq!(run_with_prelude(runtime, &prelude(), src), "15");
}

fn every_example_behaves_the_same_with_a_prelude_around_it(runtime: Runtime) {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../examples");
    let mut seen = 0;
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let uses_built_in_prelude = [
            "stdlib.goat",
            "spiral.goat",
            "circle.goat",
            "whole_numbers.goat",
            "vowels.goat",
            "letters.goat",
            "building_text.goat",
            "ordering.goat",
            "dict.goat",
            "widening.goat",
        ]
        .iter()
        .any(|name| path.ends_with(name));
        let driven_by_a_host = [
            "interactive.goat",
            "arrow_draw.goat",
            "shapes.goat",
            "blink.goat",
            "blink_feather.goat",
            "foreign_types.goat",
        ]
        .iter()
        .any(|name| path.ends_with(name));
        if path.extension().is_some_and(|e| e == "goat")
            && !uses_built_in_prelude
            && !driven_by_a_host
        {
            let source = fs::read_to_string(&path).unwrap();
            let src = conformance::failures::without_failures(&source);
            assert_eq!(
                run_with_prelude(runtime, &prelude(), src),
                run(runtime, src),
                "{}",
                path.display()
            );
            seen += 1;
        }
    }
    assert!(seen >= 8, "found only {seen} examples");
}

fn the_built_in_prelude_is_transparent(runtime: Runtime) {
    assert_eq!(
        run(runtime, "1 + 2"),
        run_with_prelude(runtime, "", "1 + 2")
    );
}

conformance::suite!(Wasmtime Wamr Native; prelude_definitions_run a_user_definition_shadows_a_prelude_one every_example_behaves_the_same_with_a_prelude_around_it the_built_in_prelude_is_transparent);
