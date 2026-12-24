//! A program whose last expression is a heap value computed from nested
//! `let`-bound calls (a record or list of generic calls) runs: the entry
//! prints that value after computing it, and the locals it binds there must
//! not collide with the ones the body already uses. Each program runs through
//! the interpreter and wasm, which must agree and leak nothing.

use conformance::Runtime;
use conformance::run;

fn a_final_record_calls_one_generic_at_two_types(runtime: Runtime) {
    assert_eq!(
        run(runtime, "{a: length([1]), b: length([\"a\"])}"),
        "{a: 1, b: 1}"
    );
    assert_eq!(
        run(runtime, "print({a: length([1]), b: length([\"a\"])}.b)"),
        "1"
    );
}

fn a_final_record_of_other_prelude_generics(runtime: Runtime) {
    assert_eq!(
        run(runtime, "{a: first([1]), b: first([\"a\"])}"),
        "{a: Some(1), b: Some(\"a\")}"
    );
    assert_eq!(
        run(runtime, "{a: reverse([1, 2]), b: reverse([\"a\"])}"),
        "{a: [2, 1], b: [\"a\"]}"
    );
    let each = "{a: change_each([1], program(x) do x + 1 done), \
                 b: change_each([\"a\"], program(s) do s done)}";
    assert_eq!(run(runtime, each), "{a: [2], b: [\"a\"]}");
}

fn a_final_nested_record_calls_generics(runtime: Runtime) {
    let nested = "{a: {b: length([1]), c: length([\"a\"])}, d: reverse([1, 2])}";
    assert_eq!(run(runtime, nested), "{a: {b: 1, c: 1}, d: [2, 1]}");
}

fn a_final_list_calls_generics(runtime: Runtime) {
    assert_eq!(run(runtime, "[length([1]), length([\"a\"])]"), "[1, 1]");
    assert_eq!(run(runtime, "reverse([1, 2, 3])"), "[3, 2, 1]");
}

conformance::suite!(Wasmtime Native; a_final_record_calls_one_generic_at_two_types a_final_record_of_other_prelude_generics a_final_nested_record_calls_generics a_final_list_calls_generics);
