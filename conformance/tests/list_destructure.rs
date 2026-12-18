//! `[a, b] = xs` and `program([a, b])` take apart any list. A length the
//! pattern doesn't fit stops the program at the pattern, with the same
//! message from the interpreter and from wasm.

use conformance::Runtime;
use goat_mir::interp::{self, InterpError};

use conformance::run;

fn interp_error(src: &str) -> InterpError {
    let checked = goat_testkit::turtle::check(src).expect("type-checks");
    let program = goat_mir::mono(&checked).expect("monomorphizes");
    assert_eq!(goat_mir::verify(&program), Ok(()), "{src}");
    interp::run(&program).expect_err("the program should trap")
}

fn wasm_error(runtime: Runtime, src: &str) -> String {
    conformance::trap_text(runtime, src)
}

fn assert_traps(runtime: Runtime, src: &str, message: &str) {
    assert_eq!(
        interp_error(src),
        InterpError::Trap(message.into()),
        "{src}"
    );
    assert_eq!(
        wasm_error(runtime, src),
        format!("trap: {message}"),
        "{src}"
    );
}

fn a_list_of_the_right_length_is_taken_apart(runtime: Runtime) {
    assert_eq!(run(runtime, "xs = [3, 4]\n[a, b] = xs\nprint(a * b)"), "12");
    assert_eq!(
        run(
            runtime,
            "xs = [1, 2, 3, 4]\n[first, ...rest] = xs\nprint(first);\nprint(rest)"
        ),
        "1\n[2, 3, 4]"
    );
    assert_eq!(run(runtime, "xs = [1]\n[a, ...r] = xs\nprint(r)"), "[]");
    assert_eq!(
        run(runtime, "xs = reverse([1, 2])\n[a, b] = xs\nprint(a)"),
        "2"
    );
}

fn a_list_parameter_pattern_is_taken_apart(runtime: Runtime) {
    assert_eq!(
        run(
            runtime,
            "f = program([x, y]) do x - y done\nprint(f([9, 4]))"
        ),
        "5"
    );
    assert_eq!(
        run(
            runtime,
            "f = program([x], [y, ...r]) do x + y done\nprint(f([1], [2, 3]))"
        ),
        "3"
    );
}

fn a_list_that_is_too_long_stops_the_program(runtime: Runtime) {
    assert_traps(
        runtime,
        "xs = [1, 2, 3]\n[a, b] = xs\nprint(a)",
        "this list has more than 2 items but the pattern takes 2",
    );
}

fn a_list_that_is_too_short_stops_the_program(runtime: Runtime) {
    assert_traps(
        runtime,
        "xs = [1]\n[a, b] = xs\nprint(a)",
        "this list has 1 item but the pattern takes 2",
    );
    assert_traps(
        runtime,
        "xs = [1, 2]\n[a, b, c, ...r] = xs\nprint(a)",
        "this list has 2 items but the pattern takes at least 3",
    );
}

fn an_empty_list_stops_the_program(runtime: Runtime) {
    assert_traps(
        runtime,
        "xs = keep([1], program(n) do n > 5 done)\n[a, b] = xs\nprint(a)",
        "this list is empty but the pattern takes 2",
    );
    assert_traps(
        runtime,
        "xs = keep([1], program(n) do n > 5 done)\n[a, ...r] = xs\nprint(a)",
        "this list is empty but the pattern takes at least 1",
    );
}

fn a_list_parameter_pattern_stops_the_program_on_a_wrong_length(runtime: Runtime) {
    assert_traps(
        runtime,
        "f = program([x, y]) do x done\nprint(f([1, 2, 3]))",
        "this list has more than 2 items but the pattern takes 2",
    );
    assert_traps(
        runtime,
        "f = program([x, y]) do x done\nprint(f([1]))",
        "this list has 1 item but the pattern takes 2",
    );
}

conformance::suite!(Wasmtime Native; a_list_of_the_right_length_is_taken_apart a_list_parameter_pattern_is_taken_apart a_list_that_is_too_long_stops_the_program a_list_that_is_too_short_stops_the_program an_empty_list_stops_the_program a_list_parameter_pattern_stops_the_program_on_a_wrong_length);
