//! What waiting for a later statement before a `Float` parameter makes a variable a `Float`
//! leaves as it was (ADR 0012). `mir/tests/float_argument_order.rs` holds what it accepts.

use goat_testkit::exact_type_or_error;
use goat_testkit::turtle::{PRELUDE, check};

const WHOLE_X: &str = "a = unwrap_or(item([1, 2], x), 0)";

fn both_orders(first: &str, second: &str) -> [String; 2] {
    [(first, second), (second, first)]
        .map(|(a, b)| format!("f = program(x) do\n{a}\n{b}\na + b\ndone\n"))
}

#[test]
fn a_parameter_nothing_needs_whole_is_still_a_float() {
    for source in [
        "f = program(x) do sqrt(x) done\nf",
        "f = program(x) do g = program() do sqrt(x) done\n g() done\nf",
    ] {
        assert_eq!(
            exact_type_or_error(PRELUDE, source).as_deref(),
            Ok("(Float) -> Float"),
            "{source}"
        );
    }
}

#[test]
fn a_fraction_passed_where_a_whole_number_is_needed_is_refused_in_either_order() {
    for function in both_orders("b = sqrt(x)", WHOLE_X) {
        let source = format!("{function}f(1.5)");
        exact_type_or_error(PRELUDE, &source).expect_err(&source);
    }
}

#[test]
fn an_unrelated_mistake_is_the_only_error_in_either_order() {
    for function in both_orders("b = sqrt(x)", WHOLE_X) {
        let source = format!("{function}g = 1 + true\nf(1)");
        let errors = check(&source).map(|_| ()).expect_err(&source);
        let [error] = errors.as_slice() else {
            panic!("{source}: {errors:?}");
        };
        assert_eq!(
            &source[error.span.start..error.span.end],
            "true",
            "{source}"
        );
    }
}

/// Only `/` has to wait for this program to check, so its calls must not: waiting at
/// `sqrt` as well would leave `y` a `Float`.
#[test]
fn a_program_that_checks_once_its_divisions_wait_keeps_its_types() {
    let source = "f = program(x, y) do\n\
                  a = x / 2\n\
                  b = unwrap_or(item([1, 2], x), 0)\n\
                  c = sqrt(if true then x else y done)\n\
                  a + b + c\n\
                  done\nf";
    assert_eq!(
        exact_type_or_error(PRELUDE, source).as_deref(),
        Ok("(Int, Int) -> Float")
    );
}
