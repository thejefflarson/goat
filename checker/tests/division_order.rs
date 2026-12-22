//! `/` is decided like `+`: after its operands' types settle, so the order the
//! operands are met in cannot change whether a program types (ADR 0012).

use goat_checker::export::certify;
use goat_testkit::exact_type_or_error;
use goat_testkit::turtle::{PRELUDE, check};

#[test]
fn a_function_dividing_open_operands_takes_a_record_in_either_statement_order() {
    let record = "{x: Float}";
    for source in [
        "(program(a) do a / a done)({x: 1.0})",
        "f = program(a) do a / a done\nf({x: 1.0})",
        "{x: 1.0} / {x: 3.0}",
        "a = {x: 1.0}\nf = program(b) do b / b done\nf(a)",
        "f = program(a, b) do a / b done\nf({x: 1.0}, {x: 2.0})",
    ] {
        assert_eq!(
            exact_type_or_error(PRELUDE, source).as_deref(),
            Ok(record),
            "{source}"
        );
    }
}

#[test]
fn a_function_dividing_open_operands_takes_a_float() {
    for source in [
        "(program(a) do a / a done)(2.0)",
        "f = program(a) do a / a done\nf(2.0)",
        "f = program(a, b) do a / b done\nf(1.0, 2.0)",
    ] {
        assert_eq!(
            exact_type_or_error(PRELUDE, source).as_deref(),
            Ok("Float"),
            "{source}"
        );
    }
}

#[test]
fn one_function_divides_floats_and_records() {
    let source = "f = program(a) do a / a done\n{p: f(2.0), q: f({x: 1.0})}";
    assert_eq!(
        exact_type_or_error(PRELUDE, source).as_deref(),
        Ok("{p: Float, q: {x: Float}}")
    );
}

#[test]
fn a_numeral_in_a_quotient_record_is_a_float() {
    for source in ["{x: 9} / {x: 3}", "f = program(a) do a / a done\nf({x: 1})"] {
        assert_eq!(
            exact_type_or_error(PRELUDE, source).as_deref(),
            Ok("{x: Float}"),
            "{source}"
        );
    }
}

#[test]
fn a_function_dividing_open_operands_is_polymorphic_in_the_quotient_type() {
    let shown = exact_type_or_error(PRELUDE, "program(a) do a / a done").expect("checks");
    let var = shown
        .strip_prefix("(")
        .and_then(|s| s.split_once(") -> "))
        .expect("a one-argument function");
    assert!(var.0.starts_with('t') && var.0 == var.1, "{shown}");
}

#[test]
fn a_quotient_of_a_record_and_a_number_is_refused_in_either_order() {
    for source in [
        "{x: 1.0} / 2.0",
        "2.0 / {x: 2.0}",
        "f = program(a) do a / 1.0 done\nf({x: 1.0})",
        "f = program(a) do 1.0 / a done\nf({x: 1.0})",
    ] {
        let error = exact_type_or_error(PRELUDE, source).expect_err(source);
        assert!(error.contains("expected"), "{source}: {error}");
    }
}

#[test]
fn a_parameter_divided_by_a_numeral_is_a_float() {
    for source in [
        "f = program(x) do y = x / 2\n x done\nf(3)",
        "f = program(x) do y = 2 / x\n x done\nf(3)",
        "f = program(x) do y = x / 2.0\n x done\nf(3)",
        "v1 = program(v2) do v3 = ((v2) / (214))\n0 + (if false then v2 else v2 done) done\nv4 = program(v5, v6) do v5 done\n0 + (v1(230))",
    ] {
        assert_eq!(
            exact_type_or_error(PRELUDE, source).as_deref(),
            Ok("Float"),
            "{source}"
        );
    }
}

#[test]
fn an_int_field_is_refused_where_a_quotient_type_is_needed() {
    assert_eq!(
        exact_type_or_error(PRELUDE, "{x: round(2.5)} / {x: round(1.5)}").unwrap_err(),
        "type mismatch: expected `Float`, found `Int`"
    );
    assert_eq!(
        exact_type_or_error(PRELUDE, "f = program(a) do a / a done\nf({x: round(2.5)})")
            .unwrap_err(),
        "type mismatch: `/` needs a number that can have a fraction, but this one also has to be a \
         whole number. Multiply a whole number by `1.0` before you divide it, or use `round`, \
         `floor` or `truncate` where a whole number is needed"
    );
}

/// Whether the certificate checks. It does not where an operand of `/` is a parameter nothing
/// else uses and its function is generalized over it: the exporter does not convert the other
/// operand beside a variable. An inner function is generalized over it only when the division
/// comes after what makes the other operand an `Int`.
#[derive(Clone, Copy, PartialEq)]
enum Certificate {
    Checks,
    Fails,
    ChecksDivisionFirst,
}
use Certificate::{Checks, ChecksDivisionFirst, Fails};

fn assert_both_orders(
    params: &str,
    first: &str,
    second: &str,
    result: &str,
    shown: &str,
    certificate: Certificate,
) {
    for (division_first, a, b) in [(true, first, second), (false, second, first)] {
        let source = format!("f = program({params}) do\n{a}\n{b}\n{result}\ndone\nf");
        let checked = check(&source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        let certifies =
            certificate == Checks || certificate == ChecksDivisionFirst && division_first;
        assert_eq!(certify(&checked).is_ok(), certifies, "{source}");
        assert_eq!(
            exact_type_or_error(PRELUDE, &source).as_deref(),
            Ok(shown),
            "{source}"
        );
    }
}

const WHOLE_X: &str = "a = item([1, 2], x)";

#[test]
fn a_whole_number_is_divided_in_either_statement_order() {
    for (division, certificate) in [
        ("b = x / 2", Checks),
        ("b = 2 / x", Checks),
        ("x / 2;\nb = 1.5", Checks),
        ("b = x / x", Checks),
        ("g = program() do x / 2 done\nb = g()", Checks),
        ("g = program() do x / x done\nb = g()", Checks),
        (
            "g = program(y) do y / x done\nb = g(2.0)",
            ChecksDivisionFirst,
        ),
        (
            "g = program(y) do x / y done\nb = g(2)",
            ChecksDivisionFirst,
        ),
        (
            "h = program(n) do n / x done\nb = h(x)",
            ChecksDivisionFirst,
        ),
        ("n = x\nb = n / 2", Checks),
    ] {
        assert_both_orders(
            "x",
            division,
            WHOLE_X,
            "a + b",
            "(Int) -> Float",
            certificate,
        );
    }
}

#[test]
fn either_open_operand_of_a_division_may_be_a_whole_number() {
    for (whole, shown, certificate) in [
        (WHOLE_X, "(Int, Float) -> Float", Fails),
        (
            "a = item([1, 2], x) + item([1], y)",
            "(Int, Int) -> Float",
            Checks,
        ),
    ] {
        assert_both_orders("x, y", "b = x / y", whole, "a + b", shown, certificate);
    }
}

/// The two orders are not asserted to have one type: with the division first, the sum is
/// typed `Int` by a defect in how widening flows meet a `Float`-only variable.
#[test]
fn the_divisor_of_an_open_division_may_be_a_whole_number() {
    let (division, whole) = ("b = x / y", "a = item([1, 2], y)");
    for (first, second) in [(division, whole), (whole, division)] {
        let source = format!("f = program(x, y) do\n{first}\n{second}\na + b\ndone\nf");
        let shown = exact_type_or_error(PRELUDE, &source).expect(&source);
        assert!(shown.starts_with("(Float, Int) -> "), "{source}: {shown}");
    }
}

#[test]
fn chained_and_shared_divisions_take_a_whole_number_in_either_order() {
    assert_both_orders(
        "x, y, z",
        "b = x / y / z",
        "a = item([1, 2], x) + item([1], z)",
        "a + b",
        "(Int, Float, Int) -> Float",
        Fails,
    );
    assert_both_orders(
        "x, y, z",
        "b = x / y\nc = y / z",
        WHOLE_X,
        "a + b + c",
        "(Int, Float, Float) -> Float",
        Fails,
    );
}

#[test]
fn a_quotient_used_as_a_number_leaves_its_operands_free_to_be_whole() {
    assert_both_orders(
        "x, y",
        "b = x / y\nc = b + 1",
        WHOLE_X,
        "a + c",
        "(Int, Float) -> Float",
        Fails,
    );
}

#[test]
fn an_inner_binding_leaves_another_functions_division_undecided() {
    let halve = "program(x) do x / 2 done";
    let take = "program(y) do k = 1\n item([1, 2], y) * 1.5 + k done";
    for (first, second) in [(halve, take), (take, halve)] {
        let source = format!("fs = [{first}, {second}]\n1");
        assert_eq!(
            exact_type_or_error(PRELUDE, &source).as_deref(),
            Ok("Int"),
            "{source}"
        );
    }
}

#[test]
fn a_record_divided_by_a_record_is_typed_alike_in_either_order() {
    for (params, other, shown) in [
        ("x", "a = [x, {p: 1.0}]", "({p: Float}) -> {p: Float}"),
        ("x", "a = [x, {p: 1}]", "({p: Float}) -> {p: Float}"),
    ] {
        assert_both_orders(params, "b = x / x", other, "b", shown, Checks);
    }
    for other in ["a = [x, {p: 1.0}]", "a = [y, {p: 1}]"] {
        assert_both_orders(
            "x, y",
            "b = x / y",
            other,
            "b",
            "({p: Float}, {p: Float}) -> {p: Float}",
            Checks,
        );
    }
}

#[test]
fn a_quotient_is_not_a_whole_number_in_either_order() {
    for source in [
        "f = program(x, y) do\nb = x / y\na = item([1, 2], b)\na\ndone",
        "f = program(x) do\nb = x / 2\na = item([1, 2], b)\na\ndone",
        "f = program(x) do\nb = x / x\na = item([1, 2], x)\nc = a + b\nitem([1, 2], c)\ndone",
        "f = program(x) do\na = item([1, 2], x)\nb = x / x\nc = a + b\nitem([1, 2], c)\ndone",
    ] {
        exact_type_or_error(PRELUDE, source).expect_err(source);
    }
}

#[test]
fn an_unrelated_mistake_is_the_only_error_in_either_order() {
    let division = "b = x / 2";
    for (first, second) in [(division, WHOLE_X), (WHOLE_X, division)] {
        let source =
            format!("f = program(x) do\n{first}\n{second}\na + b\ndone\ng = 1 + true\nf(1)");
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
