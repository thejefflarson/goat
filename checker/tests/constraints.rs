//! The built-in constraints: `==` needs a type with no function inside it,
//! `+ - * /` need numbers or records of numbers, and `print` takes anything.
//! A violation is a spanned error that says what went wrong in plain words.

use goat_testkit::turtle::PRELUDE;
use goat_testkit::{checks, errors_of, first_error, type_of};

const LISTS: &str = "tag List = Empty | Link(_, List)";

#[test]
fn equality_works_on_anything_without_a_function() {
    for source in [
        "1 == 1",
        "true != false",
        "\"a\" == \"b\"",
        "{x: 1, y: true} == {x: 1, y: true}",
        "tag Ring(_) Ring(1) == Ring(1)",
        "Empty == Link(1, Empty)",
        "{a: {b: [1, 2]}} == {a: {b: [1, 2]}}",
    ] {
        assert_eq!(type_of(LISTS, source), "Bool", "{source}");
    }
}

#[test]
fn equality_has_the_lowest_precedence_of_the_comparisons() {
    assert_eq!(type_of(LISTS, "1 + 1 == 2"), "Bool");
    assert_eq!(type_of(LISTS, "1 < 2 == true"), "Bool");
    assert_eq!(type_of(LISTS, "1 < 2 != 2 < 1"), "Bool");
}

#[test]
fn equality_needs_both_sides_to_have_the_same_type() {
    assert_eq!(
        first_error(LISTS, "1 == true").message,
        "type mismatch: expected `Number`, found `Bool`"
    );
    assert_eq!(
        first_error(LISTS, "{x: 1} == {y: 1}").message,
        "record has an unexpected field `y`"
    );
}

#[test]
fn comparing_functions_is_rejected_plainly() {
    let f = "f = program(x) do x done  g = program(x) do x done";
    assert_eq!(
        first_error(LISTS, &format!("{f} f == g")).message,
        "can't compare functions with `==`"
    );
    assert_eq!(
        first_error(LISTS, &format!("{f} f != g")).message,
        "can't compare functions with `!=`"
    );
}

#[test]
fn a_function_hidden_inside_a_value_is_found() {
    let f = "tag Wrap(_) f = program(x) do x done  ";
    for source in [
        "{run: f} == {run: f}",
        "Wrap(f) == Wrap(f)",
        "{a: {b: f}} == {a: {b: f}}",
        "Link(f, Empty) == Link(f, Empty)",
    ] {
        let message = first_error(LISTS, &format!("{f}{source}")).message;
        assert!(
            message.starts_with("can't compare `") && message.ends_with("it has a function inside"),
            "{source}: {message}"
        );
    }
}

#[test]
fn a_function_used_where_equality_is_demanded_later_is_found_at_the_call() {
    let src = "same = program(a, b) do a == b done  same(program(x) do x done, 1)";
    assert_eq!(first_error(LISTS, src).message, "can't compare functions");
    let src = "same = program(a, b) do a == b done  same({f: program(x) do x done}, {f: 1})";
    assert!(
        first_error(LISTS, src).message.contains("function inside"),
        "{}",
        first_error(LISTS, src).message
    );
}

#[test]
fn an_equality_function_is_polymorphic_over_eq_types() {
    let src = "same = program(a, b) do a == b done \
               x = same(1, 2)  y = same(\"a\", \"b\")  z = same({p: 1}, {p: 2}) \
               if x then y else z done";
    assert_eq!(type_of(LISTS, src), "Bool");
    assert_eq!(
        type_of(LISTS, "program(a, b) do a == b done"),
        "(t0, t0) -> Bool"
    );
}

#[test]
fn open_rows_inherit_the_equality_constraint() {
    let src = "tag Ring(_) same = program(a, b) do a == b done  \
               same(Ring(1), Ring(2))";
    assert_eq!(type_of(LISTS, src), "Bool");
    let src = "tag Ring(_) pick = program(s) do match s do Ring(r) then s == s else false done done \
               pick(Ring(program(x) do x done))";
    assert_eq!(first_error(LISTS, src).message, "can't compare functions");
}

#[test]
fn recursive_types_compare_when_their_elements_do() {
    let src = "same = program(a, b) do a == b done  same(Link(1, Empty), Link(2, Empty))";
    assert_eq!(type_of(LISTS, src), "Bool");
    let src = "f = program(x) do x done  Link(f, Empty) == Link(f, Empty)";
    assert!(
        first_error(LISTS, src).message.contains("function inside"),
        "{}",
        first_error(LISTS, src).message
    );
}

#[test]
fn arithmetic_still_types_plain_numbers() {
    assert_eq!(type_of(LISTS, "1 + 2 * 3 - 4 / 5"), "Number");
    assert_eq!(type_of(LISTS, "-(2)"), "Number");
    assert_eq!(type_of(LISTS, "(program(n) do n + 1 done)(2)"), "Number");
    assert_eq!(
        type_of(LISTS, "program(n) do n + 1 done"),
        "(Number) -> Number"
    );
}

#[test]
fn arithmetic_on_a_parameter_is_polymorphic_over_numeric_types() {
    assert_eq!(
        type_of(LISTS, "program(a, b) do a + b done"),
        "(t0, t0) -> t0"
    );
    let src = "add = program(a, b) do a + b done  add({x: 1}, {x: 2})";
    assert_eq!(type_of(LISTS, src), "{x: Number}");
    let src = "add = program(a, b) do a + b done  p = add(1, 2)  q = add({x: 1}, {x: 2})  p";
    assert_eq!(type_of(LISTS, src), "Number");
}

#[test]
fn arithmetic_on_records_of_numbers() {
    assert_eq!(
        type_of(LISTS, "{x: 1, y: 2} + {x: 3, y: 4}"),
        "{x: Number, y: Number}"
    );
    assert_eq!(
        type_of(LISTS, "{p: {x: 1}, n: 2} * {p: {x: 3}, n: 4}"),
        "{p: {x: Number}, n: Number}"
    );
    assert_eq!(
        type_of(LISTS, "p = {x: 1, y: 2}  p - p"),
        "{x: Number, y: Number}"
    );
}

#[test]
fn arithmetic_on_something_else_says_what_it_needs() {
    assert_eq!(
        first_error(LISTS, "true + 1").message,
        "`+` needs numbers or records of numbers, but this is `Bool`"
    );
    assert_eq!(
        first_error(LISTS, "\"a\" * 2").message,
        "`*` needs numbers or records of numbers, but this is `String`"
    );
    assert_eq!(
        first_error(LISTS, "tag Ring(_) Ring(1) - Ring(2)")
            .message
            .split(", but")
            .next()
            .unwrap(),
        "`-` needs numbers or records of numbers"
    );
}

#[test]
fn arithmetic_on_a_record_with_a_non_numeric_field_is_rejected() {
    assert_eq!(
        first_error(LISTS, "{x: 1, y: true} + {x: 1, y: true}").message,
        "`+` needs numbers or records of numbers, but this is `{x: Number, y: Bool}`"
    );
    assert_eq!(
        first_error(LISTS, "{n: {s: \"a\"}} / {n: {s: \"b\"}}").message,
        "`/` needs numbers or records of numbers, but this is `{n: {s: String}}`"
    );
}

#[test]
fn a_number_and_a_record_do_not_mix() {
    assert_eq!(
        first_error(LISTS, "{x: 1} + 1").message,
        "type mismatch: expected `{x: Number}`, found `Number`"
    );
    assert_eq!(
        first_error(LISTS, "1 + true").message,
        "type mismatch: expected `Number`, found `Bool`"
    );
    assert_eq!(
        first_error(LISTS, "{x: 1} + {y: 1}").message,
        "record has an unexpected field `y`"
    );
}

#[test]
fn a_record_that_turns_out_non_numeric_later_is_found_at_the_call() {
    let src = "add = program(a, b) do a + b done  add({x: true}, {x: false})";
    assert_eq!(
        first_error(LISTS, src).message,
        "arithmetic needs numbers or records of numbers, but this is `{x: Bool}`"
    );
    let src = "double = program(p) do p + p done  double(\"hi\")";
    assert_eq!(
        first_error(LISTS, src).message,
        "arithmetic needs numbers or records of numbers, but this is `String`"
    );
}

#[test]
fn field_access_keeps_a_numeric_operand_numeric() {
    let src = "norm = program(p) do p.x * p.x + p.y * p.y done  norm({x: 3, y: 4})";
    assert_eq!(type_of(LISTS, src), "Number");
    let src = "norm = program(p) do p.x * p.x done  norm({x: true})";
    assert!(
        first_error(LISTS, src).message.contains("needs numbers"),
        "{}",
        first_error(LISTS, src).message
    );
}

#[test]
fn ordering_works_on_anything_without_a_function() {
    for source in [
        "1 < 2",
        "1 <= 2.5",
        "\"apple\" < \"banana\"",
        "false < true",
        "{x: 1, y: 2} >= {x: 1, y: 3}",
        "tag Small | Large  Small < Large",
        "[1, 2] > [1]",
        "{a: [\"x\"], b: true} <= {a: [\"x\"], b: false}",
    ] {
        assert_eq!(type_of(LISTS, source), "Bool", "{source}");
    }
}

#[test]
fn ordering_needs_both_sides_to_have_the_same_type() {
    assert_eq!(
        first_error(LISTS, "\"a\" < 1").message,
        "type mismatch: expected `String`, found `Number`"
    );
    assert_eq!(
        first_error(LISTS, "{x: 1} < 2").message,
        "type mismatch: expected `{x: Number}`, found `Number`"
    );
}

#[test]
fn ordering_a_function_is_an_error_that_names_the_comparison() {
    let f = "f = program(x) do x done  ";
    assert_eq!(
        first_error(LISTS, &format!("{f}f < f")).message,
        "can't compare functions with `<`"
    );
    assert_eq!(
        first_error(LISTS, "a = {x: 1, f: program(n) do n + 1 done}  a < a").message,
        "can't compare `{x: Number, f: (Number) -> Number}` with `<`: it has a function inside"
    );
}

#[test]
fn a_function_used_where_ordering_is_demanded_later_is_found_at_the_call() {
    let src = "least = program(a, b) do if a < b then a else b done done  ";
    assert_eq!(type_of(LISTS, &format!("{src}least(2, 1)")), "Number");
    assert_eq!(
        type_of(LISTS, &format!("{src}least(\"b\", \"a\")")),
        "String"
    );
    assert_eq!(
        first_error(LISTS, &format!("{src}least(program(x) do x done, 1)")).message,
        "can't compare functions"
    );
}

#[test]
fn print_takes_any_one_value_and_returns_unit() {
    for source in [
        "print(1)",
        "print(\"hi\")",
        "print({x: 1})",
        "tag Ring(_) print(Ring(1))",
        "print([1, 2])",
        "print(program(x) do x done)",
    ] {
        assert_eq!(type_of(PRELUDE, source), "Unit", "{source}");
    }
    assert!(type_of(PRELUDE, "print").ends_with(" -> Unit"));
    assert_eq!(
        first_error(PRELUDE, "print(1, 2)").message,
        "function expects 1 argument(s) but got 2"
    );
}

#[test]
fn print_is_an_ordinary_function_value() {
    let src = "apply = program(f, x) do f(x) done  apply(print, 1)";
    assert_eq!(type_of(PRELUDE, src), "Unit");
}

#[test]
fn a_user_definition_replaces_print_with_a_warning() {
    let checked =
        goat_testkit::turtle::check("print = program(x) do x done  print(1)").expect("checks");
    assert_eq!(checked.typed.root_ty.to_string(), "Number");
    assert_eq!(
        checked.typed.warnings[0].message,
        "`print` replaces the built-in `print`"
    );
}

#[test]
fn equality_errors_are_spanned_at_the_comparison() {
    let source = "f = program(x) do x done  f == f";
    let errors = errors_of(LISTS, source);
    let span = errors[0].span;
    assert_eq!(&source[span.start..span.end], "f == f");
}

#[test]
fn arithmetic_errors_are_spanned_at_the_operand() {
    let source = "x = 1  true + x";
    let errors = errors_of(LISTS, source);
    let span = errors[0].span;
    assert_eq!(&source[span.start..span.end], "true");
}

#[test]
fn spread_recursion_that_only_adds_a_field_checks() {
    assert!(checks(
        LISTS,
        "go = program(s) do go({...s, stop: true}) done  1"
    ));
    assert!(checks(
        LISTS,
        "go = program(s) do go({...s, a: 1, b: true}) done  1"
    ));
}

#[test]
fn spread_recursion_that_reads_a_field_still_checks() {
    let source =
        "go = program(s) do if s.n == 0 then s.n else go({...s, n: s.n - 1}) done done  go({n: 3})";
    assert_eq!(type_of(LISTS, source), "Number");
}

#[test]
fn other_infinite_record_types_stay_rejected() {
    let message = first_error(LISTS, "f = program(s) do f({a: {...s, b: 1}}) done  1").message;
    assert!(message.contains("contain itself"), "{message}");
}
