//! Numbers: literals, `Int` and `Float`, how each widens and adapts, and the
//! operators over them.

use goat_testkit::{LISTS_AND_PRINT, checks, exact_type_of, first_error, spanned_error, type_of};

#[test]
fn literals() {
    assert_eq!(type_of(LISTS_AND_PRINT, "1"), "Number");
    assert_eq!(type_of(LISTS_AND_PRINT, "1.5"), "Number");
    assert_eq!(type_of(LISTS_AND_PRINT, "\"hi\""), "String");
    assert_eq!(type_of(LISTS_AND_PRINT, "true"), "Bool");
    assert_eq!(type_of(LISTS_AND_PRINT, ""), "Unit");
}

#[test]
fn a_literal_with_a_point_or_an_exponent_is_a_float() {
    assert_eq!(exact_type_of(LISTS_AND_PRINT, "3"), "Int");
    assert_eq!(exact_type_of(LISTS_AND_PRINT, "007"), "Int");
    for float in ["3.0", "3.5", "1e3", "2.5E-2", ".5", "5."] {
        assert_eq!(exact_type_of(LISTS_AND_PRINT, float), "Float", "{float}");
    }
}

#[test]
fn a_whole_number_too_big_for_an_int_is_an_error() {
    let (message, shown) = spanned_error(LISTS_AND_PRINT, "9223372036854775808");
    assert!(message.contains("too big"), "{message}");
    assert_eq!(shown, "9223372036854775808");
    assert_eq!(exact_type_of(LISTS_AND_PRINT, "9223372036854775807"), "Int");
}

#[test]
fn an_int_beside_a_float_widens_to_a_float() {
    assert_eq!(exact_type_of(LISTS_AND_PRINT, "3 + 1.5"), "Float");
    assert_eq!(exact_type_of(LISTS_AND_PRINT, "1.5 + 3"), "Float");
    assert_eq!(exact_type_of(LISTS_AND_PRINT, "n = 3  n + 1.5"), "Float");
    assert_eq!(exact_type_of(LISTS_AND_PRINT, "2 * 3"), "Int");
    assert_eq!(type_of(LISTS_AND_PRINT, "3 < 4.5"), "Bool");
    assert_eq!(type_of(LISTS_AND_PRINT, "1 == 1.0"), "Bool");
}

#[test]
fn division_is_always_a_float() {
    assert_eq!(exact_type_of(LISTS_AND_PRINT, "7 / 2"), "Float");
    assert_eq!(exact_type_of(LISTS_AND_PRINT, "4 / 2"), "Float");
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, "half = program(n) do n / 2 done  half(3)"),
        "Float"
    );
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, "{x: 9, y: 8} / {x: 3, y: 2}"),
        "{x: Float, y: Float}"
    );
}

#[test]
fn a_numeric_function_works_at_both_int_and_float() {
    let add = "add = program(a, b) do a + b done ";
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, &format!("{add} add(1, 2)")),
        "Int"
    );
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, &format!("{add} add(1.5, 2)")),
        "Float"
    );
    let both = format!("{add} a = add(1, 2)  b = add(1.5, 2)  {{a: a, b: b}}");
    assert_eq!(exact_type_of(LISTS_AND_PRINT, &both), "{a: Int, b: Float}");
    let scale = "scale = program(x) do x * 2 done  a = scale(3)  b = scale(1.5) {a: a, b: b}";
    assert_eq!(exact_type_of(LISTS_AND_PRINT, scale), "{a: Int, b: Float}");
}

#[test]
fn a_number_bound_with_equals_adapts_at_each_use() {
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, "n = 3  a = n + 1.5  n"),
        "Int"
    );
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, "n = 3  a = n + 1.5  a"),
        "Float"
    );
    assert_eq!(exact_type_of(LISTS_AND_PRINT, "n = 3  a = n / 2  n"), "Int");
    let both = "n = 3  {a: n + 1.5, b: n // 2}";
    let swapped = "n = 3  {b: n // 2, a: n + 1.5}";
    assert_eq!(exact_type_of(LISTS_AND_PRINT, both), "{a: Float, b: Int}");
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, swapped),
        "{b: Int, a: Float}"
    );
}

#[test]
fn a_negated_numeral_adapts_too() {
    let src = "n = -3  {a: n + 1.5, b: n // 2}";
    assert_eq!(exact_type_of(LISTS_AND_PRINT, src), "{a: Float, b: Int}");
    let swapped = "n = -3  {b: n // 2, a: n + 1.5}";
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, swapped),
        "{b: Int, a: Float}"
    );
    let at_the_end = "n = -9223372036854775808  {a: n + 1.5, b: n // 2}";
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, at_the_end),
        "{a: Float, b: Int}"
    );
    for src in [
        "n = -(2 * 3)  {a: n + 1.5, b: n // 2}",
        "n = -3 * 2  {a: n + 1.5, b: n // 2}",
        "n = - -3  {a: n + 1.5, b: n // 2}",
        "n = 0 - 3  {a: n + 1.5, b: n // 2}",
        "p = {x: -3}  {a: p.x + 1.5, b: p.x // 2}",
    ] {
        let ty = exact_type_of(LISTS_AND_PRINT, src);
        assert!(
            ty.contains("a: Float") && ty.contains("b: Float"),
            "{src}: {ty}"
        );
    }
}

#[test]
fn only_a_bare_numeral_adapts() {
    for src in [
        "n = 2 * 3  {a: n + 1.5, b: n // 2}",
        "n = 2 * 3  {b: n // 2, a: n + 1.5}",
        "p = {x: 1}  {a: p.x + 1.5, b: p.x // 2}",
    ] {
        let ty = exact_type_of(LISTS_AND_PRINT, src);
        assert!(
            ty.contains("a: Float") && ty.contains("b: Float"),
            "{src}: {ty}"
        );
    }
}

#[test]
fn a_foreign_int_meets_a_float_only_by_widening() {
    let count = "count = foreign \"m\" \"count\" () -> Int\n";
    let take = "take = foreign \"m\" \"take\" (Int) -> Unit\n";
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, &format!("{count}count()")),
        "Int"
    );
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, &format!("{count}count() + 1")),
        "Int"
    );
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, &format!("{count}count() + 1.5")),
        "Float"
    );
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, &format!("{count}count() / 2")),
        "Float"
    );
    assert_eq!(type_of(LISTS_AND_PRINT, &format!("{take}take(3)")), "Unit");
    assert_eq!(
        first_error(LISTS_AND_PRINT, &format!("{take}take(1.5)")).message,
        "this is a `Float`, but an `Int` is needed here; use `round`, `floor` or `truncate`"
    );
    assert_eq!(
        first_error(LISTS_AND_PRINT, &format!("{take}take(2.0)")).message,
        "this is a `Float`, but an `Int` is needed here; use `round`, `floor` or `truncate`"
    );
}

#[test]
fn floor_division_and_remainder_are_ints() {
    assert_eq!(exact_type_of(LISTS_AND_PRINT, "7 // 2"), "Int");
    assert_eq!(exact_type_of(LISTS_AND_PRINT, "7 % 2"), "Int");
    assert_eq!(exact_type_of(LISTS_AND_PRINT, "7 // 2 * 3 % 4"), "Int");
    let halve = "halve = program(n) do n // 2 done ";
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, &format!("{halve} halve(9)")),
        "Int"
    );
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, "n = 7  m = n // 2  n"),
        "Int"
    );
}

#[test]
fn floor_division_and_remainder_take_a_float_and_give_one() {
    for source in [
        "7.5 // 2",
        "7 // 2.0",
        "7 % 2.5",
        "1e3 % 7",
        "x = 2.5  7 // x",
        "(7 / 2) // 2",
    ] {
        assert_eq!(exact_type_of(LISTS_AND_PRINT, source), "Float", "{source}");
    }
    let halve = "halve = program(n) do n // 2 done ";
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, &format!("{halve} halve(2.5)")),
        "Float"
    );
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, "{x: 7.5, y: 9.0} // {x: 2.0, y: 4.0}"),
        "{x: Float, y: Float}"
    );
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, "{x: 7, y: 9} % {x: 2, y: 4}"),
        "{x: Int, y: Int}"
    );
    assert_eq!(
        first_error(LISTS_AND_PRINT, "\"a\" // 2").message,
        "`//` needs numbers or records of numbers, but this is `String`"
    );
}

#[test]
fn floor_division_binds_like_multiplication() {
    assert_eq!(exact_type_of(LISTS_AND_PRINT, "1 + 7 // 2"), "Int");
    assert_eq!(exact_type_of(LISTS_AND_PRINT, "1.5 + 7 // 2"), "Float");
    assert_eq!(exact_type_of(LISTS_AND_PRINT, "7 // 2 + 0.5"), "Float");
}

#[test]
fn an_int_argument_widens_to_a_float_parameter() {
    let take = "take = foreign \"m\" \"take\" (Number) -> Unit\n";
    let scale = "scale = program(x) do x * 1.5 done\n";
    assert_eq!(
        type_of(LISTS_AND_PRINT, &format!("{take}take(7 // 2)")),
        "Unit"
    );
    assert_eq!(
        type_of(LISTS_AND_PRINT, &format!("{take}take(2.5)")),
        "Unit"
    );
    assert_eq!(
        exact_type_of(LISTS_AND_PRINT, &format!("{scale}scale(7 // 2)")),
        "Float"
    );
    assert_eq!(
        first_error(LISTS_AND_PRINT, &format!("{take}take(true)")).message,
        "type mismatch: expected `Number`, found `Bool`"
    );
}

#[test]
fn diagnostics_say_number() {
    assert_eq!(
        first_error(LISTS_AND_PRINT, "1 + true").message,
        "type mismatch: expected `Number`, found `Bool`"
    );
    assert_eq!(
        first_error(LISTS_AND_PRINT, "1.5 + true").message,
        "type mismatch: expected `Number`, found `Bool`"
    );
    assert_eq!(
        first_error(LISTS_AND_PRINT, "true < 1").message,
        "type mismatch: expected `Bool`, found `Number`"
    );
    assert_eq!(
        first_error(LISTS_AND_PRINT, "if 1 then 2 else 3 done").message,
        "type mismatch: expected `Bool`, found `Number`"
    );
    assert_eq!(
        first_error(LISTS_AND_PRINT, "\"a\" / 2").message,
        "`/` needs numbers or records of numbers, but this is `String`"
    );
}

#[test]
fn arithmetic_and_comparison() {
    assert_eq!(type_of(LISTS_AND_PRINT, "1 + 2 * 3"), "Number");
    assert_eq!(type_of(LISTS_AND_PRINT, "1 < 2"), "Bool");
    assert_eq!(type_of(LISTS_AND_PRINT, "(1 + 2) < 3"), "Bool");
}

#[test]
fn arithmetic_rejects_non_numbers() {
    assert!(!checks(LISTS_AND_PRINT, "1 + true"));
    assert!(!checks(LISTS_AND_PRINT, "\"a\" * 2"));
}

#[test]
fn negation_and_subtraction() {
    assert_eq!(type_of(LISTS_AND_PRINT, "-3"), "Number");
    assert_eq!(type_of(LISTS_AND_PRINT, "--3"), "Number");
    assert_eq!(type_of(LISTS_AND_PRINT, "a = 1 1 - a"), "Number");
    // `5 -1` is the subtraction `5 - 1`, never `5` followed by `-1`
    assert_eq!(type_of(LISTS_AND_PRINT, "5 -1"), "Number");
    assert_eq!(type_of(LISTS_AND_PRINT, "5 - -1"), "Number");
    // negation binds tighter than `*` and applies to a whole postfix chain
    assert_eq!(type_of(LISTS_AND_PRINT, "p = {x: 2} 3 * -p.x"), "Number");
    assert!(!checks(LISTS_AND_PRINT, "-true"));
}

#[test]
fn empty_string_and_lenient_literals() {
    assert_eq!(type_of(LISTS_AND_PRINT, "\"\""), "String");
    assert_eq!(type_of(LISTS_AND_PRINT, ".5"), "Number");
    assert_eq!(type_of(LISTS_AND_PRINT, "007"), "Number");
    assert_eq!(type_of(LISTS_AND_PRINT, "{x: 1,}"), "{x: Number}");
    assert_eq!(
        type_of(LISTS_AND_PRINT, "f = program(a) do a done f(1,)"),
        "Number"
    );
}
