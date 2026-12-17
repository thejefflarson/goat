//! Statements, conditionals, `and`/`or`/`not` and loops.

use goat_checker::{check_with_prelude, hir};
use goat_testkit::{LISTS_AND_PRINT, checks, first_error, type_of};

#[test]
fn conditional_branches_must_agree() {
    assert_eq!(
        type_of(LISTS_AND_PRINT, "if true then 1 else 2 done"),
        "Number"
    );
    assert!(!checks(LISTS_AND_PRINT, "if true then 1 else false done"));
    assert!(!checks(LISTS_AND_PRINT, "if 1 then 2 else 3 done"));
}

#[test]
fn conditional_without_else_must_be_unit() {
    assert_eq!(
        first_error(LISTS_AND_PRINT, "if true then 1 done").message,
        "type mismatch: expected `Unit`, found `Number`"
    );
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            "nop = program() do done if true then nop() done"
        ),
        "Unit"
    );
}

#[test]
fn a_semicolon_runs_a_statement_and_keeps_the_rest() {
    assert_eq!(type_of(LISTS_AND_PRINT, "print(1); 2"), "Number");
    assert_eq!(type_of(LISTS_AND_PRINT, "print(1); print(2); true"), "Bool");
    assert_eq!(type_of(LISTS_AND_PRINT, "1; \"a\""), "String");
    assert_eq!(type_of(LISTS_AND_PRINT, "print(1);"), "Unit");
}

#[test]
fn a_statement_ends_only_at_a_semicolon() {
    // Without `;` a parenthesis or a minus continues the expression.
    let call = first_error(LISTS_AND_PRINT, "print(1) (2)");
    assert!(
        call.message.contains("is not a function"),
        "{}",
        call.message
    );
    assert!(!checks(LISTS_AND_PRINT, "print(1) - 2"));
    assert_eq!(type_of(LISTS_AND_PRINT, "print(1); (2)"), "Number");
    assert_eq!(type_of(LISTS_AND_PRINT, "print(1); -2"), "Number");
}

#[test]
fn bindings_scope_over_the_statements_after_them() {
    assert_eq!(type_of(LISTS_AND_PRINT, "x = 1; x + 1"), "Number");
    assert_eq!(type_of(LISTS_AND_PRINT, "x = 1  print(x); x < 2"), "Bool");
    assert_eq!(
        type_of(LISTS_AND_PRINT, "{a, b} = {a: 1, b: true}; b"),
        "Bool"
    );
    assert_eq!(
        type_of(LISTS_AND_PRINT, "f = program() do print(1); 2 done f()"),
        "Number"
    );
}

#[test]
fn and_or_not_are_booleans() {
    assert_eq!(type_of(LISTS_AND_PRINT, "true and false"), "Bool");
    assert_eq!(type_of(LISTS_AND_PRINT, "true or 1 < 2"), "Bool");
    assert_eq!(type_of(LISTS_AND_PRINT, "not 1 == 2"), "Bool");
    assert_eq!(type_of(LISTS_AND_PRINT, "not not true"), "Bool");
    assert_eq!(
        type_of(LISTS_AND_PRINT, "a = true b = false a or b"),
        "Bool"
    );
    assert_eq!(type_of(LISTS_AND_PRINT, "flag = true not flag"), "Bool");
    for src in [
        "1 and true",
        "true or 1",
        "not 5",
        "if 1 and true then 1 else 2 done",
    ] {
        let err = first_error(LISTS_AND_PRINT, src).message;
        assert!(err.contains("must be a Bool"), "{src}: {err}");
    }
}

#[test]
fn precedence_runs_or_and_not_equality_comparison() {
    // `or` is loosest, then `and`, then `not`, then `==`, then `<`.
    assert!(!checks(LISTS_AND_PRINT, "1 < 2 == true or false and 3"));
    assert_eq!(
        type_of(LISTS_AND_PRINT, "1 < 2 == true or false and true"),
        "Bool"
    );
    assert_eq!(
        type_of(LISTS_AND_PRINT, "not 1 < 2 == false and true"),
        "Bool"
    );
    // `not a == b` is `not (a == b)`: `(not 1) == 2` would be a mismatch.
    assert_eq!(type_of(LISTS_AND_PRINT, "not 1 == 2"), "Bool");
}

#[test]
fn and_or_not_have_their_own_nodes() {
    let lowered = goat_checker::lower::lower("a = true b = false a and b").unwrap();
    let hir::ExprKind::Let { rest, .. } = &lowered.root.kind else {
        panic!("expected a binding");
    };
    let hir::ExprKind::Let { rest, .. } = &rest.as_ref().unwrap().kind else {
        panic!("expected a binding");
    };
    assert!(matches!(
        rest.as_ref().unwrap().kind,
        hir::ExprKind::And { .. }
    ));
}

/// The blamed source text and the message of the first error.
fn blame(source: &str) -> (String, String) {
    let Err(errors) = check_with_prelude(LISTS_AND_PRINT, source) else {
        panic!("{source} should not check");
    };
    let span = errors[0].span;
    (
        source[span.start..span.end].to_string(),
        errors[0].message.clone(),
    )
}

#[test]
fn a_non_bool_operand_is_blamed_and_the_operator_named() {
    let cases = [
        (
            "true and 1",
            "1",
            "the right side of `and` must be a Bool, found `Number`",
        ),
        (
            "1 and true",
            "1",
            "the left side of `and` must be a Bool, found `Number`",
        ),
        (
            "false or 1",
            "1",
            "the right side of `or` must be a Bool, found `Number`",
        ),
        (
            "1 or true",
            "1",
            "the left side of `or` must be a Bool, found `Number`",
        ),
        (
            "not 1",
            "1",
            "the operand of `not` must be a Bool, found `Number`",
        ),
        (
            "true and 1 < 2 and \"x\"",
            "\"x\"",
            "the right side of `and` must be a Bool, found `String`",
        ),
    ];
    for (src, blamed, message) in cases {
        assert_eq!(
            blame(src),
            (blamed.to_string(), message.to_string()),
            "{src}"
        );
    }
}

#[test]
fn loops_are_unit() {
    assert_eq!(
        type_of(LISTS_AND_PRINT, "repeat 3 times do print(1) done"),
        "Unit"
    );
    assert_eq!(
        type_of(LISTS_AND_PRINT, "for i from 1 to 3 do print(i) done"),
        "Unit"
    );
    assert_eq!(
        type_of(LISTS_AND_PRINT, "for x in [1, 2] do print(x) done"),
        "Unit"
    );
    assert_eq!(type_of(LISTS_AND_PRINT, "repeat 2 times do done"), "Unit");
}

#[test]
fn a_loop_variable_is_scoped_to_the_loop() {
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            "for i from 1 to 2 do print(i + 1) done; true"
        ),
        "Bool"
    );
    let err = first_error(LISTS_AND_PRINT, "for i from 1 to 2 do print(i) done; i").message;
    assert_eq!(err, "unknown name `i`");
    // The bounds are outside the loop's scope, so they see the outer `i`.
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            "i = 3; for i from i to i + 1 do print(i) done"
        ),
        "Unit"
    );
}

#[test]
fn a_for_loop_takes_numbers_and_a_list() {
    let err = first_error(LISTS_AND_PRINT, "for i from 1 to true do print(i) done").message;
    assert!(err.contains("needs numbers"), "{err}");
    let err = first_error(LISTS_AND_PRINT, "for x in 5 do print(x) done").message;
    assert!(err.starts_with("type mismatch"), "{err}");
    let err = first_error(LISTS_AND_PRINT, "repeat true times do done").message;
    assert!(err.contains("needs numbers"), "{err}");
}

#[test]
fn loop_words_are_reserved_but_from_to_and_in_are_not() {
    for word in ["for", "and", "or", "not", "repeat", "times"] {
        assert!(
            !checks(LISTS_AND_PRINT, &format!("{word} = 1 {word}")),
            "{word}"
        );
    }
    for word in ["from", "to", "in"] {
        let src = format!("{word} = 1 {word}");
        assert_eq!(type_of(LISTS_AND_PRINT, &src), "Number", "{word}");
    }
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            "line = {from: 1, to: 2} line.to - line.from"
        ),
        "Number"
    );
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            "to = 3 for from from 1 to to do print(from) done"
        ),
        "Unit"
    );
}
