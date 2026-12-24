//! The list functions in the prelude type-check against any element type, and
//! misuse is a spanned error in the user's code.

use goat_checker::hir::FileId;
use goat_testkit::turtle::{PRELUDE, check};
use goat_testkit::{checks, first_error, type_of, type_or_error};

#[test]
fn functions_that_answer_with_a_value() {
    for (source, ty) in [
        ("length([1])", "Number"),
        ("length([\"a\", \"b\"])", "Number"),
        ("length([])", "Number"),
        ("item([\"a\"], 1)", "[None, Some: String]"),
        ("item([true], 1)", "[None, Some: Bool]"),
        ("first([true])", "[None, Some: Bool]"),
        ("first([\"a\"])", "[None, Some: String]"),
        ("first([{x: 1}])", "[None, Some: {x: Number}]"),
        ("each([1], print)", "Unit"),
        ("each([\"a\"], print)", "Unit"),
        ("count([1], program(n) do n > 1 done)", "Number"),
        ("sum([1])", "Number"),
        ("biggest([1])", "[None, Some: Number]"),
        ("smallest([1])", "[None, Some: Number]"),
        ("has([\"a\"], \"a\")", "Bool"),
        ("has([{x: 1}], {x: 1})", "Bool"),
        ("has([[1]], [1])", "Bool"),
    ] {
        assert_eq!(
            type_or_error(PRELUDE, source).as_deref(),
            Ok(ty),
            "{source}"
        );
    }
}

#[test]
fn functions_that_answer_with_a_list_keep_the_element_type() {
    for (source, element) in [
        ("link(1, [])", "Number"),
        ("link(\"a\", [\"b\"])", "String"),
        ("add([true], false)", "Bool"),
        ("join([\"a\"], [\"b\"])", "String"),
        ("reverse([true])", "Bool"),
        ("rest([\"a\", \"b\"])", "String"),
        ("sort([2, 1])", "Number"),
        ("keep([\"a\"], program(s) do s == \"a\" done)", "String"),
        ("change_each([1], program(n) do n > 1 done)", "Bool"),
        ("change_each([true], program(b) do 1 done)", "Number"),
    ] {
        let ty = type_of(PRELUDE, source);
        assert!(ty.contains(&format!("{{0: {element}")), "{source} :: {ty}");
    }
}

#[test]
fn one_function_serves_several_element_types_in_one_program() {
    let src = "a = unwrap_or(first([\"a\"]), \"\")\n\
               b = unwrap_or(first([1]), 0)\n\
               c = reverse([true])\n\
               d = reverse([1])\n\
               length(c) + length(d) + length(join([a], [a])) + b";
    assert_eq!(type_or_error(PRELUDE, src).as_deref(), Ok("Number"));
}

#[test]
fn results_feed_back_into_the_list_functions() {
    for source in [
        "length(unwrap_or(and_then(rest([1, 2, 3]), rest), []))",
        "first(add(link(0, [1]), 2))",
        "sum(change_each(keep([1, 2, 3], program(n) do n > 1 done), program(n) do n * 2 done))",
        "item(sort(join([3], [1, 2])), 1)",
        "has(reverse([1]), unwrap_or(first([1]), 0))",
    ] {
        assert!(
            checks(PRELUDE, source),
            "{source}: {:?}",
            type_or_error(PRELUDE, source)
        );
    }
}

#[test]
fn numeric_functions_reject_other_elements() {
    for (source, found) in [("sum([\"a\"])", "String"), ("sum([true])", "Bool")] {
        assert_eq!(
            first_error(PRELUDE, source).message,
            format!("type mismatch: expected `Number`, found `{found}`"),
            "{source}"
        );
    }
}

#[test]
fn ordering_functions_take_anything_without_a_function() {
    for source in [
        "sort([\"b\", \"a\"])",
        "biggest([true, false])",
        "smallest([{x: 1}, {x: 0}])",
        "insert_sorted(\"b\", [\"a\", \"c\"], [])",
    ] {
        assert!(checks(PRELUDE, source), "{source}");
    }
    assert_eq!(
        first_error(PRELUDE, "sort([print])").message,
        "can't compare functions"
    );
}

#[test]
fn has_cannot_compare_functions() {
    assert_eq!(
        first_error(PRELUDE, "has([print], print)").message,
        "can't compare functions"
    );
}

#[test]
fn argument_types_must_line_up() {
    assert_eq!(
        first_error(PRELUDE, "join([1], [true])").message,
        "type mismatch: expected `Number`, found `Bool`"
    );
    assert_eq!(
        first_error(PRELUDE, "item([1], true)").message,
        "type mismatch: expected `Number`, found `Bool`"
    );
    assert!(!checks(PRELUDE, "keep([1], 3)"));
    assert!(!checks(PRELUDE, "each([1], 3)"));
    assert!(!checks(PRELUDE, "first(1)"));
    assert!(!checks(PRELUDE, "length(\"abc\")"));
}

#[test]
fn a_misused_function_is_blamed_on_the_users_call() {
    let src = "x = 1\nsum([\"a\"])";
    let errors = check(src).err().expect("sum of strings is an error");
    assert_eq!(errors[0].span.file, FileId::User);
    assert!(
        src[errors[0].span.start..errors[0].span.end].contains("\"a\""),
        "{:?}",
        errors[0]
    );
}

#[test]
fn trap_stops_the_program_and_fits_any_type() {
    assert!(checks(PRELUDE, "trap(\"stop\")"));
    assert_eq!(
        type_or_error(PRELUDE, "1 + trap(\"stop\")").as_deref(),
        Ok("Number")
    );
    assert_eq!(
        type_or_error(PRELUDE, "if true then 1 else trap(\"stop\") done").as_deref(),
        Ok("Number")
    );
}

#[test]
fn trap_takes_any_text() {
    for source in [
        "s = \"a\"  trap(s)",
        "trap(join_text(\"bad \", \"goat\"))",
        "stop = program(m) do trap(m) done  1 + stop(\"no\")",
    ] {
        assert!(checks(PRELUDE, source), "{source}");
    }
}

#[test]
fn trap_of_something_that_is_not_text_says_so() {
    let message =
        "`trap` stops the program with a message, so give it text: `trap(\"what went wrong\")`";
    for source in ["trap(3)", "trap(true)", "trap([\"a\"])", "n = 2.5  trap(n)"] {
        let error = first_error(PRELUDE, source);
        assert_eq!(error.message, message, "{source}");
        assert!(error.span.end > error.span.start, "{source}");
    }
}

#[test]
fn a_parameter_passed_to_trap_is_text() {
    let source = "stop = program(m) do trap(m) done  stop(3)";
    let error = first_error(PRELUDE, source);
    assert_eq!(
        error.message,
        "type mismatch: expected `String`, found `Number`"
    );
}

#[test]
fn trap_takes_one_message() {
    let message = "`trap` takes one message, like `trap(\"what went wrong\")`";
    for source in ["trap()", "trap(\"a\", \"b\")"] {
        assert_eq!(first_error(PRELUDE, source).message, message, "{source}");
    }
    assert!(
        first_error(PRELUDE, "a = trap")
            .message
            .contains("call it with a message")
    );
}

#[test]
fn a_user_definition_of_trap_wins() {
    assert_eq!(
        type_or_error(PRELUDE, "trap = program(x) do x done  trap(1)").as_deref(),
        Ok("Number")
    );
}

#[test]
fn the_list_functions_are_just_prelude_names_users_may_replace() {
    let src = "first = program(xs) do 7 done\nfirst([])";
    let checked = check(src).unwrap();
    assert_eq!(checked.typed.root_ty.to_string(), "Number");
    assert_eq!(checked.typed.warnings.len(), 1);
}
