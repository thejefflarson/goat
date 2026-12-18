//! `describe` turns any value into the prelude's `Value`, and `print` is
//! prelude code over it.

use goat_testkit::turtle::PRELUDE;
use goat_testkit::{accepted, checks, errors_of, shown_type_of};

#[test]
fn describe_takes_any_value_and_gives_a_value() {
    for source in [
        "describe(1)",
        "describe(2.5)",
        "describe(\"hi\")",
        "describe(true)",
        "describe({x: 1, y: \"a\"})",
        "describe([1, 2])",
        "describe([])",
        "tag Ring(_) describe(Ring(1))",
        "describe(program(x) do x done)",
        "describe({a: {b: [[1], [2]]}})",
    ] {
        assert_eq!(shown_type_of(PRELUDE, source), "Value", "{source}");
    }
}

#[test]
fn describe_is_an_ordinary_function_value() {
    let src = "apply = program(f, x) do f(x) done  apply(describe, [1])";
    assert_eq!(shown_type_of(PRELUDE, src), "Value");
}

#[test]
fn a_described_value_is_matched_by_its_tags() {
    let src = "kind = program(v) do
  match v do
    ValNumber(n) then 1
    ValWhole(n) then 2
    ValText(s) then 3
    ValBool(b) then 4
    ValUnit then 5
    ValItems(xs) then 6
    ValFields(fs) then 7
    ValTag(name, args) then 8
    ValFunction then 9
  done
done
kind(describe({a: 1}))";
    assert_eq!(shown_type_of(PRELUDE, src), "Number");
}

#[test]
fn a_described_value_leaves_a_match_open_without_its_arms() {
    let src = "match describe(1) do ValWhole(n) then n done";
    let errors = errors_of(PRELUDE, src);
    assert!(
        errors[0].message.contains("ValNumber"),
        "{}",
        errors[0].message
    );
}

#[test]
fn describe_takes_one_argument() {
    let errors = errors_of(PRELUDE, "describe(1, 2)");
    assert_eq!(
        errors[0].message,
        "function expects 1 argument(s) but got 2"
    );
}

#[test]
fn the_write_builtins_have_monomorphic_types() {
    assert_eq!(shown_type_of(PRELUDE, "write_text(\"a\")"), "Unit");
    assert_eq!(shown_type_of(PRELUDE, "write_number(1.5)"), "Unit");
    assert_eq!(shown_type_of(PRELUDE, "write_whole(3)"), "Unit");
    assert_eq!(shown_type_of(PRELUDE, "end_line()"), "Unit");
    assert!(!checks(PRELUDE, "write_text(1)"));
    assert!(!checks(PRELUDE, "write_whole(true)"));
    assert!(!checks(PRELUDE, "end_line(1)"));
}

#[test]
fn print_is_prelude_code_that_takes_any_one_value() {
    for source in [
        "print(1)",
        "print({x: 1})",
        "print([1, 2])",
        "print(program(x) do x done)",
    ] {
        assert_eq!(shown_type_of(PRELUDE, source), "Unit", "{source}");
    }
}

#[test]
fn a_user_defined_print_still_shadows_the_prelude_one() {
    let checked = accepted(PRELUDE, "print = program(x) do x done  print(1)");
    assert_eq!(checked.typed.root_ty.to_string(), "Number");
    assert_eq!(
        checked.typed.warnings[0].message,
        "`print` replaces the built-in `print`"
    );
}

#[test]
fn the_value_tags_do_not_clash_with_names_programs_use() {
    let src = "tag Maybe = Nothing | Just(_)  tag Piece = Word(String) | Number(Number)  Just(1)";
    assert!(checks(PRELUDE, src));
}
