//! A spread updates a field the record has, extends with one it lacks, and
//! never changes a field's type (ADR 0033).

use goat_testkit::turtle::check_with_prelude;
use goat_testkit::{NO_PRELUDE, first_error, type_of};

#[test]
fn an_update_keeps_the_records_type() {
    assert_eq!(
        type_of(NO_PRELUDE, "ball = {x: 1, y: 2}\n{...ball, x: 5}"),
        "{x: Number, y: Number}"
    );
}

#[test]
fn a_spread_adds_a_field_the_record_lacks() {
    assert_eq!(
        type_of(NO_PRELUDE, "ball = {x: 1}\n{...ball, y: true}"),
        "{x: Number, y: Bool}"
    );
}

#[test]
fn an_update_may_not_change_a_fields_type() {
    let message = first_error(NO_PRELUDE, "ball = {x: 1}\n{...ball, x: \"hi\"}").message;
    assert_eq!(
        message,
        "`x` is a `Number` in `ball`, and `{...ball, x: …}` keeps each field's type, so `x` can't become a `String`. To keep the text too, give it its own field, like `x_text`."
    );
}

#[test]
fn a_type_change_names_the_record_being_copied_when_it_has_no_name() {
    let message = first_error(NO_PRELUDE, "{...{x: 1}, x: true}").message;
    assert!(
        message.starts_with("`x` is a `Number` in the record being copied, and"),
        "{message}"
    );
    assert!(message.contains("can't become a `Bool`"), "{message}");
}

#[test]
fn a_type_change_through_an_unknown_record_shows_no_presence_mark() {
    let message = first_error(
        NO_PRELUDE,
        "set_x = program(r) do {...r, x: 1} done\nset_x({x: \"hi\"})",
    )
    .message;
    assert!(!message.contains('?'), "{message}");
}

#[test]
fn separate_updates_of_one_label_keep_their_own_types() {
    let source = "a = program(r) do {...r, x: 1} done\nb = program(r) do {...r, x: true} done\n{a: a({y: 0}), b: b({y: 0})}";
    assert_eq!(
        type_of(NO_PRELUDE, source),
        "{a: {x: Number, y: Number}, b: {x: Bool, y: Number}}"
    );
}

#[test]
fn a_rest_pattern_cannot_take_its_label_back() {
    let source = "f = program(p) do {x, ...r} = p if true then r else {x: 1} done done\n1";
    assert!(
        first_error(NO_PRELUDE, source)
            .message
            .contains("was taken out of this record")
    );
}

#[test]
fn a_spread_over_an_unknown_record_sets_the_field_either_way() {
    let source = "set_x = program(r) do {...r, x: 1} done\n";
    assert_eq!(
        type_of(NO_PRELUDE, &format!("{source}set_x({{y: true}})")),
        "{x: Number, y: Bool}"
    );
    assert_eq!(
        type_of(NO_PRELUDE, &format!("{source}set_x({{x: 5, y: true}})")),
        "{x: Number, y: Bool}"
    );
}

#[test]
fn the_inferred_type_marks_the_field_optional() {
    let checked = check_with_prelude("", "program(r) do {...r, x: 1} done").unwrap();
    let ty = checked.typed.root_ty;
    assert!(ty.exact().to_string().contains("x?: Int"), "{}", ty.exact());
    assert!(!ty.to_string().contains('?'), "{ty}");
}

#[test]
fn a_spread_over_an_unknown_record_still_rejects_a_type_change() {
    let source = "set_x = program(r) do {...r, x: 1} done\nset_x({x: \"hi\"})";
    let message = first_error(NO_PRELUDE, source).message;
    assert!(message.contains("mismatch"), "{message}");
}

#[test]
fn a_recursive_call_that_spreads_its_parameter_checks() {
    assert_eq!(
        type_of(
            NO_PRELUDE,
            "go = program(s) do go({...s, stop: true}) done  1"
        ),
        "Number"
    );
}

#[test]
fn an_update_method_returns_its_receivers_type() {
    let source = "ball = {x: 1, moved: program(self) do {...self, x: self.x + 1} done}\nball.moved().moved().x";
    assert_eq!(type_of(NO_PRELUDE, source), "Number");
}

#[test]
fn a_rest_pattern_over_an_updated_record_checks() {
    let source = "r = {...{x: 1, y: 2}, x: 3}\n{x, ...rest} = r\nrest";
    assert_eq!(type_of(NO_PRELUDE, source), "{y: Number}");
}

#[test]
fn a_spread_that_stores_a_base_without_the_field_nests_it() {
    assert_eq!(
        type_of(
            NO_PRELUDE,
            "k = program(s) do {...s, next: s} done\nk({a: 1})"
        ),
        "{next: {a: Number}, a: Number}"
    );
}

#[test]
fn a_spread_that_stores_a_base_holding_the_field_is_refused() {
    let message = first_error(
        NO_PRELUDE,
        "k = program(s) do {...s, next: s} done\nk({a: 1, next: 2})",
    )
    .message;
    assert!(message.contains("contain itself"), "{message}");
}

#[test]
fn a_present_field_that_holds_its_record_says_so() {
    let message = first_error(
        NO_PRELUDE,
        "k = program(s) do {...s, next: s} done\nk({a: 1, next: 2})",
    )
    .message;
    assert_eq!(
        message,
        "this record would have to contain itself, which can't be built"
    );
}

/// Each error's span, as the source text it covers, and its message.
fn spanned_errors(source: &str) -> Vec<(&str, String)> {
    let errors = check_with_prelude("", source).err().unwrap_or_default();
    errors
        .iter()
        .map(|e| {
            assert!(
                e.span.start < e.span.end && e.span.end <= source.len(),
                "{:?} has no span inside the source",
                e.message
            );
            (&source[e.span.start..e.span.end], e.message.clone())
        })
        .collect()
}

#[test]
fn spreading_a_tag_value_is_refused_at_the_tag_value() {
    let source = "tag Box = Wrap(_)\nf = program(u, w, q) do v0 = if true then Wrap(u) else Wrap(u) done\n v1 = {...v0, k: u}\n v2 = {...q, l: v1}\n v3 = if true then v0 else v2 done\n {l, ...v4} = q done\nf";
    let errors = spanned_errors(source);
    assert_eq!(
        errors[0],
        (
            "v0",
            "`...` copies a record, but this is `Box(a)`".to_string()
        )
    );
}

#[test]
fn a_spread_tag_value_stored_in_a_parameter_gets_one_error() {
    let source = "tag Box = Wrap(_)\nf = program(u, w, q) do v1 = if true then Wrap(w) else Wrap(q) done\n v2 = {...v1, l: true}\n v3 = {...q, l: v2}\n {l, ...v4} = q\n v5 = {...u, l: v3} done\nf";
    let errors = spanned_errors(source);
    assert_eq!(
        errors,
        [(
            "v1",
            "`...` copies a record, but this is `Box(a)`".to_string()
        )]
    );
}
