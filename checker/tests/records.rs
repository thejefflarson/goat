//! Records: field access, spreads, destructuring and rest patterns, and the
//! method-flag errors on a dotted call.

use goat_checker::ErrorKind;

use goat_testkit::turtle::check_with_prelude;
use goat_testkit::{LISTS_AND_PRINT, checks, first_error, type_of};

#[test]
fn records_infer_and_access() {
    assert_eq!(
        type_of(LISTS_AND_PRINT, "{x: 1, y: 2}"),
        "{x: Number, y: Number}"
    );
    assert_eq!(
        type_of(LISTS_AND_PRINT, "p = {x: 1, y: true} p.x"),
        "Number"
    );
    assert_eq!(type_of(LISTS_AND_PRINT, "p = {x: 1, y: true} p.y"), "Bool");
    // nested records
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            "line = {from: {x: 0}, to: {x: 10}} line.to.x"
        ),
        "Number"
    );
}

#[test]
fn record_field_errors() {
    // accessing a field the record does not have
    assert!(!checks(LISTS_AND_PRINT, "p = {x: 1} p.z"));
    // a field used as the wrong type
    assert!(!checks(LISTS_AND_PRINT, "p = {x: 1} p.x + true"));
}

#[test]
fn record_field_access_is_row_polymorphic() {
    // `program(p) do p.x done` accepts any record with an `x` field, so it
    // applies to records of different shapes.
    let src = "getx = program(p) do p.x done \
               a = getx({x: 1, y: 2}) \
               b = getx({x: 9, z: true}) \
               a + b";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "Number");
}

#[test]
fn duplicate_record_labels_are_rejected() {
    let err = first_error(LISTS_AND_PRINT, "{x: 1, x: 2}").message;
    assert!(err.contains("duplicate") && err.contains("`x`"), "{err}");
    assert!(checks(LISTS_AND_PRINT, "{x: 1, y: 2}"));
}

#[test]
fn missing_field_is_reported_as_missing() {
    assert_eq!(
        first_error(LISTS_AND_PRINT, "{x: 1}.y").message,
        "record is missing field `y`"
    );
}

#[test]
fn spread_adds_a_field() {
    let src = "p = {x: 1} {...p, y: true}";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "{x: Number, y: Bool}");
    assert_eq!(type_of(LISTS_AND_PRINT, "p = {x: 1} {...p}"), "{x: Number}");
}

#[test]
fn spread_override_updates_the_field_and_keeps_its_type() {
    let same = "p = {x: 1, y: 2} {...p, x: 5}";
    assert_eq!(type_of(LISTS_AND_PRINT, same), "{x: Number, y: Number}");
    let changed = first_error(LISTS_AND_PRINT, "p = {x: 1, y: 2} {...p, x: \"one\"}");
    assert_eq!(
        changed.message,
        "`x` is a `Number` in `p`, and `{...p, x: …}` keeps each field's type, so `x` can't become a `String`. To keep the text too, give it its own field, like `x_text`."
    );
    let later = first_error(LISTS_AND_PRINT, "p = {x: 1} q = {...p, x: true} q.x");
    assert!(
        later.message.contains("can't become a `Bool`"),
        "{}",
        later.message
    );
}

#[test]
fn spread_of_an_unknown_record_stays_polymorphic_in_the_rest() {
    let src = "bump = program(m) do {...m, x: 1} done \
               a = bump({y: true}) \
               b = bump({x: 4, z: 2}) \
               if a.y then b.x + a.x else 0 done";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "Number");
}

#[test]
fn spread_update_of_a_field_it_reads_can_recurse() {
    let src = "countdown = program(s) do \
                 if s.n < 1 then s else countdown({...s, n: s.n - 1}) done done \
               countdown({n: 3, label: true}).label";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "Bool");
}

#[test]
fn spread_needs_a_record_and_mentions_what_it_got() {
    let err = first_error(LISTS_AND_PRINT, "{...3, x: 1}");
    assert!(err.message.contains("copies a record"), "{}", err.message);
    assert!(err.message.contains("Number"), "{}", err.message);
    assert_eq!((err.span.start, err.span.end), (4, 5));
}

#[test]
fn two_spreads_cannot_merge() {
    let src = "a = {x: 1} b = {y: 2} {...a, ...b}";
    let err = first_error(LISTS_AND_PRINT, src);
    assert!(
        err.message
            .contains("can't merge two records of unknown shape here"),
        "{}",
        err.message
    );
    assert_eq!(&src[err.span.start..err.span.end], "...b");
    assert!(!checks(LISTS_AND_PRINT, "a = {x: 1} {...a, x: 2, ...a}"));
}

#[test]
fn a_spread_must_come_first() {
    let src = "a = {x: 1} {y: 2, ...a}";
    let err = first_error(LISTS_AND_PRINT, src);
    assert!(err.message.contains("must come first"), "{}", err.message);
    assert_eq!(&src[err.span.start..err.span.end], "...a");
}

#[test]
fn spread_keeps_duplicate_field_detection() {
    let err = first_error(LISTS_AND_PRINT, "a = {x: 1} {...a, y: 1, y: 2}");
    assert!(
        err.message.contains("duplicate field `y`"),
        "{}",
        err.message
    );
}

#[test]
fn destructuring_binds_each_field() {
    let src = "point = {x: 1, y: true} {x, y} = point if y then x else 0 done";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "Number");
    assert_eq!(
        type_of(LISTS_AND_PRINT, "{x} = {x: 1, y: true}  x"),
        "Number"
    );
    assert_eq!(type_of(LISTS_AND_PRINT, "{x, y} = {x: 1, y: true}"), "Bool");
}

#[test]
fn destructuring_accepts_any_record_with_at_least_those_fields() {
    let src = "norm = program(p) do {x, y} = p x + y done \
               norm({x: 1, y: 2}) + norm({a: 0, x: 3, y: 4, z: true})";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "Number");
}

#[test]
fn destructuring_a_missing_field_points_at_the_name() {
    let src = "p = {x: 1} {x, z} = p x";
    let err = first_error(LISTS_AND_PRINT, src);
    assert!(err.message.contains("missing field `z`"), "{}", err.message);
    assert_eq!(&src[err.span.start..err.span.end], "z");
}

#[test]
fn destructured_names_scope_over_the_rest_and_shadow() {
    assert_eq!(
        type_of(LISTS_AND_PRINT, "{x} = {x: 1} {x} = {x: true} x"),
        "Bool"
    );
    assert!(!checks(
        LISTS_AND_PRINT,
        "f = program(p) do {x} = p x done x"
    ));
    let err = first_error(LISTS_AND_PRINT, "p = {x: 1} {x, x} = p x");
    assert!(
        err.message.contains("duplicate name `x`"),
        "{}",
        err.message
    );
}

#[test]
fn parameter_destructuring() {
    let src = "norm = program({x, y}) do x * x + y * y done \
               norm({x: 3, y: 4})";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "Number");
    let mixed = "f = program(a, {x}, b) do a + x + b done f(1, {x: 2, q: true}, 3)";
    assert_eq!(type_of(LISTS_AND_PRINT, mixed), "Number");
    let err = first_error(LISTS_AND_PRINT, "f = program({x}) do x done f({y: 1})");
    assert!(err.message.contains("`x`"), "{}", err.message);
    let dup = first_error(LISTS_AND_PRINT, "f = program(x, {x}) do x done");
    assert!(
        dup.message.contains("duplicate parameter `x`"),
        "{}",
        dup.message
    );
}

#[test]
fn rest_binds_the_record_without_the_named_fields() {
    let src = "{x, ...rest} = {x: 1, y: true, z: 2} rest";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "{y: Bool, z: Number}");
    let all = "{x, y, ...rest} = {x: 1, y: true} rest";
    assert_eq!(type_of(LISTS_AND_PRINT, all), "{}");
    assert_eq!(
        type_of(LISTS_AND_PRINT, "{...rest} = {x: 1} rest"),
        "{x: Number}"
    );
    let param = "drop = program({x, ...r}) do r done drop({x: 1, y: true})";
    assert_eq!(type_of(LISTS_AND_PRINT, param), "{y: Bool}");
}

#[test]
fn rest_needs_the_removed_fields() {
    let err = first_error(LISTS_AND_PRINT, "{x, y, ...rest} = {x: 1} rest");
    assert!(err.message.contains("`y`"), "{}", err.message);
}

#[test]
fn rest_after_a_spread_update_names_each_label_once() {
    let bump = "bump = program(m) do {...m, x: 1} done \
                drop = program({x, ...r}) do r done ";
    assert_eq!(
        type_of(LISTS_AND_PRINT, &format!("{bump} drop(bump({{y: 2}}))")),
        "{y: Number}"
    );
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            &format!("{bump} drop(bump({{x: 3, y: 2}}))")
        ),
        "{y: Number}"
    );
    let err = first_error(
        LISTS_AND_PRINT,
        &format!("{bump} drop(bump({{x: \"s\", y: 2}}))"),
    );
    assert!(err.message.contains("mismatch"), "{}", err.message);
}

#[test]
fn method_flag_errors_carry_their_kind_and_type_errors_do_not() {
    let kind = |source: &str| {
        check_with_prelude(LISTS_AND_PRINT, source)
            .err()
            .map(|errors| errors[0].kind)
    };
    let plain_dot = "pair = {first: program(a, b) do a done}\npair.first(1)";
    let method_take = "ball = {x: 1, get: program(self) do self.x done}\nball::get()";
    let data_take = "r = {x: 1}\nr::x";
    let mismatch = "{a: 1}.b";
    assert_eq!(kind(plain_dot), Some(ErrorKind::MethodFlag));
    assert_eq!(kind(method_take), Some(ErrorKind::MethodFlag));
    assert_eq!(kind(data_take), Some(ErrorKind::MethodFlag));
    assert_eq!(kind(mismatch), Some(ErrorKind::MissingField));
}
