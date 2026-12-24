//! Tag declarations, groups and `match`: what checks, what each arm types to,
//! and where a missing or stray tag is reported.

use goat_testkit::turtle::check_with_prelude;
use goat_testkit::{
    LISTS_AND_PRINT, accepted, checks, errors_of, first_error, spanned_error, type_of, warnings_of,
};

const SHAPE: &str = "tag Shape = Disc(Number) | Square(Number) | Dot ";

#[test]
fn a_grouped_match_covering_every_tag_needs_no_else() {
    let src = format!(
        "{SHAPE} area = program(s) do match s do \
           Disc(r) then r Square(w) then w * w Dot then 0 done done \
         area(Disc(2))"
    );
    assert_eq!(type_of(LISTS_AND_PRINT, &src), "Number");
}

#[test]
fn a_grouped_tag_builds_the_closed_group() {
    let ty = type_of(LISTS_AND_PRINT, &format!("{SHAPE} Dot"));
    assert_eq!(ty, "[Disc: Number, Square: Number, Dot]");
}

#[test]
fn a_grouped_match_missing_a_tag_is_a_spanned_error() {
    let src = format!("{SHAPE} match Dot do Disc(r) then r Square(w) then w done");
    let (message, text) = spanned_error(LISTS_AND_PRINT, &src);
    assert!(message.contains("doesn't handle `Dot`"), "{message}");
    assert_eq!(text, "Dot");
}

#[test]
fn a_number_or_string_literal_match_with_else_checks() {
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            "f = program(n) do match n do 0 then 10 1 then 20 else 30 done done f(1)"
        ),
        "Number"
    );
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            "match \"go\" do \"go\" then 1 \"stop\" then 2 else 3 done"
        ),
        "Number"
    );
}

#[test]
fn a_bool_match_covering_both_values_needs_no_else() {
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            "match 1 < 2 do true then 1 false then 2 done"
        ),
        "Number"
    );
}

#[test]
fn a_literal_match_without_else_is_a_spanned_error() {
    for src in [
        "match 1 do 0 then 1 done",
        "match \"a\" do \"a\" then 1 done",
        "match 1 < 2 do true then 1 done",
        "match 1 < 2 do true then 1 true then 2 done",
    ] {
        let (message, text) = spanned_error(LISTS_AND_PRINT, src);
        assert!(message.contains("needs an `else`"), "{message}");
        assert!(src.contains(&text), "{text}");
    }
}

#[test]
fn a_match_mixing_scalar_types_is_a_spanned_error() {
    let (message, text) = spanned_error(
        LISTS_AND_PRINT,
        "match 1 do 0 then 1 \"a\" then 2 else 3 done",
    );
    assert!(message.contains("different types"), "{message}");
    assert_eq!(text, "\"a\"");
    let (message, _) = spanned_error(
        LISTS_AND_PRINT,
        "tag A match A do A then 1 2 then 2 else 3 done",
    );
    assert!(message.contains("can't mix"), "{message}");
}

#[test]
fn a_literal_arm_of_the_wrong_type_for_the_scrutinee_is_an_error() {
    let err = first_error(LISTS_AND_PRINT, "match 1 do \"a\" then 1 else 2 done").message;
    assert!(err.contains("type mismatch"), "{err}");
}

#[test]
fn tag_and_list_matches_keep_their_single_type_rule() {
    let err = first_error(
        LISTS_AND_PRINT,
        "tag A match A do A then 1 [] then 2 else 3 done",
    )
    .message;
    assert!(err.contains("can't mix"), "{err}");
    let err = first_error(
        LISTS_AND_PRINT,
        "match [] do [] then 1 A then 2 else 3 done",
    )
    .message;
    assert!(err.contains("can't mix"), "{err}");
}

#[test]
fn a_match_pins_its_scrutinee_and_misses_a_tag_at_the_match() {
    let src = "tag Light = Red | Green f = program(l) do match l do Red then 1 done done f";
    let (message, text) = spanned_error(LISTS_AND_PRINT, src);
    assert!(message.contains("doesn't handle `Green`"), "{message}");
    assert_eq!(text, "l");
}

#[test]
fn a_pinned_match_takes_the_whole_group_without_a_call() {
    let src =
        "tag Light = Red | Green f = program(l) do match l do Red then 1 Green then 2 done done f";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "([Red, Green]) -> Number");
    let src = "tag Light = Red | Green f = program(l) do match l do Red then 1 else 2 done done f";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "([Red, Green]) -> Number");
}

#[test]
fn arms_from_different_groups_are_reported_at_the_offending_tag() {
    let src = "tag Disc tag Box area = program(s) do match s do Disc then 1 Box then 2 done done";
    let (message, text) = spanned_error(LISTS_AND_PRINT, src);
    assert!(
        message.contains("`Box` isn't in the same group as `Disc`"),
        "{message}"
    );
    assert_eq!(text, "Box");
}

#[test]
fn an_else_after_every_tag_warns() {
    let src = "tag Ping f = program(p) do match p do Ping then 1 else 2 done done f(Ping)";
    let warnings = warnings_of(LISTS_AND_PRINT, src);
    assert_eq!(warnings.len(), 1, "{warnings:?}");
    assert_eq!(
        warnings[0].message,
        "`else` can't happen here; `Ping` is the only tag"
    );
    assert_eq!(&src[warnings[0].span.start..warnings[0].span.end], "2");
    let src =
        format!("{SHAPE} match Dot do Disc(r) then r Square(w) then w Dot then 0 else 1 done");
    let warnings = warnings_of(LISTS_AND_PRINT, &src);
    assert_eq!(warnings.len(), 1, "{warnings:?}");
    assert!(warnings[0].message.contains("every tag"), "{warnings:?}");
    let partial = warnings_of(
        LISTS_AND_PRINT,
        &format!("{SHAPE} match Dot do Disc(r) then r else 1 done"),
    );
    assert!(
        partial.iter().all(|w| !w.message.contains("`else`")),
        "{partial:?}"
    );
}

#[test]
fn a_grouped_match_may_still_have_an_else() {
    let src = format!("{SHAPE} match Dot do Disc(r) then r else 0 done");
    assert_eq!(type_of(LISTS_AND_PRINT, &src), "Number");
}

#[test]
fn an_arm_for_a_tag_outside_the_group_is_an_error() {
    let src = format!("{SHAPE} tag Stray match Dot do Stray then 1 else 0 done");
    let err = first_error(LISTS_AND_PRINT, &src).message;
    assert!(err.contains("matches `Stray`"), "{err}");
}

#[test]
fn a_grouped_payload_is_checked_against_the_declaration() {
    let (message, text) = spanned_error(LISTS_AND_PRINT, &format!("{SHAPE} Disc(\"big\")"));
    assert!(message.contains("Number"), "{message}");
    assert_eq!(text, "Disc(\"big\")");
}

#[test]
fn a_tag_in_two_groups_is_a_spanned_duplicate_error() {
    for src in [
        "tag A | B tag B | C 1",
        "tag A | A 1",
        "tag Pale | Full tag Full | Stop 1",
    ] {
        let (message, text) = spanned_error(LISTS_AND_PRINT, src);
        assert!(message.starts_with("duplicate tag"), "{src}: {message}");
        assert!(["B", "A", "Full"].contains(&text.as_str()), "{text}");
    }
}

#[test]
fn a_tag_the_host_provides_may_not_be_declared_again() {
    for (src, name) in [
        ("tag Circle 1", "Circle"),
        ("tag Tick | Tock 1", "Tick"),
        ("tag Light = Up | Stop 1", "Up"),
    ] {
        let (message, text) = spanned_error(LISTS_AND_PRINT, src);
        assert!(
            message.starts_with(&format!("`{name}` is a tag the host already provides")),
            "{src}: {message}"
        );
        assert!(message.contains("pick another name"), "{message}");
        assert_eq!(text, name);
    }
}

#[test]
fn a_flat_tag_may_not_join_a_group() {
    let (message, text) = spanned_error(LISTS_AND_PRINT, "tag A tag B | A 1");
    assert!(message.starts_with("duplicate tag `A`"), "{message}");
    assert_eq!(text, "A");
}

#[test]
fn a_recursive_group_is_a_recursive_type() {
    let src = "tag Tree = Leaf | Node({left: Tree, right: Tree}) \
               depth = program(t) do match t do \
                 Leaf then 0 \
                 Node(n) then 1 + depth(n.left) \
               done done \
               depth(Node({left: Node({left: Leaf, right: Leaf}), right: Leaf}))";
    let checked = accepted(LISTS_AND_PRINT, src);
    assert_eq!(checked.typed.root_ty.to_string(), "Number");
    let tree = type_of(
        LISTS_AND_PRINT,
        "tag Tree = Leaf | Node({left: Tree, right: Tree}) Leaf",
    );
    assert!(tree.starts_with("μ"), "{tree}");
}

#[test]
fn a_recursive_group_rejects_a_payload_of_the_wrong_shape() {
    let src = "tag Tree = Leaf | Node({left: Tree, right: Tree}) Node({left: 1, right: Leaf})";
    assert!(!checks(LISTS_AND_PRINT, src));
}

#[test]
fn a_payload_naming_an_unknown_type_is_a_spanned_error() {
    let (message, text) = spanned_error(LISTS_AND_PRINT, "tag Box(Widget) 1");
    assert!(
        message.contains("a tag payload can't be `Widget`"),
        "{message}"
    );
    assert_eq!(text, "Widget");
    let (message, _) = spanned_error(LISTS_AND_PRINT, "tag Fun((Number) -> Number) 1");
    assert!(message.contains("a function"), "{message}");
    assert!(checks(
        LISTS_AND_PRINT,
        "tag Bag(Number, [Number]) | Nothing 1"
    ));
    assert!(checks(LISTS_AND_PRINT, "tag Bag([_]) Bag([1, 2])"));
}

#[test]
fn several_payload_types_make_a_record_payload() {
    let src = "tag Pair(Number, String) | Nothing match Pair(1, \"a\") do \
                 Pair(n, s) then n Nothing then 0 done";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "Number");
}

#[test]
fn a_lone_tag_matched_with_an_else_checks() {
    let src = "tag A tag B match A do A then 1 else 2 done";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "Number");
}

#[test]
fn match_binders_record_their_types() {
    let checked = accepted(
        LISTS_AND_PRINT,
        "length = program(xs) do match xs do Empty then 0 \
         Link(first, rest) then 1 + length(rest) done done length(Link(1, Empty))",
    );
    let mut types: Vec<String> = checked
        .typed
        .binder_types
        .values()
        .map(|t| t.to_string())
        .collect();
    types.sort();
    assert_eq!(types.len(), 2);
    assert!(types.iter().any(|t| t.starts_with("μt")), "{types:?}");
    assert!(types.iter().any(|t| !t.starts_with("μt")), "{types:?}");
}

#[test]
fn a_pattern_head_must_be_a_declared_tag() {
    let src = "match Empty do Dow then 1 else 0 done";
    let errors = errors_of(LISTS_AND_PRINT, src);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].message.starts_with("unknown tag `Dow`"));
    assert!(errors[0].message.contains("did you mean `Down`?"));
    assert_eq!(&src[errors[0].span.start..errors[0].span.end], "Dow");
}

#[test]
fn constructing_an_undeclared_tag_is_an_unknown_name() {
    let errors = errors_of(LISTS_AND_PRINT, "Ball(5)");
    assert_eq!(errors[0].message, "unknown name `Ball`");
    let errors = errors_of(LISTS_AND_PRINT, "tag Ball(_) ball(5)");
    assert!(errors[0].message.contains("did you mean the tag `Ball`?"));
}

#[test]
fn capitalization_does_not_decide_what_a_tag_is() {
    assert_eq!(type_of(LISTS_AND_PRINT, "tag up(_) up(1)"), "[up: Number]");
    assert_eq!(type_of(LISTS_AND_PRINT, "tag A tag B 1"), "Number");
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            "tag a | b match b do a then 1 b then 2 done"
        ),
        "Number"
    );
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            "tag Foo(_) f = program(Foo) do Foo(1) done f(program(x) do x done)"
        ),
        "Number"
    );
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            "tag Foo(_) Foo = program(x) do x done Foo(2)"
        ),
        "Number"
    );
}

#[test]
fn tag_is_reserved_only_as_a_whole_word() {
    assert_eq!(type_of(LISTS_AND_PRINT, "tagline = 1 tagline"), "Number");
    assert!(!checks(LISTS_AND_PRINT, "tag = 1 tag"));
}

#[test]
fn a_tag_declared_in_the_prelude_is_in_scope_for_the_program() {
    let checked = check_with_prelude("tag Mine", "Mine").expect("checks");
    assert_eq!(checked.typed.root_ty.to_string(), "[Mine]");
    assert!(check_with_prelude("", "Mine").is_err());
}

#[test]
fn constructing_a_lone_tag_gives_its_closed_group_of_one() {
    assert_eq!(
        type_of(LISTS_AND_PRINT, "tag Ring(_) Ring(5)"),
        "[Ring: Number]"
    );
    assert_eq!(type_of(LISTS_AND_PRINT, "tag Ring Ring"), "[Ring]");
    assert_eq!(
        type_of(LISTS_AND_PRINT, "tag Ring(_) Ring(\"a\")"),
        "[Ring: String]"
    );
}

#[test]
fn the_list_tags_build_the_closed_list() {
    let empty = type_of(LISTS_AND_PRINT, "Empty");
    assert!(
        empty.starts_with("μt") && empty.contains("[Empty, Link: {0: t"),
        "{empty}"
    );
    let link = type_of(LISTS_AND_PRINT, "Link(1, Empty)");
    assert!(
        link.starts_with("μt") && link.contains("[Empty, Link: {0: Number, 1: t"),
        "{link}"
    );
}

#[test]
fn a_list_and_a_lone_tag_are_different_types() {
    let err = first_error(
        LISTS_AND_PRINT,
        "tag Stop if true then [1, 2] else Stop done",
    )
    .message;
    assert!(err.contains("not allowed here"), "{err}");
}

#[test]
fn two_lone_tags_are_different_types() {
    let err = first_error(
        LISTS_AND_PRINT,
        "tag Ping tag Pong if true then Ping else Pong done",
    )
    .message;
    assert!(err.contains("not allowed here"), "{err}");
    assert!(checks(
        LISTS_AND_PRINT,
        "tag Ping | Pong if true then Ping else Pong done"
    ));
}

#[test]
fn a_list_tag_matches_no_other_tag() {
    let err = first_error(
        LISTS_AND_PRINT,
        "tag Full match Empty do Empty then true Full then false done",
    )
    .message;
    assert!(err.contains("`Full`"), "{err}");
}

#[test]
fn branches_building_tags_of_one_group_have_the_whole_group_type() {
    let src = "tag Ring(_) | Square(_) if true then Ring(1) else Square(2) done";
    assert_eq!(
        type_of(LISTS_AND_PRINT, src),
        "[Ring: Number, Square: Number]"
    );
}

#[test]
fn match_types_to_its_arm_bodies() {
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            "tag Ring(_) match Ring(5) do Ring(r) then r else 0 done"
        ),
        "Number"
    );
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            "tag Full | Done match Full do Full then true Done then false done"
        ),
        "Bool"
    );
}

#[test]
fn match_without_else_closes_the_row() {
    let src = "tag Ring(_) | Square(_) area = program(s) do match s do Ring(r) then r * 2 Square(w) then w * 2 done done area";
    assert_eq!(
        type_of(LISTS_AND_PRINT, src),
        "([Ring: Number, Square: Number]) -> Number"
    );
}

#[test]
fn match_with_else_still_pins_the_scrutinee_to_the_group() {
    let src = "tag Ring(_) | Square(_) area = program(s) do match s do Ring(r) then r * 2 else 0 done done area";
    let ty = type_of(LISTS_AND_PRINT, src);
    assert!(ty.starts_with("([Ring: Number, Square"), "{ty}");
    assert!(!ty.contains('|'), "{ty}");
}

#[test]
fn a_group_value_fits_a_closed_match_but_a_stranger_does_not() {
    let area = "tag Ring(_) | Square(_) area = program(s) do match s do Ring(r) then r Square(w) then w done done ";
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            &format!("tag Triangle(_) {area} area(Ring(1))")
        ),
        "Number"
    );
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            &format!("tag Triangle(_) {area} area(Square(1))")
        ),
        "Number"
    );
    let err = first_error(
        LISTS_AND_PRINT,
        &format!("tag Triangle(_) {area} area(Triangle(1))"),
    )
    .message;
    assert!(err.contains("`Triangle`"), "{err}");
}

#[test]
fn closed_row_flows_through_an_else_free_match() {
    let src = "tag A | B pick = program(s) do match s do A then 1 B then 2 done done \
               x = pick(A) y = pick(B) x + y";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "Number");
}

#[test]
fn arm_bodies_must_agree() {
    let err = first_error(
        LISTS_AND_PRINT,
        "tag Ring(_) match Ring(5) do Ring(r) then r else true done",
    )
    .message;
    assert!(err.contains("type mismatch"), "{err}");
    let err = first_error(
        LISTS_AND_PRINT,
        "tag Ring(_) | Square(_) match Ring(5) do Ring(r) then r Square(w) then true done",
    )
    .message;
    assert!(err.contains("type mismatch"), "{err}");
}

#[test]
fn match_missing_a_tag_is_an_error() {
    let err = first_error(
        LISTS_AND_PRINT,
        "tag Ring(_) | Square(_) match Ring(1) do Square(w) then w done",
    )
    .message;
    assert!(err.contains("doesn't handle `Ring`"), "{err}");
    let src = "tag A | B f = program(s) do \
                 first = match s do A then 1 B then 2 done \
                 match s do A then 1 done \
               done";
    let err = first_error(LISTS_AND_PRINT, src).message;
    assert!(err.contains("doesn't handle `B`"), "{err}");
}

#[test]
fn match_arm_for_an_impossible_tag_is_an_error() {
    let src = "tag A | B tag C f = program(s) do \
                 first = match s do A then 1 B then 2 done \
                 match s do C then 3 else 4 done \
               done";
    let err = first_error(LISTS_AND_PRINT, src).message;
    assert!(err.contains("matches `C`"), "{err}");
    assert!(err.contains("`A` or `B`"), "{err}");
}

#[test]
fn duplicate_arm_is_an_error() {
    let err = first_error(
        LISTS_AND_PRINT,
        "tag A match A do A then 1 A then 2 else 3 done",
    )
    .message;
    assert!(err.contains("repeats `A`"), "{err}");
}

#[test]
fn match_on_a_non_variant_is_an_error() {
    let err = first_error(LISTS_AND_PRINT, "tag A match 1 do A then 0 else 1 done").message;
    assert!(err.contains("built from tags"), "{err}");
}

#[test]
fn payload_mismatch_between_construction_and_pattern_is_an_error() {
    let err = first_error(
        LISTS_AND_PRINT,
        "tag Ring(_) match Ring(5) do Ring then 0 else 1 done",
    )
    .message;
    assert_eq!(err, "`Ring` takes a value: write `Ring(…)`");
    let err = first_error(
        LISTS_AND_PRINT,
        "tag Ring(_) match Ring(5) do Ring(a) then a + true else 1 done",
    )
    .message;
    assert!(err.contains("type mismatch"), "{err}");
}

#[test]
fn a_bare_tag_given_a_payload_says_it_has_no_value() {
    let want = "`A` has no value: write `A`, or declare it `A(_)`";
    let src = "tag A | B x = if true then A else A(1) done x";
    assert_eq!(first_error(LISTS_AND_PRINT, src).message, want);
    let Err(errors) = check_with_prelude(LISTS_AND_PRINT, src) else {
        panic!("expected an error");
    };
    assert_eq!(&src[errors[0].span.start..errors[0].span.end], "A(1)");

    let src = "tag A | B match A do A(x) then 1 else 2 done";
    assert_eq!(first_error(LISTS_AND_PRINT, src).message, want);
    let Err(errors) = check_with_prelude(LISTS_AND_PRINT, src) else {
        panic!("expected an error");
    };
    assert_eq!(&src[errors[0].span.start..errors[0].span.end], "A(x)");

    let src = "tag A | B match A do A(x, y) then 1 else 2 done";
    assert_eq!(first_error(LISTS_AND_PRINT, src).message, want);

    let src = "tag Ping Ping(3)";
    assert_eq!(
        first_error(LISTS_AND_PRINT, src).message,
        "`Ping` has no value: write `Ping`, or declare it `Ping(_)`"
    );
}

#[test]
fn multi_argument_payload_binds_positional_fields() {
    let src = "tag Pair(_) match Pair(1, true) do Pair(a, b) then if b then a else 0 done done";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "Number");
}

#[test]
fn variant_errors_are_spanned() {
    let src = "tag Ring(_) | Square(_) match Ring(1) do Square(w) then w done";
    let Err(errors) = check_with_prelude(LISTS_AND_PRINT, src) else {
        panic!("expected an error");
    };
    assert_eq!(&src[errors[0].span.start..errors[0].span.end], "Ring(1)");
}

#[test]
fn constructed_but_never_matched_tag_warns() {
    let src = "tag Rng(_) | Ring(_) match Rng(5) do Ring(r) then r else 0 done";
    let warnings = warnings_of(LISTS_AND_PRINT, src);
    assert_eq!(warnings.len(), 1);
    assert_eq!(
        warnings[0].message,
        "tag `Rng` is constructed but never matched anywhere"
    );
    assert_eq!(&src[warnings[0].span.start..warnings[0].span.end], "Rng(5)");
}

#[test]
fn matched_tags_do_not_warn_and_each_tag_warns_once() {
    assert!(
        warnings_of(
            LISTS_AND_PRINT,
            "tag Ring(_) match Ring(5) do Ring(r) then r done"
        )
        .is_empty()
    );
    assert!(warnings_of(LISTS_AND_PRINT, "1 + 2").is_empty());
    let warnings = warnings_of(LISTS_AND_PRINT, "tag Oops(_) x = Oops(1) y = Oops(2) 0");
    assert_eq!(warnings.len(), 1);
    assert_eq!(warnings[0].span.start, 16);
}

const WINDOW: &str = "init = {n: 1} \
     update = program(m, event) do match event do Tick(dt) then m else m done done ";

const CIRCLE: &str = "Circle({x: 0, y: 0, r: 5, color: \"red\"})";

fn warned_tags(source: &str) -> Vec<String> {
    warnings_of(goat_testkit::turtle::PRELUDE, source)
        .iter()
        .map(|w| w.message.split('`').nth(1).unwrap().to_string())
        .collect()
}

#[test]
fn a_shape_draw_returns_is_read_by_the_host() {
    let direct = format!("{WINDOW} draw = program(m) do [{CIRCLE}] done");
    assert!(warned_tags(&direct).is_empty());
    let through_a_function =
        format!("dot = program(n) do {CIRCLE} done {WINDOW} draw = program(m) do [dot(m.n)] done");
    assert!(warned_tags(&through_a_function).is_empty());
}

#[test]
fn a_tag_the_host_does_not_read_warns_in_a_window_program() {
    let draw = format!("draw = program(m) do [{CIRCLE}] done");
    for source in [
        format!("tag Rng x = Rng {WINDOW} {draw}"),
        format!("tag Rng {WINDOW} {draw} x = Rng"),
    ] {
        assert_eq!(warned_tags(&source), ["Rng"], "{source}");
    }
}

#[test]
fn a_tag_of_the_programs_own_named_like_another_hosts_shape_warns() {
    let source = format!("tag Dot x = Dot {WINDOW} draw = program(m) do [{CIRCLE}] done");
    assert_eq!(warned_tags(&source), ["Dot"]);
}

#[test]
fn a_shape_no_draw_returns_warns() {
    assert_eq!(warned_tags(&format!("x = {CIRCLE} 0")), ["Circle"]);
    let line = "Line({x1: 0, y1: 0, x2: 1, y2: 1, color: \"red\"})";
    for source in [
        format!("x = {CIRCLE} {WINDOW} draw = program(m) do [{line}] done"),
        format!("{WINDOW} draw = program(m) do [{line}] done x = {CIRCLE}"),
    ] {
        assert_eq!(warned_tags(&source), ["Circle"], "{source}");
    }
}
