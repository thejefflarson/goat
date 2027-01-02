//! Each arm of a `match` on list patterns is lowered once however many lengths
//! run it, so a program's size never multiplies with the nesting of its matches.

use goat_checker::hir::ExprKind;
use goat_checker::hir::walk::for_each_node;
use goat_testkit::turtle::{PRELUDE, check_with_prelude};
use goat_testkit::{errors_of, lowered_root, warnings_of};

const LISTS: &str = "tag List = Empty | Link(_, List)\n";

fn nodes(source: &str) -> usize {
    let root = lowered_root(LISTS, source);
    let mut count = 0;
    for_each_node(&root, &mut |_| count += 1);
    count
}

fn occurrences(source: &str, marker: i64) -> usize {
    let root = lowered_root(LISTS, source);
    let mut count = 0;
    for_each_node(&root, &mut |e| {
        count += usize::from(matches!(e.kind, ExprKind::Int(n) if n == marker));
    });
    count
}

/// `depth` matches, each inside the `...rest` arm of the one around it.
fn nested(depth: usize, names: &str) -> String {
    let mut body = "7".to_string();
    for _ in 0..depth {
        body = format!("match xs do {names} then 0 [...rest] then {body} done");
    }
    format!("f = program(xs) do {body} done")
}

#[test]
fn each_body_is_lowered_once() {
    for source in [
        "f = program(xs) do match xs do [a, b] then 1001 [first, ...rest] then 1002 [] then 1003 done done",
        "f = program(xs) do match xs do [a, b, c] then 1001 [] then 1002 else 1003 done done",
        "f = program(xs) do match xs do [a, b, c, d] then 1001 [a, b] then 1002 [...r] then 1003 done done",
        "f = program(xs) do match xs do [a, b, c] then 1001 [a, ...r] then program() do 1002 done \
         else program() do 1003 done done done",
    ] {
        for marker in 1001..=1003 {
            assert_eq!(occurrences(source, marker), 1, "{marker} in {source}");
        }
    }
}

#[test]
fn nested_matches_grow_by_the_same_amount_at_each_level() {
    let names = "[a, b, c, d, e, f]";
    let sizes: Vec<usize> = (1..=8).map(|depth| nodes(&nested(depth, names))).collect();
    let step = sizes[1] - sizes[0];
    for pair in sizes.windows(2) {
        assert_eq!(pair[1] - pair[0], step, "{sizes:?}");
    }
    assert!(step < 100, "{sizes:?}");
    check_with_prelude(PRELUDE, &nested(8, names)).expect("eight levels are accepted");
}

#[test]
fn a_longer_pattern_grows_the_tree_in_proportion() {
    let size = |items: usize| {
        let names: Vec<String> = (0..items).map(|i| format!("a{i}")).collect();
        nodes(&nested(1, &format!("[{}]", names.join(", "))))
    };
    assert_eq!(size(40) - size(20), size(60) - size(40));
}

#[test]
fn thousands_of_destructurings_are_accepted() {
    let functions: String = (0..4100)
        .map(|i| format!("f{i} = program(xs) do [a] = xs a done;\n"))
        .collect();
    check_with_prelude(PRELUDE, &format!("{functions}f0([1])")).expect("no limit on patterns");
}

#[test]
fn a_shared_arm_may_use_a_question_mark() {
    check_with_prelude(
        PRELUDE,
        "f = program(xs, o) do match xs do [a, b] then Some(a + b) \
         [a, ...r] then Some(a + o?) else Some(o?) done done f([1], Some(2))",
    )
    .expect("checks");
}

#[test]
fn a_mistake_in_a_shared_arm_is_reported_once() {
    for (source, expected) in [
        (
            "f = program(xs) do match xs do [a, b] then 1 [a, ...r] then nope [] then 2 done done",
            "unknown name `nope`",
        ),
        (
            "f = program(xs) do match xs do [a, b] then 1 [a, ...r] then 1 + \"x\" [] then 2 done done",
            "`+` adds numbers",
        ),
        (
            "f = program(xs) do match xs do [a] then 1 else \"x\" done done",
            "type mismatch: expected `Number`, found `String`",
        ),
        (
            "f = program(xs) do match xs do [a, b] then 1 [a, ...r] then \"x\" [] then 2 done done",
            "type mismatch: expected `Number`, found `String`",
        ),
        (
            "x = 5 match x do [a, b] then 1 [first, ...rest] then 2 [] then 3 done",
            "`match` needs a value built from tags",
        ),
    ] {
        let errors = errors_of(PRELUDE, source);
        assert_eq!(errors.len(), 1, "{source}: {errors:?}");
        assert!(
            format!("{errors:?}").contains(&expected.replace('"', "\\\"")),
            "{errors:?}"
        );
    }
}

#[test]
fn an_arm_no_list_reaches_is_reported_once() {
    let source =
        "f = program(xs) do match xs do [...r] then 1 [a, b] then nope [] then 2 done done";
    let errors = format!("{:?}", errors_of(PRELUDE, source));
    assert_eq!(
        errors.matches("this arm never matches").count(),
        2,
        "{errors}"
    );
    assert_eq!(errors.matches("unknown name `nope`").count(), 1, "{errors}");
}

#[test]
fn list_parameters_around_a_shared_arm_check_without_warnings() {
    let source = "f = program([x, ...y], n) do match y do [a, b] then a + n [a, ...r] then a \
                  [] then x done done f([1, 2], 3)";
    assert!(warnings_of(PRELUDE, source).is_empty());
}

#[test]
fn a_question_mark_in_a_shared_arm_types_as_one_written_once() {
    let source = "f = program(xs, o) do v = match xs do [a, b, c] then 1 \
                  [...r] then match r do [a, b, c] then 7 else match xs do [a] then o? \
                  [a, b, c] then 7 [...r] then o? done done done; Some(v) done f([1], Some(2))";
    check_with_prelude(PRELUDE, source).expect("every arm answers a number");
}

/// An arm for every length from 1 below `longest`, each naming every item and
/// using the first, between `first` and `last`.
fn every_length(first: &str, longest: usize, last: &str) -> String {
    let arms: String = (1..longest)
        .map(|length| format!("{} then a0 ", pattern(length, "")))
        .collect();
    format!("f = program(xs) do match xs do {first} {arms}{last} done done")
}

fn pattern(length: usize, rest: &str) -> String {
    let names: Vec<String> = (0..length).map(|i| format!("a{i}")).collect();
    format!("[{}{rest}]", names.join(", "))
}

/// A match no arm of which two lengths run, and one whose `else` takes both the
/// empty list and every list too long.
#[test]
fn a_shared_arm_adds_little_to_the_arms_around_it() {
    for longest in [20, 60] {
        let catch_all = format!("{} then 7", pattern(longest, ", ...r"));
        let without = nodes(&every_length("[] then 7", longest, &catch_all));
        let with = nodes(&every_length("", longest, "else 7"));
        assert!(with * 2 < without * 3, "{longest}: {without} then {with}");
    }
}

#[test]
fn arms_of_every_length_and_an_else_grow_with_the_source() {
    let per_byte = |longest: usize| {
        let source = every_length("", longest, "else 7");
        nodes(&source) as f64 / source.len() as f64
    };
    let (small, large) = (per_byte(20), per_byte(80));
    assert!(large < small * 1.1, "{small} then {large}");
}
