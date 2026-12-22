//! Certified acceptance (ADR 0045): every accepted example is exported to a certificate and
//! verified by `goat_cert`, and the programs the calculus has no rule for are pinned by count.

use goat_checker::export::{Failure, certify};
use goat_testkit::turtle::check;
use std::path::Path;

fn certified(source: &str) -> Result<(), Failure> {
    certify(&check(source).expect("the program is accepted"))
}

#[test]
fn programs_without_a_builtin_certify() {
    for source in [
        "1 + 2",
        "x = 1\nx + 1",
        "id = program(a) do a done\nid(1) + (if id(true) then 1 else 2 done)",
        "f = program(a, b) do a + b done\nf(1, 2.5)",
        "{x: 1, y: 2}.x",
        "p = {x: 1}\n{...p, x: 3}.x",
        "tag Maybe = Nothing | Just(_)\nmatch Just(1) do Just(v) then v Nothing then 0 done",
        "fact = program(n) do if n < 2 then 1 else n * fact(n - 1) done done\nfact(5)",
        "program() do 1 done()",
    ] {
        if let Err(failure) = certified(source) {
            panic!("{source:?} does not certify: {failure}");
        }
    }
}

#[test]
fn programs_that_print_certify() {
    for source in [
        "print(1)",
        "print({x: 1, y: [2, 3]})",
        "tag Color = Red | Green\nRed",
        "tag Shape = Disc(Number) | Block(Int, Int)\nprint(Block(1, 2))",
        "describe([1, 2])",
    ] {
        if let Err(failure) = certified(source) {
            panic!("{source:?} does not certify: {failure}");
        }
    }
}

#[test]
fn a_tag_with_a_payload_of_a_compound_type_is_a_group_parameter() {
    let source = "tag Pair = Both([Int]) | Neither\nmatch Both([1]) do Both(xs) then xs Neither then [] done";
    if let Err(failure) = certified(source) {
        panic!("{source:?} does not certify: {failure}");
    }
}

#[test]
fn host_tags_certify() {
    for source in [
        "Circle",
        "Circle(5)",
        "x = Circle\nmatch Tick(1) do Tick(r) then r done",
        "match Tick(1) do Tick(r) then r PointerUp(p) then p.x else 0 done",
        "Line({x1: 0, y1: 0, x2: 1, y2: 1})",
        "Line(1, 2, 3, 4, \"red\")",
        "[Line({x1: 0, y1: 0, x2: 1, y2: 1, color: \"red\"})]",
        "draw = program(model) do [Line({x1: 0, y1: 0, x2: model.x, y2: 0, color: \"red\"})] done",
    ] {
        if let Err(failure) = certified(source) {
            panic!("{source:?} does not certify: {failure}");
        }
    }
}

fn assert_certifies(sources: &[&str]) {
    for source in sources {
        if let Err(failure) = certified(source) {
            panic!("{source:?} does not certify: {failure}");
        }
    }
}

#[test]
fn a_rest_pattern_with_no_fields_certifies() {
    assert_certifies(&["{...rest} = {x: 1}\nrest.x"]);
}

#[test]
fn a_function_called_before_its_binding_certifies() {
    assert_certifies(&["g = program() do 0 done\nm = 5\nx = f()\nf = program() do m done\nx"]);
}

#[test]
fn several_names_against_one_slot_certify() {
    assert_certifies(&[
        "tag Pair(_)\nmatch Pair(1, true) do Pair(a, b) then if b then a else 0 done done",
    ]);
}

#[test]
fn one_name_against_several_slots_is_the_whole_payload() {
    assert_certifies(&[
        "tag T = Pair(Number, Bool)\nmatch Pair(4, true) do Pair(p) then p == p done",
    ]);
}

#[test]
fn a_parameter_only_inside_a_compound_slot_certifies() {
    assert_certifies(&["tag Bag([_])\nBag([1, 2])"]);
}

#[test]
fn a_numeral_of_any_size_certifies() {
    assert_certifies(&["9223372036854775807", "x = 1073741824\nx + x"]);
}

#[test]
fn an_operator_on_records_tags_lists_and_foreign_values_certifies() {
    assert_certifies(&[
        "{x: 1, y: 2} + {x: 10, y: 20} * {x: 2, y: 2}",
        "{x: 7} // {x: 2} % {x: 2}",
        "[1, 2] == [1, 3]",
        "{a: [\"goat\"], b: true} <= {a: [], b: false}",
        "tag Size = Small | Large\nSmall < Large",
        "image = foreign type \"canvas\" \"image\"\nload = foreign \"canvas\" \"load_image\" (String) -> image\nload(\"a\") == load(\"b\")",
    ]);
}

#[test]
fn an_open_variant_used_at_two_tag_sets_does_not_certify() {
    let source = "s = Tick(5)\nnarrow = program(v) do match v do Tick(r) then r done done\nwide = program(v) do match v do Tick(r) then r PointerUp(p) then p.x done done\nnarrow(s) + wide(s)";
    assert!(matches!(certified(source), Err(Failure::Verify(_))));
}

#[test]
fn the_examples_certify_by_count() {
    let mut dir: Vec<_> =
        std::fs::read_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples"))
            .unwrap()
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|e| e == "goat"))
            .collect();
    dir.sort();
    let (mut accepted, mut ok, mut gap, mut other) = (0, 0, 0, 0);
    for path in dir {
        let source = std::fs::read_to_string(path).unwrap();
        let Ok(checked) = check(&source) else {
            continue;
        };
        accepted += 1;
        match certify(&checked) {
            Ok(()) => ok += 1,
            Err(Failure::Gap(_) | Failure::Recursive(_)) => gap += 1,
            Err(_) => other += 1,
        }
    }
    assert_eq!((accepted, ok, gap, other), PINNED_EXAMPLES);
}

/// accepted, certified, no rule or recursive type, and any other failure.
const PINNED_EXAMPLES: (usize, usize, usize, usize) = (40, 34, 6, 0);
