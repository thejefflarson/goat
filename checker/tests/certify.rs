//! Certified acceptance (ADR 0045): every accepted example is exported to a certificate and
//! verified by `goat_cert`, and the programs the calculus has no rule for are pinned by count.

use goat_checker::export::{Failure, certify};
use goat_checker::hir::{Expr, ExprKind};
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
    assert_certifies(&[
        "g = program() do 0 done\nm = 5\nx = f()\nf = program() do m done\nx",
        "id = program(a) do a done\nm = 5\nx = f(1)\nf = program(a) do m + id(a) done\n{a: x, b: id(true), c: f(2)}",
    ]);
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

const SPREAD_OF_A_PAYLOAD: &str =
    "tag T = Pair(Bool, Number)\nmatch Pair(true, 4) do Pair(p) then {...p, x: false}.x done";

#[test]
fn a_whole_payload_spread_with_a_named_field_certifies() {
    assert_certifies(&[
        SPREAD_OF_A_PAYLOAD,
        "tag T = Pair(Number, Bool)\nadd = program(r) do {...r, x: \"s\"} done\nmatch Pair(4, true) do Pair(p) then add(p).x done",
        "tag T = Pair(Number, Bool)\nmatch Pair(4, true) do Pair(p) then {...p, x: \"s\"} done",
    ]);
}

fn result_mut(expr: &mut Expr) -> &mut Expr {
    if !matches!(expr.kind, ExprKind::Let { rest: Some(_), .. }) {
        return expr;
    }
    match &mut expr.kind {
        ExprKind::Let {
            rest: Some(rest), ..
        } => result_mut(rest),
        _ => unreachable!("the guard found a binding with a rest"),
    }
}

#[test]
fn a_named_field_read_off_a_whole_payload_does_not_certify_as_a_slot() {
    let mut checked = check(SPREAD_OF_A_PAYLOAD).expect("the program is accepted");
    let ExprKind::Match { arms, .. } = &mut result_mut(&mut checked.root).kind else {
        panic!("the program ends in a match");
    };
    let ExprKind::Field { record, .. } = &mut result_mut(&mut arms[0].body).kind else {
        panic!("the arm reads a field");
    };
    let ExprKind::Spread { base, .. } = &record.kind else {
        panic!("the field is read off a spread");
    };
    *record = base.clone();
    assert!(certify(&checked).is_err(), "`p.x` certified as a slot of p");
}

#[test]
fn a_parameter_only_inside_a_compound_slot_certifies() {
    assert_certifies(&[
        "tag Bag([_])\nBag([1, 2])",
        "tag Bag([_], _)\nmatch Bag([1], \"a\") do Bag(xs, y) then {xs: xs, y: y} done",
        "tag Bag([_])\nwrap = program(x) do Bag([x]) done\nunwrap = program(b) do match b do Bag(xs) then xs done done\n{a: unwrap(wrap(1)), b: unwrap(wrap(\"t\"))}",
    ]);
}

#[test]
fn a_compound_slot_of_another_element_type_does_not_certify() {
    let mut numbers = check("tag Bag([_])\nBag([1])").expect("the program is accepted");
    let texts = check("tag Bag([_])\nBag([\"a\"])").expect("the program is accepted");
    let text_bag = texts.typed.node_types[&texts.root.id].clone();
    numbers.typed.node_types.insert(numbers.root.id, text_bag);
    numbers.typed.root_ty = texts.typed.root_ty;
    let failure = certify(&numbers).expect_err("a bag of numbers typed as a bag of texts");
    assert!(
        !matches!(failure, Failure::Internal(_) | Failure::Gap(_)),
        "the verifier did not judge it: {failure}"
    );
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
