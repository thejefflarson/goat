//! An inner function that replaces a field of the outer function's record. Whether the record has
//! the field is the outer function's to settle: with it, the inner function is pinned to the
//! field's type; without it, the inner function stays general (ADR 0033).

use goat_checker::export::certify;
use goat_testkit::turtle::check_with_prelude;
use goat_testkit::{LISTS_AND_PRINT, NO_PRELUDE, checks};

fn program(statements: &[&str]) -> String {
    format!(
        "f = program(r) do\n {}\n 1\ndone\nf",
        statements.join("\n ")
    )
}

fn permutations<'a>(statements: &[&'a str]) -> Vec<Vec<&'a str>> {
    if statements.len() <= 1 {
        return vec![statements.to_vec()];
    }
    (0..statements.len())
        .flat_map(|first| {
            let mut rest = statements.to_vec();
            let head = rest.remove(first);
            permutations(&rest).into_iter().map(move |mut order| {
                order.insert(0, head);
                order
            })
        })
        .collect()
}

/// Every order of `uses` after `definitions`, and every order of all of them that names no
/// function before its definition, gets `accepted`; the rest are refused.
fn every_order(definitions: &[&str], uses: &[&str], accepted: bool) {
    for order in permutations(uses) {
        let source = program(&[definitions, order.as_slice()].concat());
        assert_eq!(checks(NO_PRELUDE, &source), accepted, "{source}");
    }
    let all = [definitions, uses].concat();
    for order in permutations(&all) {
        let source = program(&order);
        let verdict = checks(NO_PRELUDE, &source);
        assert!(!verdict || accepted, "{source}");
    }
}

const G: &str = "g = program(x) do {...r, id: x} done";
const READ: &str = "c = r.id";

#[test]
fn a_field_read_pins_the_inner_function_to_the_fields_type() {
    every_order(&[G], &[READ, "w = g(\"s\")"], true);
    every_order(&[G], &[READ, "w = g(\"s\")", "u = g(1)"], false);
}

#[test]
fn without_the_field_read_the_inner_function_is_general_until_two_types_meet() {
    every_order(&[G], &["w = g(\"s\")"], true);
    every_order(&[G], &["u = g(1)"], true);
    every_order(&[G], &["w = g(\"s\")", "u = g(1)"], true);
    every_order(&[G], &["w = g(\"s\")", "v = g(\"t\")"], true);
}

#[test]
fn a_function_nested_two_deep() {
    let h = "h = program() do\n g = program(x) do {...r, id: x} done\n g\n done";
    every_order(&[h], &[READ, "w = h()(\"s\")"], true);
    every_order(&[h], &[READ, "w = h()(\"s\")", "u = h()(1)"], false);
}

#[test]
fn several_replaced_fields() {
    let g = "g = program(x, y) do {...r, id: x, k: y} done";
    let reads = [READ, "d = r.k"];
    every_order(&[g], &[reads[0], reads[1], "w = g(\"s\", 1)"], true);
    every_order(&[g], &[READ, "w = g(\"s\", 1)", "u = g(\"t\", true)"], true);
    every_order(
        &[g],
        &[reads[0], reads[1], "w = g(\"s\", 1)", "u = g(\"t\", true)"],
        false,
    );
}

#[test]
fn a_record_passed_through_a_helper() {
    let k = "k = program(t, x) do {...t, id: x} done";
    let g = "g = program(x) do k(r, x) done";
    every_order(&[k, g], &[READ, "w = g(\"s\")"], true);
    every_order(&[k, g], &[READ, "w = g(\"s\")", "u = g(1)"], false);
}

#[test]
fn a_replaced_field_built_from_the_argument() {
    let g = "g = program(x) do {...r, id: {v: x}} done";
    every_order(&[g], &[READ, "w = g(\"s\")", "d = r.id.v == 1"], false);
    every_order(&[g], &[READ, "w = g(\"s\")", "d = r.id.v == \"t\""], true);
    every_order(&[g], &["w = g(\"s\")", "d = r.id.v == \"t\""], true);
    every_order(&[g], &["w = g(1)", "d = r.id.v == \"t\""], false);
}

#[test]
fn two_inner_functions_share_the_outer_records_field() {
    let m = "m = program(y) do {...r, id: y} done";
    every_order(&[G, m], &[READ, "w = g(\"s\")", "u = m(\"t\")"], true);
    every_order(&[G, m], &[READ, "w = g(\"s\")", "u = m(1)"], false);
    every_order(&[G, m], &["w = g(\"s\")", "u = m(1)"], true);
}

#[test]
fn a_value_holding_an_empty_list_is_pinned_the_same_way() {
    let t = "t = {...r, id: []}";
    let source = program(&[t, READ, "d = [1] == c"]);
    assert!(checks(LISTS_AND_PRINT, &source), "{source}");
    let source = program(&[t, READ, "d = [1] == c", "e = [\"s\"] == c"]);
    assert!(!checks(LISTS_AND_PRINT, &source), "{source}");
}

#[test]
fn a_number_in_the_replaced_field_may_meet_a_decimal_one() {
    let g = "g = program() do {...r, n: 1} done";
    every_order(&[g], &["c = r.n + 1.5", "d = g()"], true);
}

#[test]
fn a_call_of_the_outer_function_holds_its_argument_to_the_inner_calls() {
    let f = "f = program(r) do\n g = program(x) do {...r, id: x} done\n w = g(\"s\")\n 1\ndone\n";
    for (argument, accepted) in [("{id: \"a\"}", true), ("{}", true), ("{id: 1}", false)] {
        let source = format!("{f}f({argument})");
        assert_eq!(checks(NO_PRELUDE, &source), accepted, "{source}");
    }
}

#[test]
fn a_clash_with_the_fields_shape_is_reported_once() {
    let source = program(&["g = program(x) do {...r, id: {v: x}} done", "c = r.id == 1"]);
    let errors = check_with_prelude(NO_PRELUDE, &source)
        .err()
        .expect("refused");
    assert_eq!(errors.len(), 1, "{errors:?}");
}

#[test]
fn a_presence_the_program_ends_up_needing_certifies() {
    for uses in [
        &[G, READ][..],
        &[G, "w = g(\"s\")"],
        &[G, "w = g(\"s\")", READ],
        &[G, READ, "w = g(\"s\")"],
    ] {
        let checked = goat_testkit::turtle::check(&program(uses)).expect("accepted");
        certify(&checked).expect("certified");
    }
}
