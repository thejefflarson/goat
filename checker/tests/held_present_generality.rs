//! A `let` whose bound term holds an equation on a presence of the enclosing
//! function's parameter is decided per `let`, once the presence settles. When
//! the presence ends present, only the variables of the equation are pinned to
//! the parameter's field; every other variable of the function stays general.
//! When it ends absent, the whole function is general. The verdict never
//! depends on statement order (ADR 0033).

use goat_testkit::{NO_PRELUDE, checks};

fn both_orders(first: &str, second: &str, head: &str, tail: &str) -> [String; 2] {
    [
        format!("{head}{first}{second}{tail}"),
        format!("{head}{second}{first}{tail}"),
    ]
}

const ONE_PARAM: &str = "f = program(r) do g = program(x, z) do {...r, id: x} done\n";
const ONE_PARAM_TAIL: &str = " 1 done\nf({id: 1})";
const TWO_PARAMS: &str = "f = program(r, q) do g = program(x) do {...r, id: x} done\n h = program(x) do {...q, id: x} done\n";
const TWO_PARAMS_TAIL: &str = " 1 done\n1";

#[test]
fn a_present_presence_pins_only_the_equations_variables() {
    let uses = " u = g(1, 1)\n w = g(1, \"s\")\n";
    for source in both_orders(uses, " b = r.id\n", ONE_PARAM, ONE_PARAM_TAIL) {
        assert!(checks(NO_PRELUDE, &source), "{source}");
    }
}

#[test]
fn a_present_presence_still_pins_the_field_type() {
    let uses = " u = g(1, 1)\n w = g(\"s\", 1)\n";
    for source in both_orders(uses, " b = r.id\n", ONE_PARAM, ONE_PARAM_TAIL) {
        assert!(!checks(NO_PRELUDE, &source), "{source}");
    }
}

#[test]
fn two_lets_are_decided_each_by_its_own_presence() {
    let uses = " a = g(1)\n b = g(\"s\")\n";
    for settled in [" c = q.id\n", " e = r == {k: 1}\n c = q.id\n"] {
        for source in both_orders(uses, settled, TWO_PARAMS, TWO_PARAMS_TAIL) {
            assert!(checks(NO_PRELUDE, &source), "{source}");
        }
    }
}

#[test]
fn the_let_that_ends_present_stays_pinned_beside_one_that_ends_absent() {
    let uses = " a = g(1)\n b = g(\"s\")\n";
    let pinned = " c = q.id\n d = h(1)\n e = h(\"s\")\n";
    for source in both_orders(uses, pinned, TWO_PARAMS, TWO_PARAMS_TAIL) {
        assert!(!checks(NO_PRELUDE, &source), "{source}");
    }
}

fn unsettled(head: &str, uses: &str, call: &str) -> String {
    format!("{head}{uses} 1 done\n{call}")
}

#[test]
fn an_unsettled_presence_keeps_the_function_general_in_both_directions() {
    let uses = " u = g(1, 1)\n w = g(1, \"s\")\n";
    for call in ["f({id: 1})", "f({k: 1})"] {
        assert!(
            checks(NO_PRELUDE, &unsettled(ONE_PARAM, uses, call)),
            "{call}"
        );
    }
}

#[test]
fn an_unsettled_presence_pins_the_field_type_at_the_use() {
    let uses = " u = g(1, 1)\n w = g(1, \"s\")\n";
    assert!(!checks(
        NO_PRELUDE,
        &unsettled(ONE_PARAM, uses, "f({id: \"s\"})")
    ));
}

#[test]
fn disagreeing_uses_make_an_unsettled_presence_absent() {
    let head = "f = program(r) do g = program(x) do {...r, id: x} done\n";
    for uses in [" u = g(1)\n w = g(\"s\")\n", " w = g(\"s\")\n u = g(1)\n"] {
        assert!(
            checks(NO_PRELUDE, &unsettled(head, uses, "f({k: 1})")),
            "{uses}"
        );
        assert!(
            !checks(NO_PRELUDE, &unsettled(head, uses, "f({id: 1})")),
            "{uses}"
        );
    }
}
