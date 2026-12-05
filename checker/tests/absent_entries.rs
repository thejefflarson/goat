//! Programs that reach the four absent-entry pairs of the completeness proof
//! (`proofs/GoatCompleteSide.v`: `side_blocks_absent`, `bind_row_blocks_absent_tail`,
//! `bind_prop_blocks_absent`, `field_blocks_absent`). In each, a presence
//! variable ends up absent and the entry drops out of its row.
//!
//! The programs the typing rules derive (the presence is `Bool`, the entry
//! drops, and the occurrence it carried is gone). An occurs check ignores an
//! entry whose presence is settled absent, so the checker accepts them.

use goat_checker::check_with_prelude;

fn checks(source: &str) -> bool {
    check_with_prelude("", source).is_ok()
}

const SPREADS: &str = "x = {...p, a: u}\n y = {...q, a: v}\n";

fn spreads_then(rest: &str) -> String {
    format!("f = program(p, q, u, v) do {SPREADS} {rest} done\nf")
}

#[test]
fn a_row_end_that_lacks_the_label_lets_an_absent_entry_go() {
    let source = "f = program(u) do a = {...u, l0: 1}\n if true then u else {} done done\nf";
    assert!(checks(source));
}

#[test]
fn field_types_held_until_the_presences_settle_give_one_verdict_in_either_order() {
    let after = spreads_then(
        "z = if true then p else q done\n m = u + 1\n n = if v then 1 else 2 done\n z",
    );
    let before = spreads_then(
        "m = u + 1\n n = if v then 1 else 2 done\n z = if true then p else q done\n z",
    );
    assert!(checks(&after));
    assert!(checks(&before));
}

#[test]
fn a_row_variable_meets_a_row_it_ends_behind_an_absent_entry() {
    let source =
        "f = program(u) do a = {...u, l0: 1}\n {l0, ...r} = a\n if true then u else r done done\nf";
    assert!(checks(source));
    let mirror =
        "f = program(u) do a = {...u, l0: 1}\n {l0, ...r} = a\n if true then r else u done done\nf";
    assert!(checks(mirror));
}

#[test]
fn two_rows_with_one_tail_and_an_open_entry_each() {
    let source = "f = program(u, w) do a = {...u, l0: 1}\n b = {...w, l1: 1}\n {l0, ...ra} = a\n {l1, ...rb} = b\n c = if true then ra else rb done\n d = if true then u else w done\n d done\nf";
    assert!(checks(source));
}

#[test]
fn a_spread_that_stores_its_base_where_the_base_has_no_such_field() {
    let source = "k = program(s) do {...s, next: s} done\nk({a: 1})";
    assert!(checks(source));
}

#[test]
fn two_rows_with_one_tail_give_one_verdict_in_either_statement_order() {
    let program = |first: &str, second: &str| {
        format!(
            "f = program(u, w) do a = {{...u, l0: 1}}\n b = {{...w, l1: 1}}\n {{l0, ...ra}} = a\n {{l1, ...rb}} = b\n {first}\n {second}\n d done\nf"
        )
    };
    let join_tails = "c = if true then ra else rb done";
    let join_bases = "d = if true then u else w done";
    assert!(checks(&program(join_tails, join_bases)));
    assert!(checks(&program(join_bases, join_tails)));
}

#[test]
fn a_cycle_behind_an_absent_entry_of_a_nested_record() {
    let source = "f = program(s, x) do t = {...s, next: x}\n u = if true then x else {w: s} done\n u done\nf";
    assert!(checks(source));
}

#[test]
fn a_cycle_behind_an_absent_entry_in_an_arrow_argument() {
    let source = "f = program(s, x) do t = {...s, next: x}\n u = if true then x else program(z) do if true then z else s done done done\n u done\nf";
    assert!(checks(source));
}

#[test]
fn a_spread_that_stores_its_base_is_refused_only_when_the_field_is_present() {
    assert!(checks("k = program(s) do {...s, next: s} done\nk({a: 1})"));
    assert!(!checks(
        "k = program(s) do {...s, next: s} done\nk({a: 1, next: 2})"
    ));
}
