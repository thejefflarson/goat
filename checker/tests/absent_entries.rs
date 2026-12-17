//! Programs that reach the four absent-entry pairs of the completeness proof
//! (`proofs/Completeness/Unifier/SideCondition.v`: `side_blocks_absent`, `bind_row_blocks_absent_tail`,
//! `bind_prop_blocks_absent`, `field_blocks_absent`). In each, a presence
//! variable ends up absent and the entry drops out of its row.
//!
//! The programs the typing rules derive (the presence is `Bool`, the entry
//! drops, and the occurrence it carried is gone). An occurs check ignores an
//! entry whose presence is settled absent, so the checker accepts them.

use goat_testkit::turtle::check_with_prelude;
use goat_testkit::{NO_PRELUDE, checks, shown_type_of};

const SPREADS: &str = "x = {...p, a: u}\n y = {...q, a: v}\n";

fn spreads_then(rest: &str) -> String {
    format!("f = program(p, q, u, v) do {SPREADS} {rest} done\nf")
}

#[test]
fn a_row_end_that_lacks_the_label_lets_an_absent_entry_go() {
    let source = "f = program(u) do a = {...u, l0: 1}\n if true then u else {} done done\nf";
    assert!(checks(NO_PRELUDE, source));
}

#[test]
fn field_types_held_until_the_presences_settle_give_one_verdict_in_either_order() {
    let after = spreads_then(
        "z = if true then p else q done\n m = u + 1\n n = if v then 1 else 2 done\n z",
    );
    let before = spreads_then(
        "m = u + 1\n n = if v then 1 else 2 done\n z = if true then p else q done\n z",
    );
    assert!(checks(NO_PRELUDE, &after));
    assert!(checks(NO_PRELUDE, &before));
}

#[test]
fn a_row_variable_meets_a_row_it_ends_behind_an_absent_entry() {
    let source =
        "f = program(u) do a = {...u, l0: 1}\n {l0, ...r} = a\n if true then u else r done done\nf";
    assert!(checks(NO_PRELUDE, source));
    let mirror =
        "f = program(u) do a = {...u, l0: 1}\n {l0, ...r} = a\n if true then r else u done done\nf";
    assert!(checks(NO_PRELUDE, mirror));
}

#[test]
fn two_rows_with_one_tail_and_an_open_entry_each() {
    let source = "f = program(u, w) do a = {...u, l0: 1}\n b = {...w, l1: 1}\n {l0, ...ra} = a\n {l1, ...rb} = b\n c = if true then ra else rb done\n d = if true then u else w done\n d done\nf";
    assert!(checks(NO_PRELUDE, source));
}

#[test]
fn a_spread_that_stores_its_base_where_the_base_has_no_such_field() {
    let source = "k = program(s) do {...s, next: s} done\nk({a: 1})";
    assert!(checks(NO_PRELUDE, source));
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
    assert!(checks(NO_PRELUDE, &program(join_tails, join_bases)));
    assert!(checks(NO_PRELUDE, &program(join_bases, join_tails)));
}

#[test]
fn a_cycle_behind_an_absent_entry_of_a_nested_record() {
    let source = "f = program(s, x) do t = {...s, next: x}\n u = if true then x else {w: s} done\n u done\nf";
    assert!(checks(NO_PRELUDE, source));
}

#[test]
fn a_cycle_behind_an_absent_entry_in_an_arrow_argument() {
    let source = "f = program(s, x) do t = {...s, next: x}\n u = if true then x else program(z) do if true then z else s done done done\n u done\nf";
    assert!(checks(NO_PRELUDE, source));
}

#[test]
fn a_spread_that_stores_its_base_is_refused_only_when_the_field_is_present() {
    assert!(checks(
        NO_PRELUDE,
        "k = program(s) do {...s, next: s} done\nk({a: 1})"
    ));
    assert!(!checks(
        NO_PRELUDE,
        "k = program(s) do {...s, next: s} done\nk({a: 1, next: 2})"
    ));
}

/// A cycle that runs through two entries that can each go absent (`s1`'s `next`
/// and `s2`'s `next`) has no most general resolution, so every entry on the
/// cycle is settled absent: neither the order of two independent statements nor
/// the entry that closes the cycle changes the type or the verdict of a later call.
mod two_entry_cycle {
    use super::*;

    fn g(first: &str, second: &str, call: &str) -> String {
        format!(
            "g = program(s1, s2, x, y) do {first}\n {second}\n u = if true then y else s2 done\n v = if true then x else {{w: s1}} done\n {{a: s1, b: s2, c: x, d: y}} done\n{call}"
        )
    }

    const T1: &str = "t1 = {...s1, next: y}";
    const T2: &str = "t2 = {...s2, next: x}";
    const NEXT_ON_S2: &str = "g({}, {next: {w: {}}}, {w: {}}, {next: {w: {}}})";
    const NEXT_ON_S1: &str = "g({next: {}}, {}, {w: {next: {}}}, {})";

    #[test]
    fn both_entries_on_the_cycle_are_cut() {
        let t1_first = shown_type_of(NO_PRELUDE, &g(T1, T2, "g"));
        assert!(t1_first.starts_with("({…}, {…}, "), "{t1_first}");
    }

    #[test]
    fn swapping_the_two_spreads_keeps_the_type() {
        assert_eq!(
            shown_type_of(NO_PRELUDE, &g(T1, T2, "g")),
            shown_type_of(NO_PRELUDE, &g(T2, T1, "g"))
        );
    }

    #[test]
    fn swapping_the_two_spreads_keeps_the_verdicts() {
        for call in [NEXT_ON_S2, NEXT_ON_S1] {
            assert!(!checks(NO_PRELUDE, &g(T1, T2, call)), "{call}");
            assert!(!checks(NO_PRELUDE, &g(T2, T1, call)), "{call}");
        }
    }

    #[test]
    fn the_values_joined_the_other_way_round_agree() {
        let swapped = |first: &str, second: &str, call: &str| {
            format!(
                "g = program(s1, s2, x, y) do {first}\n {second}\n v = if true then x else {{w: s1}} done\n u = if true then y else s2 done\n {{a: s1, b: s2, c: x, d: y}} done\n{call}"
            )
        };
        let reference = shown_type_of(NO_PRELUDE, &g(T1, T2, "g"));
        for (first, second) in [(T1, T2), (T2, T1)] {
            assert_eq!(
                shown_type_of(NO_PRELUDE, &swapped(first, second, "g")),
                reference
            );
            assert!(!checks(NO_PRELUDE, &swapped(first, second, NEXT_ON_S2)));
            assert!(!checks(NO_PRELUDE, &swapped(first, second, NEXT_ON_S1)));
        }
    }

    #[test]
    fn a_symmetric_cycle_gives_the_same_type_in_both_orders() {
        let sym = |first: &str, second: &str| {
            format!(
                "g = program(s1, s2) do {first}\n {second}\n u = if true then s1 else s2 done\n {{a: s1, b: s2}} done\ng"
            )
        };
        let t1 = "t1 = {...s1, next: s2}";
        let t2 = "t2 = {...s2, next: s1}";
        assert_eq!(
            shown_type_of(NO_PRELUDE, &sym(t1, t2)),
            shown_type_of(NO_PRELUDE, &sym(t2, t1))
        );
    }
}

/// A record that would hold itself through two optional entries, one inside the
/// other, loses both.
mod nested_in_one_record {
    use super::*;

    fn nested(call: &str) -> String {
        format!(
            "f = program(s, y) do t1 = {{...s, next: y}}\n t2 = {{...y, next: s}}\n {{a: s, b: y}} done\n{call}"
        )
    }

    #[test]
    fn the_program_is_accepted() {
        assert!(checks(NO_PRELUDE, &nested("f({}, {})")));
    }

    #[test]
    fn neither_entry_can_be_used() {
        assert!(!checks(NO_PRELUDE, &nested("f({next: {}}, {})")));
        assert!(!checks(NO_PRELUDE, &nested("f({}, {next: {}})")));
    }
}

/// An entry a presence variable settles absent inside the payload of an inferred tag is
/// dropped like one outside it, whether the rest ends in the empty row, in a closed
/// record, or in a row variable whose kind lacks the label.
mod in_a_tag_payload {
    use super::*;

    fn with_box(body: &str) -> String {
        format!("tag Box = Wrap(_)\nf = program(u) do a = {{...u, l0: 1}}\n {body} done\nf")
    }

    #[test]
    fn against_the_empty_record() {
        assert!(checks(
            NO_PRELUDE,
            &with_box("if true then Wrap(u) else Wrap({}) done")
        ));
    }

    #[test]
    fn against_a_closed_record_with_another_field() {
        assert!(checks(
            NO_PRELUDE,
            &with_box("if true then Wrap(u) else Wrap({b: 1}) done")
        ));
    }

    #[test]
    fn under_a_record_field() {
        assert!(checks(
            NO_PRELUDE,
            &with_box("if true then {g: Wrap(u)} else {g: Wrap({})} done")
        ));
    }

    /// Algorithm W accepts this program: the group arm compares the payloads with
    /// `unify_tD`, whose `bind_rowD` drops the absent entry at the environment. Both
    /// orders are in `testkit/src/bin/corpus/`.
    #[test]
    fn against_a_row_variable_whose_kind_lacks_the_label() {
        let rest = "{l0, ...r} = a\n if true then Wrap(u) else Wrap(r) done";
        assert!(checks(NO_PRELUDE, &with_box(rest)));
        let mirror = "{l0, ...r} = a\n if true then Wrap(r) else Wrap(u) done";
        assert!(checks(NO_PRELUDE, &with_box(mirror)));
    }

    #[test]
    fn the_same_programs_without_the_tag() {
        assert!(checks(NO_PRELUDE, &with_box("if true then u else {} done")));
        assert!(checks(
            NO_PRELUDE,
            &with_box("if true then u else {b: 1} done")
        ));
    }
}

/// Two cycles that share `s1`'s entry: `s1.next -> y -> {a: s2, b: s3}`, and each of
/// `s2.next`, `s3.next` leads back to `s1` through `x`. Every entry on either cycle
/// is cut, whatever order the three spreads come in.
mod two_cycles_sharing_an_entry {
    use super::*;

    const TA: &str = "ta = {...s1, next: y}";
    const TB: &str = "tb = {...s2, next: x}";
    const TC: &str = "tc = {...s3, next: x}";

    fn g(order: [&str; 3], call: &str) -> String {
        format!(
            "g = program(s1, s2, s3, x, y) do {}\n {}\n {}\n u = if true then y else {{a: s2, b: s3}} done\n v = if true then x else {{w: s1}} done\n {{k: s1, l: s2, m: s3, n: x, o: y}} done\n{call}",
            order[0], order[1], order[2]
        )
    }

    const ORDERS: [[&str; 3]; 6] = [
        [TA, TB, TC],
        [TA, TC, TB],
        [TB, TA, TC],
        [TC, TA, TB],
        [TB, TC, TA],
        [TC, TB, TA],
    ];

    #[test]
    fn every_order_gives_one_type() {
        let reference = shown_type_of(NO_PRELUDE, &g(ORDERS[0], "g"));
        for order in ORDERS {
            assert_eq!(
                shown_type_of(NO_PRELUDE, &g(order, "g")),
                reference,
                "{order:?}"
            );
        }
    }

    #[test]
    fn no_entry_on_either_cycle_survives() {
        let on_s1 = "g({next: {}}, {}, {}, {w: {}}, {a: {}, b: {}})";
        let on_s2 = "g({}, {next: {w: {}}}, {}, {w: {}}, {a: {}, b: {}})";
        let on_s3 = "g({}, {}, {next: {w: {}}}, {w: {}}, {a: {}, b: {}})";
        for order in ORDERS {
            for call in [on_s1, on_s2, on_s3] {
                assert!(!checks(NO_PRELUDE, &g(order, call)), "{order:?} {call}");
            }
        }
    }

    #[test]
    fn the_values_written_inline_give_one_type_and_refuse_every_call() {
        let inline = |order: [&str; 3], call: &str| {
            format!(
                "g = program(s1, s2, s3) do {}\n {}\n {}\n {{k: s1, l: s2, m: s3}} done\n{call}",
                order[0], order[1], order[2]
            )
        };
        const A: &str = "ta = {...s1, next: {a: s2, b: s3}}";
        const B: &str = "tb = {...s2, next: {w: s1}}";
        const C: &str = "tc = {...s3, next: {w: s1}}";
        let orders = [
            [A, B, C],
            [A, C, B],
            [B, A, C],
            [C, A, B],
            [B, C, A],
            [C, B, A],
        ];
        let reference = shown_type_of(NO_PRELUDE, &inline(orders[0], "g"));
        for order in orders {
            assert_eq!(
                shown_type_of(NO_PRELUDE, &inline(order, "g")),
                reference,
                "{order:?}"
            );
            for call in [
                "g({next: {}}, {}, {})",
                "g({}, {next: {w: {}}}, {})",
                "g({}, {}, {next: {w: {}}})",
            ] {
                assert!(
                    !checks(NO_PRELUDE, &inline(order, call)),
                    "{order:?} {call}"
                );
            }
        }
    }
}

fn cycle_cuts(source: &str) -> usize {
    check_with_prelude("", source)
        .unwrap_or_else(|_| panic!("rejected: {source}"))
        .typed
        .cycle_cuts
}

/// The proofs' loop differential reads these counts (`corpus --cycles`).
#[test]
fn cycle_cuts_count_the_entries_a_self_containing_record_loses() {
    assert_eq!(
        cycle_cuts("k = program(s) do {...s, next: s} done\nk({a: 1})"),
        1
    );
    assert_eq!(
        cycle_cuts("f = program(s) do t = {...s, next: 1}\n t done\nf({a: 1})"),
        0
    );
    assert_eq!(
        cycle_cuts(
            "ball = {x: 1, moved: program(self) do {...self, x: self.x + 1} done}\nother = {...ball, again: program(self) do self.x done}\nother.again()"
        ),
        0
    );
}

/// Two spreads that write the same label share one field variable, but neither
/// spread's value holds a field: there is no loop, so nothing is cut.
mod spreads_sharing_a_field_are_no_cycle {
    use super::*;

    const BODY: &str =
        "w = {...s, b: 2}\n v = if true then w else {...{...s, a: 1}, b: 3} done\n v";

    fn f(call: &str) -> String {
        format!("f = program(s) do {BODY} done\n{call}")
    }

    #[test]
    fn accepted_without_a_call() {
        assert_eq!(cycle_cuts(&f("f")), 0);
    }

    #[test]
    fn accepted_at_a_call_that_has_the_field() {
        assert_eq!(cycle_cuts(&f("f({a: 1, b: 5})")), 0);
    }

    #[test]
    fn accepted_in_the_other_branch_order() {
        let source = "f = program(s) do w = {...s, b: 2}\n v = if true then {...{...s, a: 1}, b: 3} else w done\n v done\nf({a: 1, b: 5})";
        assert_eq!(cycle_cuts(source), 0);
    }

    #[test]
    fn accepted_with_one_spread_less() {
        let source = "f = program(s) do w = {...s, b: 2}\n v = if true then w else {...s, b: 3} done\n v done\nf({b: 5})";
        assert_eq!(cycle_cuts(source), 0);
    }
}
