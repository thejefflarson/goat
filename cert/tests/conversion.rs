//! Conversion: rows written in different orders, which is decided by matching their entries by
//! label, and recursive types, which equal their unrollings everywhere.

use goat_cert::env::{Denv, RKind, Sort, converts, teq_d};
use goat_cert::syntax::{Label, Row, Typ};

fn record(entries: &[(Label, Typ)], tail: Row) -> Typ {
    Typ::record(
        entries
            .iter()
            .rev()
            .fold(tail, |rest, (l, t)| Row::ext(*l, t.clone(), rest)),
    )
}

fn related(a: &Typ, b: &Typ) -> bool {
    teq_d(&Denv::default(), a, b)
}

#[test]
fn rows_relate_in_any_order_of_distinct_labels_and_only_at_the_same_types() {
    let inner = |a, b| record(&[(a, Typ::Int), (b, Typ::Bool)], Row::Var(9));
    let written = record(&[(1, inner(3, 4)), (2, Typ::Unit)], Row::Empty);
    let reordered = |first: Typ, second: Typ| record(&[(2, second), (1, first)], Row::Empty);
    let swapped = record(&[(4, Typ::Bool), (3, Typ::Int)], Row::Var(9));
    assert!(related(&written, &reordered(swapped.clone(), Typ::Unit)));
    assert!(!related(&written, &reordered(swapped.clone(), Typ::Int)));
    assert!(!related(&written, &reordered(inner(4, 3), Typ::Unit)));
    let longer = record(&[(2, Typ::Unit), (1, swapped), (5, Typ::Int)], Row::Empty);
    assert!(!related(&written, &longer));
    assert!(!related(&longer, &written));
}

#[test]
fn entries_of_one_label_keep_their_order() {
    let row = |a, b| record(&[(1, a), (2, Typ::Unit), (1, b)], Row::Empty);
    let moved = record(&[(2, Typ::Unit), (1, Typ::Int), (1, Typ::Bool)], Row::Empty);
    assert!(related(&row(Typ::Int, Typ::Bool), &moved));
    assert!(!related(&row(Typ::Bool, Typ::Int), &moved));
}

fn equal(a: &Typ, b: &Typ) -> bool {
    let forward = converts(&Denv::default(), a, b);
    assert_eq!(converts(&Denv::default(), b, a), forward, "{a:?} and {b:?}");
    forward
}

fn var() -> Typ {
    Typ::Bvar(0)
}

fn field(t: Typ) -> Typ {
    record(&[(1, t)], Row::Empty)
}

/// `mu a. Int -> a`
fn stream() -> Typ {
    Typ::mu(Typ::arrow(Typ::Int, var()))
}

/// `mu b. Int -> Int -> b`
fn stream_by_twos() -> Typ {
    Typ::mu(Typ::arrow(Typ::Int, Typ::arrow(Typ::Int, var())))
}

#[test]
fn recursive_types_equal_their_unrollings_under_any_constructor() {
    let object = Typ::mu(field(var()));
    assert!(equal(&object, &field(object.clone())));
    assert!(equal(&field(object.clone()), &field(field(object.clone()))));
    assert!(equal(
        &Typ::arrow(stream(), Typ::Unit),
        &Typ::arrow(Typ::arrow(Typ::Int, stream()), Typ::Unit)
    ));
    assert!(equal(&stream(), &stream_by_twos()));
    assert!(equal(&field(stream()), &field(stream_by_twos())));
    let booleans = Typ::mu(Typ::arrow(Typ::Bool, var()));
    assert!(!equal(&stream(), &booleans));
    assert!(!equal(&field(stream()), &field(booleans)));
}

#[test]
fn a_type_with_no_head_equals_no_other() {
    for headless in [Typ::mu(var()), Typ::mu(Typ::mu(Typ::Bvar(1)))] {
        assert!(!equal(&headless, &Typ::Int));
        assert!(!equal(&field(headless.clone()), &field(Typ::Int)));
        assert!(!equal(&Typ::arrow(Typ::Int, headless), &stream()));
    }
}

#[test]
fn a_pair_that_recurs_before_a_mismatch_is_not_equal() {
    let knot = |last: Typ| Typ::mu(record(&[(1, var()), (2, last)], Row::Empty));
    assert!(equal(&knot(Typ::Int), &knot(Typ::Int)));
    assert!(!equal(&knot(Typ::Int), &knot(Typ::Bool)));
}

#[test]
fn an_absent_entry_under_a_mu_is_dropped_only_at_the_kinds_that_lack_its_label() {
    let tail = Row::Var(7);
    let with = Typ::mu(Typ::record(Row::maybe(
        2,
        Typ::Bool,
        Typ::Int,
        Row::ext(1, var(), tail.clone()),
    )));
    let without = Typ::mu(record(&[(1, var())], tail));
    let lacking = Denv {
        sorts: vec![],
        rks: vec![(
            7,
            RKind {
                sort: Sort::Any,
                lacks: vec![2],
            },
        )],
    };
    assert!(converts(&lacking, &with, &without));
    assert!(!converts(&Denv::default(), &with, &without));
    assert!(!teq_d(&lacking, &with, &without));
}
