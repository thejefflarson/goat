//! Conversion between rows written in different orders, which is decided by matching their
//! entries by label.

use goat_cert::env::{Denv, teq_d};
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
