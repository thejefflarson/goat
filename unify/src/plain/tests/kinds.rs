use super::*;

#[test]
fn a_row_variable_with_kinds_binds_to_a_row_whose_fields_take_them() {
    let closed = Ty::Record(extend("x", Ty::Int, Row::Empty));
    let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    let (mut s, mut p) = (store(), Probe::default());
    s.set_row_kinds(7, Kinds::of(Kind::Eq));
    let run = unify_plain(&mut s, &mut p, &open, &closed, 8);
    assert!(run.plain && run.clean && !run.unclaimed);
    assert_eq!((p.escapes, p.row_escapes), (0, 0));
    assert_eq!(row_of(&s, 7), Some(Row::Empty));
    assert_eq!(s.row_kinds_of(&7), None);

    let rest = extend("y", Ty::Var(3), Row::Var(8));
    for flip in [false, true] {
        let a = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
        let b = Ty::Record(extend("x", Ty::Int, rest.clone()));
        let (a, b) = if flip { (b, a) } else { (a, b) };
        let (mut s, mut p) = (store(), Probe::default());
        s.set_row_kinds(7, Kinds::of(Kind::Numeric));
        s.set_row_kinds(8, Kinds::of(Kind::Eq));
        let run = unify_plain(&mut s, &mut p, &a, &b, 8);
        assert!(run.plain && run.clean && !run.unclaimed);
        assert_eq!((p.escapes, p.row_escapes), (0, 0));
        assert_eq!(row_of(&s, 7), Some(rest.clone()));
        assert_eq!(s.row_kinds_of(&7), None);
        assert_eq!(s.kinds_of(&3), Some(Kinds::of(Kind::Numeric)));
        assert_eq!(
            s.row_kinds_of(&8),
            Some(Kinds::of(Kind::Eq).with(Kind::Numeric))
        );
    }
}

#[test]
fn a_row_variable_with_kinds_against_a_row_that_breaks_them_is_left_to_the_rest() {
    let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    let breaks = [
        (Kinds::of(Kind::Numeric), extend("y", Ty::Str, Row::Empty)),
        (Kinds::of(Kind::Eq), maybe("y", 9, Ty::Var(3), Row::Empty)),
        (
            Kinds::of(Kind::Appendable),
            extend("y", Ty::Str, Row::Empty),
        ),
        (Kinds::of(Kind::Quot), extend("y", Ty::Int, Row::Empty)),
    ];
    for (kinds, rest) in breaks {
        let other = Ty::Record(extend("x", Ty::Int, rest));
        let (mut s, mut p) = (store(), Probe::default());
        s.set_row_kinds(7, kinds);
        let run = unify_plain(&mut s, &mut p, &open, &other, 8);
        assert!(!run.plain, "{kinds:?}");
        assert_eq!((p.escapes, p.row_escapes), (0, 1));
        assert_eq!(row_of(&s, 7), None);
        assert_eq!(s.row_kinds_of(&7), Some(kinds));
        assert_eq!(s.kinds_of(&3), None);
    }
}

#[test]
fn a_variable_with_kinds_is_bound_to_a_constructor_that_meets_them() {
    for (kinds, ty) in [
        (Kinds::of(Kind::Eq), Ty::Int),
        (Kinds::of(Kind::Eq), Ty::Str),
        (Kinds::of(Kind::Numeric), Ty::Float),
        (Kinds::of(Kind::Literal), Ty::Int),
        (Kinds::of(Kind::Quot), Ty::Float),
        (Kinds::of(Kind::Appendable), Ty::Str),
        (Kinds::of(Kind::Ordered), Ty::Int),
    ] {
        let (mut s, mut p) = (store(), Probe::default());
        s.set_kinds(1, kinds);
        let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &ty, 8);
        assert!(run.plain && run.clean, "{kinds:?} against {ty:?}");
        assert_eq!((p.escapes, p.bound.clone()), (0, vec![1]));
        assert_eq!(read(&s, &Ty::Var(1)), ty);
        assert!(s.kinds.get(&1).is_none());
    }
}

#[test]
fn a_variable_with_kinds_meets_a_type_the_plain_step_does_not_take() {
    for (kinds, ty) in [
        (Kinds::of(Kind::Quot), Ty::Int),
        (Kinds::of(Kind::Numeric), Ty::Str),
        (Kinds::of(Kind::Eq), func(vec![Ty::Int], Ty::Int)),
        (Kinds::of(Kind::Appendable), Ty::Int),
        (Kinds::of(Kind::Appendable), Ty::Variant(Row::Empty)),
        (
            Kinds::of(Kind::Ordered).with(Kind::Eq),
            Ty::Foreign("Canvas".into()),
        ),
    ] {
        let (mut s, mut p) = (store(), Probe::default());
        s.set_kinds(1, kinds);
        let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &ty, 8);
        assert!(!run.plain, "{kinds:?} against {ty:?}");
        assert_eq!(p.escapes, 1);
        assert_eq!(s.kinds.get(&1), Some(&kinds));
        assert!(p.bound.is_empty());
    }
}

#[test]
fn a_variable_with_kinds_hands_them_to_the_variable_it_is_bound_to() {
    let (mut s, mut p) = (store(), Probe::default());
    s.set_kinds(2, Kinds::of(Kind::Numeric));
    s.set_kinds(1, Kinds::of(Kind::Eq));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(2), &Ty::Var(1), 8);
    assert!(run.plain && run.clean);
    assert_eq!(p.bound, [2]);
    assert!(s.kinds.get(&2).is_none());
    assert_eq!(
        s.kinds.get(&1),
        Some(&Kinds::of(Kind::Eq).with(Kind::Numeric))
    );
}

#[test]
fn kinds_that_conflict_are_left_to_the_rest_of_the_unifier() {
    let (older, newer) = (Kinds::of(Kind::Appendable), Kinds::of(Kind::Numeric));
    let (mut s, mut p) = (store(), Probe::default());
    s.set_kinds(1, older);
    s.set_kinds(2, newer);
    let run = unify_plain(&mut s, &mut p, &Ty::Var(2), &Ty::Var(1), 8);
    assert!(!run.plain);
    assert_eq!(p.escapes, 1);
    assert_eq!(s.kinds.get(&1), Some(&older));
    assert_eq!(s.kinds.get(&2), Some(&newer));
}

fn numbers_record() -> Ty {
    Ty::Record(extend("x", Ty::Var(3), extend("y", Ty::Int, Row::Empty)))
}

#[test]
fn a_variable_with_kinds_bound_to_a_record_passes_them_to_its_fields() {
    for kind in [Kind::Eq, Kind::Numeric, Kind::Quot] {
        let (mut s, mut p) = (store(), Probe::default());
        s.set_kinds(1, Kinds::of(kind));
        let record = Ty::Record(extend("x", Ty::Var(3), extend("y", Ty::Float, Row::Empty)));
        let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &record, 8);
        assert!(run.plain && run.clean, "{kind:?}");
        assert_eq!(read(&s, &Ty::Var(1)), record);
        assert_eq!(s.kinds_of(&1), None);
        assert_eq!(s.kinds_of(&3), Some(Kinds::of(kind)));
        assert_eq!(p.bound, [1]);
    }
}

#[test]
fn a_field_that_already_has_kinds_takes_the_union() {
    let (mut s, mut p) = (store(), Probe::default());
    s.set_kinds(1, Kinds::of(Kind::Numeric));
    s.set_kinds(3, Kinds::of(Kind::Eq));
    let run = unify_plain(&mut s, &mut p, &numbers_record(), &Ty::Var(1), 8);
    assert!(run.plain && run.clean);
    assert_eq!(
        s.kinds_of(&3),
        Some(Kinds::of(Kind::Eq).with(Kind::Numeric))
    );
}

#[test]
fn a_record_with_a_field_that_breaks_the_kinds_goes_to_the_rest_before_any_field_changes() {
    let (mut s, mut p) = (store(), Probe::default());
    s.set_kinds(1, Kinds::of(Kind::Numeric));
    let record = Ty::Record(extend("x", Ty::Var(3), extend("y", Ty::Str, Row::Empty)));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &record, 8);
    assert!(!run.plain);
    assert_eq!(p.escapes, 1);
    assert_eq!(s.kinds_of(&3), None);
    assert_eq!(s.kinds_of(&1), Some(Kinds::of(Kind::Numeric)));
}

#[test]
fn a_record_with_a_function_field_goes_to_the_rest() {
    let record = Ty::Record(extend("x", func(vec![], Ty::Int), Row::Empty));
    let (mut s, mut p) = (store(), Probe::default());
    s.set_kinds(1, Kinds::of(Kind::Eq));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &record, 8);
    assert!(!run.plain);
    assert_eq!(p.escapes, 1);
}

#[test]
fn an_open_record_passes_the_kinds_to_its_fields_and_its_row_variable() {
    let open = Ty::Record(extend("x", Ty::Var(3), Row::Var(7)));
    for flip in [false, true] {
        let (mut s, mut p) = (store(), Probe::default());
        s.set_kinds(1, Kinds::of(Kind::Numeric));
        s.set_row_kinds(7, Kinds::of(Kind::Eq));
        let (a, b) = if flip {
            (open.clone(), Ty::Var(1))
        } else {
            (Ty::Var(1), open.clone())
        };
        let run = unify_plain(&mut s, &mut p, &a, &b, 8);
        assert!(run.plain && run.clean && !run.unclaimed);
        assert_eq!(p.escapes, 0);
        assert_eq!(s.kinds_of(&1), None);
        assert_eq!(s.kinds_of(&3), Some(Kinds::of(Kind::Numeric)));
        assert_eq!(
            s.row_kinds_of(&7),
            Some(Kinds::of(Kind::Eq).with(Kind::Numeric))
        );
    }
}

#[test]
fn an_open_record_whose_row_variable_conflicts_goes_to_the_rest_before_any_field_changes() {
    let open = Ty::Record(extend("x", Ty::Var(3), Row::Var(7)));
    let (mut s, mut p) = (store(), Probe::default());
    s.set_kinds(1, Kinds::of(Kind::Numeric));
    s.set_row_kinds(7, Kinds::of(Kind::Appendable));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &open, 8);
    assert!(!run.plain);
    assert_eq!(p.escapes, 1);
    assert_eq!(s.kinds_of(&3), None);
    assert_eq!(s.row_kinds_of(&7), Some(Kinds::of(Kind::Appendable)));
}

#[test]
fn a_literal_variable_against_a_type_that_is_not_a_number_is_refused() {
    let others = [
        Ty::Str,
        Ty::Bool,
        Ty::Unit,
        func(vec![Ty::Int], Ty::Int),
        numbers_record(),
        Ty::Variant(extend("a", Ty::Int, Row::Empty)),
    ];
    for other in others {
        for flip in [false, true] {
            let (mut s, mut p) = (store(), Probe::default());
            s.set_kinds(1, Kinds::of(Kind::Literal));
            let (a, b) = if flip {
                (other.clone(), Ty::Var(1))
            } else {
                (Ty::Var(1), other.clone())
            };
            let run = unify_plain(&mut s, &mut p, &a, &b, 8);
            assert!(run.plain && run.refuted && !run.clean, "{other:?}");
            assert_eq!((p.not_numbers, p.escapes), (1, 0));
            assert_eq!(read(&s, &Ty::Var(1)), Ty::Var(1));
            assert_eq!(s.kinds_of(&1), Some(Kinds::of(Kind::Literal)));
        }
    }
}

#[test]
fn an_ordered_variable_against_a_string_is_refused_but_not_refuted() {
    let (mut s, mut p) = (store(), Probe::default());
    s.set_kinds(1, Kinds::of(Kind::Ordered));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &Ty::Str, 8);
    assert!(run.plain && !run.refuted && !run.clean);
    assert_eq!((p.not_numbers, p.escapes), (1, 0));
    assert_eq!(read(&s, &Ty::Var(1)), Ty::Var(1));
}

#[test]
fn an_eq_variable_binds_to_a_foreign_type_and_to_a_variant_whose_fields_take_eq() {
    let foreign = Ty::Foreign("Canvas".into());
    let (mut s, mut p) = (store(), Probe::default());
    s.set_kinds(1, Kinds::of(Kind::Eq));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &foreign, 8);
    assert!(run.plain && run.clean);
    assert_eq!(read(&s, &Ty::Var(1)), foreign);
    assert_eq!(s.kinds_of(&1), None);

    let tags = Ty::Variant(extend("a", Ty::Var(2), extend("b", foreign, Row::Var(7))));
    let (mut s, mut p) = (store(), Probe::default());
    s.set_kinds(1, Kinds::of(Kind::Eq));
    let run = unify_plain(&mut s, &mut p, &tags, &Ty::Var(1), 8);
    assert!(run.plain && run.clean && !run.unclaimed);
    assert_eq!(p.escapes, 0);
    assert_eq!(read(&s, &Ty::Var(1)), tags);
    assert_eq!(s.kinds_of(&1), None);
    assert_eq!(s.kinds_of(&2), Some(Kinds::of(Kind::Eq)));
    assert_eq!(s.row_kinds_of(&7), Some(Kinds::of(Kind::Eq)));
}

#[test]
fn a_number_variable_against_a_foreign_type_or_a_variant_is_refuted() {
    let others = [
        Ty::Foreign("Canvas".into()),
        Ty::Variant(extend("a", Ty::Int, Row::Empty)),
    ];
    for kind in [Kind::Numeric, Kind::Quot] {
        for other in &others {
            let (mut s, mut p) = (store(), Probe::default());
            s.set_kinds(1, Kinds::of(kind));
            let run = unify_plain(&mut s, &mut p, &Ty::Var(1), other, 8);
            assert!(!run.plain && run.refuted, "{kind:?} {other:?}");
            assert_eq!(p.escapes, 1);
        }
    }
}

#[test]
fn an_eq_variable_against_a_variant_with_a_function_field_is_refuted() {
    let (mut s, mut p) = (store(), Probe::default());
    s.set_kinds(1, Kinds::of(Kind::Eq));
    let tags = Ty::Variant(extend("a", func(vec![Ty::Int], Ty::Int), Row::Empty));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &tags, 8);
    assert!(!run.plain && run.refuted);
    assert_eq!(p.escapes, 1);
}

#[test]
fn kinds_that_do_something_before_failing_are_left_to_the_rest() {
    let (mut s, mut p) = (store(), Probe::default());
    s.set_kinds(1, Kinds::of(Kind::Literal).with(Kind::Eq));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &numbers_record(), 8);
    assert!(!run.plain);
    assert_eq!((p.not_numbers, p.escapes), (0, 1));
}

fn number_kinds(literal: bool, quot: bool) -> Kinds {
    let k = Kinds::of(Kind::Numeric).with(Kind::Ordered);
    let k = if literal { k.with(Kind::Literal) } else { k };
    if quot { k.with(Kind::Quot) } else { k }
}

#[test]
fn a_literal_variable_and_a_quot_variable_meet_at_float() {
    let (literal, quot) = (number_kinds(true, false), number_kinds(false, true));
    for (k1, k2) in [(literal, quot), (quot, literal)] {
        for flip in [false, true] {
            let (mut s, mut p) = (store(), Probe::default());
            s.set_kinds(1, k1);
            s.set_kinds(2, k2);
            let (a, b) = if flip {
                (Ty::Var(2), Ty::Var(1))
            } else {
                (Ty::Var(1), Ty::Var(2))
            };
            let run = unify_plain(&mut s, &mut p, &a, &b, 8);
            assert!(run.plain && run.clean && !run.unclaimed && !run.refuted);
            assert_eq!(p.escapes, 0);
            assert_eq!(read(&s, &Ty::Var(1)), Ty::Float);
            assert_eq!(read(&s, &Ty::Var(2)), Ty::Float);
            assert_eq!((s.kinds_of(&1), s.kinds_of(&2)), (None, None));
            let quot_var = if k1 == quot { 1 } else { 2 };
            assert_eq!(p.bound, [quot_var, 3 - quot_var]);
        }
    }
}

#[test]
fn a_literal_field_meets_a_quot_record_at_float() {
    let (mut s, mut p) = (store(), Probe::default());
    s.set_kinds(1, Kinds::of(Kind::Quot));
    s.set_kinds(2, number_kinds(true, false));
    let record = Ty::Record(extend("x", Ty::Var(2), extend("y", Ty::Float, Row::Empty)));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &record, 8);
    assert!(run.plain && run.clean && !run.unclaimed && !run.refuted);
    assert_eq!(p.escapes, 0);
    assert_eq!(read(&s, &Ty::Var(2)), Ty::Float);
    assert_eq!((s.kinds_of(&1), s.kinds_of(&2)), (None, None));
    assert_eq!(p.bound, [2, 1]);
}

#[test]
fn a_literal_field_beside_one_quot_refuses_is_left_alone() {
    let (mut s, mut p) = (store(), Probe::default());
    s.set_kinds(1, Kinds::of(Kind::Quot));
    s.set_kinds(2, number_kinds(true, false));
    let record = Ty::Record(extend("x", Ty::Var(2), extend("y", Ty::Str, Row::Empty)));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &record, 8);
    assert!(!run.plain);
    assert_eq!(p.escapes, 1);
    assert_eq!(read(&s, &Ty::Var(2)), Ty::Var(2));
    assert_eq!(s.kinds_of(&2), Some(number_kinds(true, false)));
    assert!(p.bound.is_empty());
}

#[test]
fn a_literal_variable_meets_a_quot_variable_with_appendable_in_the_rest() {
    let (mut s, mut p) = (store(), Probe::default());
    s.set_kinds(1, Kinds::of(Kind::Literal));
    s.set_kinds(2, Kinds::of(Kind::Quot).with(Kind::Appendable));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &Ty::Var(2), 8);
    assert!(!run.plain);
    assert_eq!(p.escapes, 1);
    assert_eq!(read(&s, &Ty::Var(1)), Ty::Var(1));
}

#[test]
fn the_plain_kinds_step_leaves_what_the_rest_of_the_unifier_leaves() {
    let kinds = [
        None,
        Some(Kinds::of(Kind::Eq)),
        Some(Kinds::of(Kind::Appendable)),
        Some(Kinds::of(Kind::Numeric)),
        Some(Kinds::of(Kind::Ordered)),
        Some(Kinds::of(Kind::Literal)),
        Some(Kinds::of(Kind::Quot)),
        Some(Kinds::of(Kind::Eq).with(Kind::Numeric)),
        Some(Kinds::of(Kind::Literal).with(Kind::Eq)),
        Some(number_kinds(true, false)),
        Some(number_kinds(false, true)),
        Some(number_kinds(true, true)),
    ];
    let others = [
        Ty::Int,
        Ty::Float,
        Ty::Str,
        Ty::Bool,
        Ty::Unit,
        Ty::Var(2),
        func(vec![Ty::Int], Ty::Int),
        Ty::Record(Row::Empty),
        Ty::Record(extend("x", Ty::Var(3), extend("y", Ty::Var(4), Row::Empty))),
        Ty::Record(extend("x", Ty::Int, extend("y", Ty::Var(3), Row::Empty))),
        Ty::Record(extend("x", Ty::Str, Row::Empty)),
        Ty::Record(extend("x", Ty::Var(3), Row::Var(7))),
        Ty::Record(extend("x", Ty::Var(2), Row::Empty)),
        Ty::Record(extend(
            "x",
            Ty::Var(2),
            extend("y", Ty::Var(3), Row::Var(7)),
        )),
        Ty::Record(extend("x", Ty::Var(3), extend("y", Ty::Var(2), Row::Empty))),
        Ty::Record(extend("x", Ty::Var(2), extend("y", Ty::Str, Row::Empty))),
        Ty::Record(extend("x", Ty::Foreign("Canvas".into()), Row::Empty)),
        Ty::Foreign("Canvas".into()),
        Ty::Variant(extend("a", Ty::Var(3), Row::Empty)),
        Ty::Variant(extend("a", Ty::Var(3), Row::Var(7))),
        Ty::Variant(extend("a", Ty::Int, extend("b", Ty::Var(4), Row::Empty))),
        Ty::Variant(extend("a", Ty::Foreign("Canvas".into()), Row::Empty)),
        Ty::Variant(extend("a", Ty::Var(2), Row::Empty)),
        Ty::Variant(extend("a", func(vec![Ty::Int], Ty::Int), Row::Empty)),
    ];
    let tails = [
        None,
        Some(Kinds::of(Kind::Eq)),
        Some(Kinds::of(Kind::Appendable)),
        Some(Kinds::of(Kind::Quot)),
    ];
    for (kx, tail) in kinds.into_iter().flat_map(|k| tails.map(|t| (k, t))) {
        for ky in kinds {
            for other in &others {
                let setup = || {
                    let mut u = unifier();
                    if let Some(k) = kx {
                        u.store.set_kinds(1, k);
                    }
                    if let Some(k) = ky {
                        u.store.set_kinds(2, k);
                    }
                    if let Some(k) = tail {
                        u.store.set_row_kinds(7, k);
                    }
                    u.store.set_kinds(4, Kinds::of(Kind::Eq));
                    u
                };
                let (mut plain, mut rest) = (setup(), setup());
                plain.unify(&Ty::Var(1), other, SPAN);
                rest.unify_node(&Ty::Var(1), other, SPAN);
                let seen = |u: &mut Unifier| {
                    (
                        u.resolve(&Ty::Var(1)),
                        u.resolve(&Ty::Var(2)),
                        u.store.kinds.get(&1).copied(),
                        u.store.kinds.get(&2).copied(),
                        u.store.kinds.get(&3).copied(),
                        u.store.kinds.get(&4).copied(),
                        u.store.row_kinds.get(&7).copied(),
                        u.bound.clone(),
                        u.report.raised.len(),
                    )
                };
                assert_eq!(
                    seen(&mut plain),
                    seen(&mut rest),
                    "{kx:?} {ky:?} tail {tail:?} against {other:?}"
                );
            }
        }
    }
}
