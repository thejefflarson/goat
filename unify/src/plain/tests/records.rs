use super::*;

#[test]
fn a_variable_meets_a_record_with_a_row_variable_and_is_bound_to_it() {
    let (mut s, mut p) = (store(), Probe::default());
    let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &open, 8);
    assert!(run.plain && run.clean);
    assert_eq!(p.bound, [1]);
    assert_eq!(read(&s, &Ty::Var(1)), open);
}

#[test]
fn two_open_records_unify_their_fields_and_bind_the_first_row_variable() {
    let (mut s, mut p) = (store(), Probe::default());
    let a = Ty::Record(extend("x", Ty::Var(1), Row::Var(7)));
    let b = Ty::Record(extend("x", Ty::Int, Row::Var(8)));
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(run.plain && run.clean);
    assert_eq!((p.escapes, p.row_escapes, p.entries), (0, 0, 1));
    assert_eq!(read(&s, &Ty::Var(1)), Ty::Int);
    assert_eq!(row_of(&s, 7), Some(Row::Var(8)));
    assert_eq!(row_of(&s, 8), None);
}

#[test]
fn an_open_record_takes_the_rest_of_a_closed_one() {
    let rest = extend("y", Ty::Str, Row::Empty);
    let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    let closed = Ty::Record(extend("x", Ty::Int, rest.clone()));
    for (a, b) in [(&open, &closed), (&closed, &open)] {
        let (mut s, mut p) = (store(), Probe::default());
        let run = unify_plain(&mut s, &mut p, a, b, 8);
        assert!(run.plain && run.clean);
        assert_eq!((p.escapes, p.row_escapes), (0, 0));
        assert_eq!(row_of(&s, 7), Some(rest.clone()));
    }
}

#[test]
fn a_bound_row_variable_is_followed_to_its_row() {
    let (mut s, mut p) = (store(), Probe::default());
    s.bind_row(7, Rc::new(extend("y", Ty::Var(1), Row::Empty)));
    let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    let closed = Ty::Record(extend("x", Ty::Int, extend("y", Ty::Bool, Row::Empty)));
    let run = unify_plain(&mut s, &mut p, &open, &closed, 8);
    assert!(run.plain && run.clean);
    assert_eq!((p.escapes, p.row_escapes), (0, 0));
    assert_eq!(read(&s, &Ty::Var(1)), Ty::Bool);
}

#[test]
fn a_variable_meets_a_closed_record_and_is_bound_to_it() {
    let (mut s, mut p) = (store(), Probe::default());
    let rec = Ty::Record(extend("x", Ty::Var(2), Row::Empty));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &rec, 8);
    assert!(run.plain && run.clean);
    assert_eq!(p.bound, [1]);
    assert_eq!(read(&s, &Ty::Var(1)), rec);
}

#[test]
fn a_variable_does_not_bind_to_a_record_that_holds_it() {
    let (mut s, mut p) = (store(), Probe::default());
    let rec = Ty::Record(extend("x", Ty::Var(1), Row::Empty));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &rec, 8);
    assert!(!run.plain);
    assert_eq!(p.escapes, 1);
    assert!(p.bound.is_empty());
}

#[test]
fn closed_records_with_the_same_labels_unify_field_by_field() {
    let (mut s, mut p) = (store(), Probe::default());
    let a = Ty::Record(extend("x", Ty::Var(1), extend("y", Ty::Var(2), Row::Empty)));
    let b = Ty::Record(extend("x", Ty::Int, extend("y", Ty::Str, Row::Empty)));
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(run.plain && run.clean);
    assert_eq!((p.escapes, p.clashes, p.entries), (0, 0, 2));
    assert_eq!(read(&s, &Ty::Var(1)), Ty::Int);
    assert_eq!(read(&s, &Ty::Var(2)), Ty::Str);
}

#[test]
fn a_failed_field_does_not_stop_the_fields_after_it() {
    let (mut s, mut p) = (store(), Probe::default());
    let a = Ty::Record(extend("x", Ty::Int, extend("y", Ty::Var(1), Row::Empty)));
    let b = Ty::Record(extend("x", Ty::Bool, extend("y", Ty::Str, Row::Empty)));
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(run.plain && !run.clean && run.refuted);
    assert_eq!(p.clashes, 1);
    assert_eq!(read(&s, &Ty::Var(1)), Ty::Str);
}

#[test]
fn closed_rows_whose_labels_do_not_match_raise_the_failure_of_the_missing_label() {
    let closed = |ls: &[&str]| {
        Ty::Record(
            ls.iter()
                .rev()
                .fold(Row::Empty, |rest, l| extend(l, Ty::Int, rest)),
        )
    };
    for (a, b, entries, unexpected, missing) in [
        (closed(&["x"]), closed(&["x", "y"]), 1, &[][..], &["y"][..]),
        (closed(&["x", "y"]), closed(&["x"]), 1, &["y"][..], &[][..]),
        (closed(&["x"]), closed(&["z"]), 0, &["x"][..], &[][..]),
    ] {
        let (mut s, mut p) = (store(), Probe::default());
        let run = unify_plain(&mut s, &mut p, &a, &b, 8);
        assert!(run.plain && !run.clean && run.unclaimed);
        assert_eq!((p.escapes, p.row_escapes, p.entries), (0, 0, entries));
        assert_eq!(p.unexpected, unexpected);
        assert_eq!(p.missing, missing);
    }
}

#[test]
fn closed_records_with_the_labels_in_another_order_unify_field_by_field() {
    let (mut s, mut p) = (store(), Probe::default());
    let a = Ty::Record(extend("x", Ty::Var(1), extend("y", Ty::Int, Row::Empty)));
    let b = Ty::Record(extend("y", Ty::Var(2), extend("x", Ty::Str, Row::Empty)));
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(run.plain && run.clean);
    assert_eq!((p.escapes, p.row_escapes, p.entries), (0, 0, 2));
    assert!(p.grown.is_empty());
    assert_eq!(read(&s, &Ty::Var(1)), Ty::Str);
    assert_eq!(read(&s, &Ty::Var(2)), Ty::Int);
}

#[test]
fn an_open_row_grows_the_label_the_other_record_has_first() {
    let (mut s, mut p) = (store(), Probe::default());
    let a = Ty::Record(extend("x", Ty::Var(1), extend("y", Ty::Int, Row::Empty)));
    let b = Ty::Record(extend("y", Ty::Int, Row::Var(8)));
    ban(&mut s, 8, &["z"]);
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(run.plain && run.clean);
    assert_eq!((p.escapes, p.row_escapes), (0, 0));
    assert_eq!(p.grown, [(8, 1000)]);
    assert_eq!(read(&s, &Ty::Var(1000)), Ty::Var(1));
    assert_eq!(read(&s, &Ty::Var(1002)), PLAIN);
    let Some(Row::Extend { label, field, .. }) = row_of(&s, 8) else {
        panic!("the tail was not grown");
    };
    assert_eq!((label.as_str(), &*field), ("x", &Ty::Var(1000)));
    assert_eq!(row_of(&s, 1001), Some(Row::Empty));
    assert_eq!(lacked(&s, 1001), ["x", "z"]);
    assert_eq!(lacked(&s, 8), ["z"]);
}

#[test]
fn a_tail_that_lacks_the_label_raises_the_failure_of_the_missing_label() {
    let a = Ty::Record(extend("x", Ty::Int, extend("y", Ty::Int, Row::Empty)));
    let b = Ty::Record(extend("y", Ty::Int, Row::Var(8)));
    let (mut s, mut p) = (store(), Probe::default());
    ban(&mut s, 8, &["x"]);
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(run.plain && !run.clean);
    assert_eq!((p.escapes, p.row_escapes), (0, 0));
    assert_eq!(p.unexpected, ["x"]);
    assert_eq!(row_of(&s, 8), None);
}

#[test]
fn variants_unify_tag_by_tag_as_records_do() {
    let (mut s, mut p) = (store(), Probe::default());
    let a = Ty::Variant(extend(
        "some",
        Ty::Var(1),
        extend("none", Ty::Unit, Row::Var(7)),
    ));
    let b = Ty::Variant(extend(
        "some",
        Ty::Int,
        extend("none", Ty::Unit, Row::Empty),
    ));
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(run.plain && run.clean);
    assert_eq!((p.escapes, p.row_escapes, p.entries), (0, 0, 2));
    assert_eq!(read(&s, &Ty::Var(1)), Ty::Int);
    assert_eq!(row_of(&s, 7), Some(Row::Empty));
}

#[test]
fn a_variable_meets_a_variant_and_is_bound_to_it() {
    let (mut s, mut p) = (store(), Probe::default());
    let v = Ty::Variant(extend("a", Ty::Unit, Row::Var(4)));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &v, 8);
    assert!(run.plain && run.clean);
    assert_eq!(read(&s, &Ty::Var(1)), v);
}

#[test]
fn a_variable_does_not_bind_to_a_variant_that_holds_it() {
    let (mut s, mut p) = (store(), Probe::default());
    let v = Ty::Variant(extend("a", Ty::Var(1), Row::Empty));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &v, 8);
    assert!(!run.plain);
    assert_eq!(p.escapes, 1);
}

#[test]
fn variants_that_differ_in_tags_raise_the_failure_of_the_missing_tag() {
    let tags = |ls: &[&str]| {
        Ty::Variant(
            ls.iter()
                .rev()
                .fold(Row::Empty, |rest, l| extend(l, Ty::Unit, rest)),
        )
    };
    let (mut s, mut p) = (store(), Probe::default());
    let run = unify_plain(&mut s, &mut p, &tags(&["a"]), &tags(&["b"]), 8);
    assert!(run.plain && !run.clean);
    assert_eq!((p.row_escapes, p.variant_escapes), (0, 0));
    assert_eq!(p.unexpected, ["a"]);
}

#[test]
fn a_variant_and_a_record_clash() {
    let (mut s, mut p) = (store(), Probe::default());
    let v = Ty::Variant(extend("x", Ty::Int, Row::Empty));
    let r = Ty::Record(extend("x", Ty::Int, Row::Empty));
    let run = unify_plain(&mut s, &mut p, &v, &r, 8);
    assert!(run.plain && run.refuted);
    assert_eq!((p.clashes, p.escapes), (1, 0));
}

#[test]
fn a_record_and_a_function_clash() {
    let (mut s, mut p) = (store(), Probe::default());
    let rec = Ty::Record(extend("x", Ty::Int, Row::Var(4)));
    let run = unify_plain(&mut s, &mut p, &rec, &func(vec![], Ty::Int), 8);
    assert!(run.plain && run.refuted);
    assert_eq!((p.clashes, p.escapes), (1, 0));
}

#[test]
fn records_nest_through_fields_and_functions() {
    let (mut s, mut p) = (store(), Probe::default());
    let inner = |t: Ty| Ty::Record(extend("n", t, Row::Empty));
    let a = func(vec![inner(Ty::Var(1))], inner(Ty::Int));
    let b = func(vec![inner(Ty::Bool)], inner(Ty::Var(2)));
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(run.plain && run.clean);
    assert_eq!(read(&s, &Ty::Var(1)), Ty::Bool);
    assert_eq!(read(&s, &Ty::Var(2)), Ty::Int);
}

#[test]
fn a_record_longer_than_the_fuel_is_left_to_the_rest_of_the_unifier() {
    let (mut s, mut p) = (store(), Probe::default());
    let rec = Ty::Record(extend("x", func(vec![Ty::Int], Ty::Int), Row::Empty));
    let run = unify_plain(&mut s, &mut p, &rec, &rec, 2);
    assert!(!run.plain);
    assert!(p.escapes > 0);
}
