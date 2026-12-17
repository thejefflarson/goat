use super::*;

#[test]
fn surfacing_leaves_a_kinded_tail_or_the_end_of_the_ids_to_the_rest_of_the_unifier() {
    let a = Ty::Record(extend("x", Ty::Int, extend("y", Ty::Int, Row::Empty)));
    let b = Ty::Record(extend("y", Ty::Int, Row::Var(8)));
    let mut kinded = store();
    kinded.set_row_kinds(8, Kinds::of(Kind::Eq));
    let near_the_end = Store {
        next: u32::MAX - 4,
        ..Store::new()
    };
    for mut s in [kinded, near_the_end] {
        let mut p = Probe::default();
        let run = unify_plain(&mut s, &mut p, &a, &b, 8);
        assert!(!run.plain);
        assert_eq!((p.escapes, p.row_escapes), (0, 1));
        assert!(p.grown.is_empty());
        assert_eq!(row_of(&s, 8), None);
    }
}

fn kinded_tail_run(kinds: Kinds, label: &str) -> (Store, Probe, crate::plain::Run) {
    let (mut s, mut p) = (store(), Probe::default());
    s.set_row_kinds(8, kinds);
    let a = Ty::Record(extend(label, Ty::Var(2), Row::Var(9)));
    let b = Ty::Record(maybe("x", 5, Ty::Int, Row::Var(8)));
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    (s, p, run)
}

fn kinds_of_var(s: &Store, t: Ty) -> Option<Kinds> {
    let Ty::Var(v) = read(s, &t) else {
        panic!("the field was bound");
    };
    s.kinds_of(&v)
}

#[test]
fn a_kinded_row_variable_grows_for_an_entry_of_uncertain_presence() {
    let (s, p, run) = kinded_tail_run(Kinds::of(Kind::Eq), "y");
    assert!(run.plain);
    assert_eq!((p.escapes, p.row_escapes), (0, 0));
    assert_eq!(p.grown, [(8, 1000)]);
    let Some(Row::Extend { label, .. }) = row_of(&s, 8) else {
        panic!("the tail was not grown");
    };
    assert_eq!(label.as_str(), "y");
    assert_eq!(lacked(&s, 1001), ["y"]);
}

#[test]
fn the_fresh_field_and_rest_carry_the_kinds_of_the_row_variable() {
    let numeric = Kinds::of(Kind::Numeric);
    let (s, p, run) = kinded_tail_run(numeric, "y");
    assert!(run.plain);
    assert_eq!(p.grown, [(8, 1000)]);
    assert_eq!(kinds_of_var(&s, Ty::Var(1000)), Some(numeric));
    assert_eq!(s.row_kinds_of(&1001).or(s.row_kinds_of(&9)), Some(numeric));
    assert_eq!(s.row_kinds_of(&8), Some(numeric));
}

#[test]
fn the_fresh_field_drops_appendable() {
    let appendable = Kinds::of(Kind::Appendable);
    let (s, p, _) = kinded_tail_run(appendable, "Link");
    assert_eq!(p.grown, [(8, 1000)]);
    assert_eq!(
        kinds_of_var(&s, Ty::Var(1000)),
        Some(appendable.for_fields())
    );
    assert_eq!(
        s.row_kinds_of(&1001).or(s.row_kinds_of(&9)),
        Some(appendable)
    );
}

#[test]
fn an_appendable_row_variable_still_escapes_for_a_label_that_is_no_list_tag() {
    let (s, p, run) = kinded_tail_run(Kinds::of(Kind::Appendable), "y");
    assert!(!run.plain);
    assert_eq!((p.escapes, p.row_escapes), (0, 1));
    assert!(p.grown.is_empty());
    assert_eq!(row_of(&s, 8), None);
}

#[test]
fn surfacing_a_row_too_big_to_unfold_raises_the_budget_failure() {
    let (mut s, mut p) = (store(), Probe::default());
    p.row_budget = false;
    let a = Ty::Record(extend("x", Ty::Int, Row::Empty));
    let b = Ty::Record(extend("y", Ty::Int, extend("x", Ty::Int, Row::Empty)));
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(run.plain && !run.clean);
    assert_eq!((p.too_complex, p.row_escapes), (1, 0));
}

#[test]
fn surfaced_labels_are_unified_with_their_fields_and_flags() {
    let (mut s, mut p) = (store(), Probe::default());
    let flagged_x = |flag: Ty, rest: Row| Row::Extend {
        at: Default::default(),
        label: "x".to_string(),
        field: Arc::new(Ty::Int),
        method: Arc::new(flag),
        rest: Arc::new(rest),
    };
    let a = Ty::Record(flagged_x(PLAIN, extend("y", Ty::Int, Row::Empty)));
    let b = Ty::Record(extend("y", Ty::Int, flagged_x(METHOD, Row::Empty)));
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(run.plain && !run.clean && run.refuted);
    assert_eq!(
        (p.method_flags.as_slice(), p.row_escapes),
        (["x".to_string()].as_slice(), 0)
    );
}
