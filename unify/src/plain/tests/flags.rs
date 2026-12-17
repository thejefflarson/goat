use super::*;

fn flagged(flag: Ty) -> Ty {
    Ty::Record(Row::Extend {
        at: Default::default(),
        label: "x".to_string(),
        field: Arc::new(Ty::Int),
        method: Arc::new(flag),
        rest: Arc::new(Row::Empty),
    })
}

#[test]
fn method_flags_that_are_the_same_constant_unify_without_a_binding() {
    for flag in [PLAIN, METHOD] {
        let (mut s, mut p) = (store(), Probe::default());
        let run = unify_plain(&mut s, &mut p, &flagged(flag.clone()), &flagged(flag), 8);
        assert!(run.plain && run.clean);
        assert!(p.method_flags.is_empty() && p.bound.is_empty());
    }
}

#[test]
fn method_flags_that_are_different_constants_raise_a_method_flag_failure() {
    let (mut s, mut p) = (store(), Probe::default());
    let run = unify_plain(&mut s, &mut p, &flagged(PLAIN), &flagged(METHOD), 8);
    assert!(run.plain && !run.clean && run.refuted);
    assert_eq!(p.method_flags, ["x"]);
    assert_eq!((p.escapes, p.row_escapes, p.clashes), (0, 0, 0));
}

#[test]
fn a_flag_variable_takes_the_other_flag_without_noting_a_binding() {
    for (a, b) in [(Ty::Var(3), METHOD), (METHOD, Ty::Var(3))] {
        let (mut s, mut p) = (store(), Probe::default());
        let run = unify_plain(&mut s, &mut p, &flagged(a), &flagged(b), 8);
        assert!(run.plain && run.clean);
        assert_eq!(read(&s, &Ty::Var(3)), METHOD);
        assert!(p.bound.is_empty());
    }
}

#[test]
fn between_two_flag_variables_the_first_is_bound_to_the_second() {
    let (mut s, mut p) = (store(), Probe::default());
    let run = unify_plain(
        &mut s,
        &mut p,
        &flagged(Ty::Var(3)),
        &flagged(Ty::Var(4)),
        8,
    );
    assert!(run.plain && run.clean);
    assert_eq!(read(&s, &Ty::Var(3)), Ty::Var(4));
    assert_eq!(read(&s, &Ty::Var(4)), Ty::Var(4));
}

#[test]
fn a_flag_variable_unified_with_itself_changes_nothing() {
    let (mut s, mut p) = (store(), Probe::default());
    let run = unify_plain(
        &mut s,
        &mut p,
        &flagged(Ty::Var(3)),
        &flagged(Ty::Var(3)),
        8,
    );
    assert!(run.plain && run.clean);
    assert_eq!(read(&s, &Ty::Var(3)), Ty::Var(3));
}

#[test]
fn a_flag_the_plain_step_cannot_settle_leaves_the_entry_to_the_rest_of_the_unifier() {
    let mut kinded = store();
    kinded.set_kinds(3, Kinds::of(Kind::Eq));
    for (mut s, a, b) in [
        (kinded, Ty::Var(3), PLAIN),
        (store(), func(vec![], Ty::Int), PLAIN),
        (store(), Ty::Var(3), func(vec![], Ty::Int)),
    ] {
        let mut p = Probe::default();
        let run = unify_plain(&mut s, &mut p, &flagged(a), &flagged(b), 8);
        assert!(!run.plain);
        assert_eq!((p.escapes, p.row_escapes), (0, 1));
        assert_eq!(read(&s, &Ty::Var(3)), Ty::Var(3));
    }
}

#[test]
fn a_flag_failure_does_not_stop_the_field_after_it() {
    let (mut s, mut p) = (store(), Probe::default());
    let entry = |flag: Ty, field: Ty| {
        Ty::Record(Row::Extend {
            at: Default::default(),
            label: "x".to_string(),
            field: Arc::new(field),
            method: Arc::new(flag),
            rest: Arc::new(Row::Empty),
        })
    };
    let run = unify_plain(
        &mut s,
        &mut p,
        &entry(PLAIN, Ty::Var(1)),
        &entry(METHOD, Ty::Str),
        8,
    );
    assert!(run.plain && run.refuted);
    assert_eq!(p.method_flags, ["x"]);
    assert_eq!(read(&s, &Ty::Var(1)), Ty::Str);
}
