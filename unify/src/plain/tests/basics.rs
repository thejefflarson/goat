use super::*;

#[test]
fn a_variable_meets_a_function_and_is_bound_to_it() {
    let (mut s, mut p) = (store(), Probe::default());
    let f = func(vec![Ty::Int], Ty::Var(2));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &f, 8);
    assert!(run.plain && run.clean);
    assert_eq!((p.escapes, p.clashes), (0, 0));
    assert_eq!(p.bound, [1]);
    assert_eq!(read(&s, &Ty::Var(1)), f);
}

#[test]
fn functions_unify_argument_by_argument_and_by_result() {
    let (mut s, mut p) = (store(), Probe::default());
    let a = func(vec![Ty::Var(1), Ty::Var(2)], Ty::Var(3));
    let b = func(vec![Ty::Int, Ty::Str], Ty::Bool);
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(run.plain && run.clean);
    assert_eq!(read(&s, &Ty::Var(1)), Ty::Int);
    assert_eq!(read(&s, &Ty::Var(2)), Ty::Str);
    assert_eq!(read(&s, &Ty::Var(3)), Ty::Bool);
    assert_eq!(p.bound, [1, 2, 3]);
}

#[test]
fn the_newer_of_two_variables_is_bound_to_the_older() {
    let (mut s, mut p) = (store(), Probe::default());
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &Ty::Var(2), 8);
    assert!(run.plain && run.clean);
    assert_eq!(p.bound, [2]);
    assert_eq!(read(&s, &Ty::Var(2)), Ty::Var(1));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(2), &Ty::Var(1), 8);
    assert!(run.plain && run.clean);
    assert_eq!(p.bound, [2]);
}

#[test]
fn a_bound_variable_is_followed_to_its_type() {
    let (mut s, mut p) = (store(), Probe::default());
    s.bind_ty(1, Rc::new(Ty::Var(2)));
    s.bind_ty(2, Rc::new(Ty::Int));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &Ty::Int, 8);
    assert!(run.plain && run.clean);
    assert!(p.bound.is_empty());
}

#[test]
fn two_constructors_that_differ_raise_a_clash_and_leave_the_store_alone() {
    let (mut s, mut p) = (store(), Probe::default());
    let run = unify_plain(&mut s, &mut p, &Ty::Int, &Ty::Bool, 8);
    assert!(run.plain && !run.clean);
    assert_eq!((p.clashes, p.escapes), (1, 0));
}

#[test]
fn functions_of_different_arity_raise_an_arity_failure() {
    let (mut s, mut p) = (store(), Probe::default());
    let run = unify_plain(
        &mut s,
        &mut p,
        &func(vec![Ty::Int], Ty::Int),
        &func(vec![], Ty::Int),
        8,
    );
    assert!(run.plain && !run.clean);
    assert_eq!(p.arities, 1);
}

#[test]
fn a_failed_argument_does_not_stop_the_ones_after_it() {
    let (mut s, mut p) = (store(), Probe::default());
    let a = func(vec![Ty::Int, Ty::Var(1)], Ty::Int);
    let b = func(vec![Ty::Bool, Ty::Str], Ty::Int);
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(run.plain && !run.clean);
    assert_eq!(p.clashes, 1);
    assert_eq!(read(&s, &Ty::Var(1)), Ty::Str);
}
