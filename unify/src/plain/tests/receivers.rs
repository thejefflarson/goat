use super::*;

#[test]
fn a_receiver_definition_leaves_a_pair_without_a_receiver_plain() {
    let (mut s, mut p) = (store(), Probe::default());
    s.define_self(5, Rc::new(Ty::Record(Row::Empty)));
    let run = unify_plain(&mut s, &mut p, &Ty::Int, &Ty::Int, 8);
    assert!(run.plain && run.clean);
    assert_eq!(p.escapes, 0);
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &Ty::Int, 8);
    assert!(run.plain && run.clean);
    assert_eq!(p.bound, [1]);
}

#[test]
fn a_receiver_variable_sends_its_pair_to_the_rest_of_the_unifier() {
    let (mut s, mut p) = (store(), Probe::default());
    s.define_self(5, Rc::new(Ty::Record(Row::Empty)));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(5), &Ty::Int, 8);
    assert!(!run.plain);
    assert_eq!(p.escapes, 1);
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &Ty::Var(5), 8);
    assert!(!run.plain);
    assert_eq!(p.escapes, 2);
    assert!(p.bound.is_empty());
}

#[test]
fn a_receiver_met_inside_a_function_escapes_only_that_pair() {
    let (mut s, mut p) = (store(), Probe::default());
    s.define_self(5, Rc::new(Ty::Record(Row::Empty)));
    let a = func(vec![Ty::Var(1), Ty::Var(5)], Ty::Var(2));
    let b = func(vec![Ty::Int, Ty::Int], Ty::Bool);
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(!run.plain);
    assert_eq!(p.escapes, 1);
    assert_eq!(p.bound, [1, 2]);
}
