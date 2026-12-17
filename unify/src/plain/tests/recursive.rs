use super::*;

fn links(binder: TypeVar, depth: usize) -> Ty {
    let mut next = Ty::Var(binder);
    for _ in 0..depth {
        next = Ty::Variant(extend("Link", next, Row::Empty));
    }
    Ty::Rec(binder, Arc::new(next))
}

#[test]
fn a_recursive_type_meets_its_own_unfolding() {
    let (mut s, mut p) = (store(), Probe::default());
    let list = links(7, 1);
    let run = unify_plain(&mut s, &mut p, &list, &list.unfold(), 8);
    assert!(run.plain && run.clean && run.unclaimed);
    assert_eq!((p.escapes, p.row_escapes, p.clashes), (0, 0, 0));
    assert_eq!(p.assumed.len(), 1);
}

#[test]
fn two_recursive_types_that_unroll_to_each_other_are_equal_by_assuming_the_pair() {
    let (mut s, mut p) = (store(), Probe::default());
    let (one, two) = (links(100, 1), links(101, 2));
    let run = unify_plain(&mut s, &mut p, &one, &two, 16);
    assert!(run.plain && run.clean && run.unclaimed);
    assert_eq!((p.escapes, p.row_escapes, p.clashes), (0, 0, 0));
    assert_eq!(p.assumed.len(), 2);
}

#[test]
fn a_pair_already_assumed_is_taken_as_equal_without_unfolding() {
    let (mut s, mut p) = (store(), Probe::default());
    let (one, two) = (links(100, 1), links(101, 2));
    p.assumed.push((one.clone(), two.clone()));
    let run = unify_plain(&mut s, &mut p, &one, &two, 16);
    assert!(run.plain && run.clean && run.unclaimed);
    assert_eq!(p.assumed.len(), 1);
}

#[test]
fn a_recursive_type_and_a_constant_clash_once_the_recursive_type_is_unfolded() {
    let (mut s, mut p) = (store(), Probe::default());
    let looping = Ty::Rec(7, Arc::new(func(vec![Ty::Int], Ty::Var(7))));
    let run = unify_plain(&mut s, &mut p, &looping, &Ty::Int, 8);
    assert!(run.plain && !run.clean && run.refuted && run.unclaimed);
    assert_eq!((p.clashes, p.escapes), (1, 0));
}

#[test]
fn a_full_assumed_set_reports_the_budget_spent() {
    let (mut s, mut p) = (store(), Probe::default());
    p.assumed_limit = 1;
    p.assumed = vec![(Ty::Int, Ty::Bool), (Ty::Bool, Ty::Int)];
    let run = unify_plain(&mut s, &mut p, &links(7, 1), &Ty::Variant(Row::Empty), 8);
    assert!(run.plain && !run.clean && run.unclaimed);
    assert_eq!((p.too_complex, p.escapes), (1, 0));
}

#[test]
fn a_recursive_type_over_budget_reports_the_budget_spent() {
    let (mut s, mut p) = (store(), Probe::default());
    p.within_budget = false;
    let run = unify_plain(&mut s, &mut p, &links(7, 1), &Ty::Variant(Row::Empty), 8);
    assert!(run.plain && !run.clean && run.unclaimed);
    assert_eq!((p.too_complex, p.escapes), (1, 0));
}

#[test]
fn a_recursive_type_reached_through_a_bound_variable_is_unfolded() {
    let (mut s, mut p) = (store(), Probe::default());
    let list = links(7, 1);
    s.bind_ty(2, Rc::new(list.clone()));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(2), &list.unfold(), 8);
    assert!(run.plain && run.clean && run.unclaimed);
    assert_eq!(p.escapes, 0);
}

#[test]
fn a_variable_meets_a_recursive_type_and_is_bound_to_it() {
    let (mut s, mut p) = (store(), Probe::default());
    let list = links(7, 1);
    let run = unify_plain(&mut s, &mut p, &list, &Ty::Var(1), 8);
    assert!(run.plain && run.clean && !run.unclaimed);
    assert_eq!(p.bound, [1]);
    assert_eq!(read(&s, &Ty::Var(1)), list);
}

#[test]
fn unfolding_stops_at_the_fuel() {
    let (mut s, mut p) = (store(), Probe::default());
    let (one, two) = (links(100, 1), links(101, 2));
    let run = unify_plain(&mut s, &mut p, &one, &two, 2);
    assert!(!run.plain);
    assert_eq!(p.escapes, 1);
}
