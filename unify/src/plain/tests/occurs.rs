use super::*;

#[test]
fn an_occurs_hit_is_left_to_the_rest_of_the_unifier() {
    let (mut s, mut p) = (store(), Probe::default());
    let run = unify_plain(
        &mut s,
        &mut p,
        &Ty::Var(1),
        &func(vec![Ty::Var(1)], Ty::Int),
        8,
    );
    assert!(!run.plain);
    assert_eq!(p.escapes, 1);
}

#[test]
fn an_occurs_hit_through_a_binding_is_left_to_the_rest_of_the_unifier() {
    let (mut s, mut p) = (store(), Probe::default());
    let run = unify_plain(
        &mut s,
        &mut p,
        &Ty::Var(2),
        &func(vec![Ty::Var(1)], Ty::Int),
        8,
    );
    assert!(run.plain && run.clean);
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &Ty::Var(2), 8);
    assert!(!run.plain);
    assert_eq!(p.escapes, 1);
    assert_eq!(p.bound, [2]);
}

#[test]
fn a_variable_meets_a_function_over_a_recursive_type_and_is_bound_to_it() {
    let (mut s, mut p) = (store(), Probe::default());
    let over_variant = func(vec![Ty::Rec(7, Arc::new(Ty::Variant(Row::Empty)))], Ty::Int);
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &over_variant, 8);
    assert!(run.plain && run.clean && !run.unclaimed);
    assert_eq!(p.escapes, 0);
    assert_eq!(p.bound, [1]);
}

#[test]
fn a_variable_inside_a_recursive_type_it_is_bound_to_is_left_to_the_rest_of_the_unifier() {
    let (mut s, mut p) = (store(), Probe::default());
    let list = Ty::Rec(
        7,
        Arc::new(Ty::Variant(extend("Link", Ty::Var(1), Row::Empty))),
    );
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &list, 8);
    assert!(!run.plain);
    assert_eq!(p.escapes, 1);
    assert!(p.bound.is_empty());
}

#[test]
fn an_occurs_hit_through_a_bound_row_variable_is_left_to_the_rest_of_the_unifier() {
    let (mut s, mut p) = (store(), Probe::default());
    s.bind_row(7, Rc::new(extend("y", Ty::Var(1), Row::Empty)));
    let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &open, 8);
    assert!(!run.plain);
    assert_eq!(p.escapes, 1);
    assert!(p.bound.is_empty());
}

#[test]
fn a_type_the_occurs_walk_cannot_finish_is_left_to_the_rest_of_the_unifier() {
    let (mut s, mut p) = (store(), Probe::default());
    let wide = func(vec![Ty::Int; OCCURS_WORK as usize], Ty::Int);
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &wide, 8);
    assert!(!run.plain);
    assert_eq!(p.escapes, 1);

    let mut deep = Ty::Int;
    for _ in 0..OCCURS_DEPTH {
        deep = func(vec![deep], Ty::Int);
    }
    let run = unify_plain(&mut s, &mut p, &Ty::Var(2), &deep, 8);
    assert!(!run.plain);
    assert_eq!(p.escapes, 2);
}

#[test]
fn the_occurs_walk_outlasts_every_type_the_unfolding_budget_lets_through() {
    assert!(OCCURS_WORK as usize > crate::budget::MAX_UNFOLDED_TERMS);
    assert!(OCCURS_DEPTH as usize > crate::budget::MAX_UNFOLDED_DEPTH);
}
