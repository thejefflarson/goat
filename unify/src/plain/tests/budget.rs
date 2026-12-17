use super::*;

#[test]
fn a_pair_too_deep_for_the_fuel_is_left_to_the_rest_of_the_unifier() {
    let (mut s, mut p) = (store(), Probe::default());
    let nested = func(vec![func(vec![Ty::Int], Ty::Int)], Ty::Int);
    let run = unify_plain(&mut s, &mut p, &nested, &nested, 2);
    assert!(!run.plain);
    assert!(p.escapes > 0);
}

#[test]
fn a_type_over_the_budget_is_reported_and_not_bound() {
    let (mut s, mut p) = (store(), Probe::default());
    p.within_budget = false;
    let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &Ty::Int, 8);
    assert!(run.plain && !run.clean);
    assert_eq!(p.too_complex, 1);
    assert!(p.bound.is_empty());
    assert!(matches!(head(&s, &Ty::Var(1)), Head::Itself));
}

/// A test thread has 2 MiB of stack, as the browser's worker has; a record of the longest
/// row the walk takes whole must not overflow it.
fn on_a_small_stack(work: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(work)
        .unwrap()
        .join()
        .unwrap();
}

fn long_row(fields: usize, tail: Row) -> Row {
    (0..fields).rev().fold(tail, |rest, i| {
        extend(&format!("f{i}"), Ty::Var(i as TypeVar), rest)
    })
}

#[test]
fn a_thousand_field_open_record_unifies_on_a_small_stack() {
    on_a_small_stack(|| {
        let (mut s, mut p) = (store(), Probe::default());
        ban(&mut s, 2_000, &["z"]);
        let a = Ty::Record(long_row(1_000, Row::Var(2_000)));
        let b = Ty::Record(long_row(1_000, Row::Var(2_001)));
        let run = unify_plain(&mut s, &mut p, &a, &b, 8);
        assert!(run.plain && run.clean);
        assert_eq!((p.escapes, p.row_escapes, p.entries), (0, 0, 1_000));
        assert_eq!(lacked(&s, 2_001), ["z"]);
    });
}

#[test]
fn a_chain_of_bound_row_variables_is_walked_on_a_small_stack() {
    on_a_small_stack(|| {
        let (mut s, mut p) = (store(), Probe::default());
        let links = 1_400;
        for i in 0..links {
            s.bind_row(
                3_000 + i,
                Rc::new(extend("y", Ty::Int, Row::Var(3_001 + i))),
            );
        }
        ban(&mut s, 7, &["z"]);
        let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
        let chain = Ty::Record(extend("x", Ty::Int, Row::Var(3_000)));
        let run = unify_plain(&mut s, &mut p, &open, &chain, 8);
        assert!(run.plain && run.clean);
        assert_eq!(lacked(&s, 3_000 + links), ["z"]);
    });
}
