use super::*;

#[test]
fn a_row_variable_that_lacks_a_label_binds_to_a_row_without_it() {
    let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    let rest = extend("y", Ty::Str, Row::Empty);
    let closed = Ty::Record(extend("x", Ty::Int, rest.clone()));
    let (mut s, mut p) = (store(), Probe::default());
    ban(&mut s, 7, &["z"]);
    let run = unify_plain(&mut s, &mut p, &open, &closed, 8);
    assert!(run.plain && run.clean);
    assert_eq!((p.escapes, p.row_escapes), (0, 0));
    assert_eq!(row_of(&s, 7), Some(rest));
}

#[test]
fn a_row_variable_that_lacks_a_label_the_row_has_is_left_to_the_rest_of_the_unifier() {
    let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    let closed = Ty::Record(extend("x", Ty::Int, extend("z", Ty::Str, Row::Empty)));
    let (mut s, mut p) = (store(), Probe::default());
    ban(&mut s, 7, &["z"]);
    let run = unify_plain(&mut s, &mut p, &open, &closed, 8);
    assert!(!run.plain);
    assert_eq!((p.escapes, p.row_escapes), (0, 1));
    assert_eq!(row_of(&s, 7), None);
    assert_eq!(lacked(&s, 7), ["z"]);
}

#[test]
fn the_tail_of_the_row_takes_the_labels_the_bound_variable_lacks() {
    let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    let longer = Ty::Record(extend("x", Ty::Int, extend("y", Ty::Str, Row::Var(8))));
    let (mut s, mut p) = (store(), Probe::default());
    ban(&mut s, 7, &["z", "w"]);
    ban(&mut s, 8, &["a"]);
    let run = unify_plain(&mut s, &mut p, &open, &longer, 8);
    assert!(run.plain && run.clean);
    assert_eq!(lacked(&s, 8), ["a", "w", "z"]);
    assert_eq!(lacked(&s, 7), ["w", "z"]);
    assert!(row_of(&s, 7).is_some());
}

#[test]
fn a_tail_behind_a_bound_row_variable_takes_the_labels_and_a_label_behind_it_is_found() {
    let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    let behind = Ty::Record(extend("x", Ty::Int, Row::Var(9)));
    let (mut s, mut p) = (store(), Probe::default());
    s.bind_row(9, Rc::new(extend("y", Ty::Str, Row::Var(8))));
    ban(&mut s, 7, &["z"]);
    let run = unify_plain(&mut s, &mut p, &open, &behind, 8);
    assert!(run.plain && run.clean);
    assert_eq!(lacked(&s, 8), ["z"]);
    assert_eq!(lacked(&s, 9), Vec::<String>::new());

    let (mut s, mut p) = (store(), Probe::default());
    s.bind_row(9, Rc::new(extend("z", Ty::Str, Row::Var(8))));
    ban(&mut s, 7, &["z"]);
    let run = unify_plain(&mut s, &mut p, &open, &behind, 8);
    assert!(!run.plain);
    assert_eq!(p.row_escapes, 1);
    assert_eq!(lacked(&s, 8), Vec::<String>::new());
}

#[test]
fn a_variable_that_lacks_a_label_passes_it_to_the_variable_it_meets() {
    let (mut s, mut p) = (store(), Probe::default());
    ban(&mut s, 7, &["z"]);
    let a = Ty::Record(Row::Var(7));
    let b = Ty::Record(Row::Var(8));
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(run.plain && run.clean);
    assert_eq!(row_of(&s, 7), Some(Row::Var(8)));
    assert_eq!(lacked(&s, 8), ["z"]);
}

#[test]
fn the_labels_pass_on_when_the_row_is_too_big_to_bind() {
    let (mut s, mut p) = (store(), Probe::default());
    p.row_budget = false;
    ban(&mut s, 7, &["z"]);
    let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    let longer = Ty::Record(extend("x", Ty::Int, Row::Var(8)));
    let run = unify_plain(&mut s, &mut p, &open, &longer, 8);
    assert!(run.plain && !run.clean);
    assert_eq!(p.too_complex, 1);
    assert_eq!(row_of(&s, 7), None);
    assert_eq!(lacked(&s, 8), ["z"]);
}

#[test]
fn a_field_of_uncertain_presence_the_lacking_variable_does_not_lack_is_bound_plain() {
    let (mut s, mut p) = (store(), Probe::default());
    ban(&mut s, 7, &["z"]);
    let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    let uncertain = Ty::Record(extend("x", Ty::Int, maybe("y", 5, Ty::Int, Row::Empty)));
    let run = unify_plain(&mut s, &mut p, &open, &uncertain, 8);
    assert!(run.plain && run.clean);
    assert_eq!(p.row_escapes, 0);
    assert!(row_of(&s, 7).is_some());
}

#[test]
fn a_field_of_uncertain_presence_with_a_label_the_variable_lacks_is_left_to_the_rest() {
    let (mut s, mut p) = (store(), Probe::default());
    ban(&mut s, 7, &["y"]);
    let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    let uncertain = Ty::Record(extend("x", Ty::Int, maybe("y", 5, Ty::Int, Row::Empty)));
    let run = unify_plain(&mut s, &mut p, &open, &uncertain, 8);
    assert!(!run.plain);
    assert_eq!(p.row_escapes, 1);
}

#[test]
fn a_row_variable_does_not_bind_to_a_row_that_holds_it_behind_an_uncertain_entry() {
    let (mut s, mut p) = (store(), Probe::default());
    let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    let cyclic = Ty::Record(extend("x", Ty::Int, maybe("y", 5, Ty::Int, Row::Var(7))));
    let run = unify_plain(&mut s, &mut p, &open, &cyclic, 8);
    assert!(!run.plain);
    assert_eq!(p.row_escapes, 1);
    assert_eq!(row_of(&s, 7), None);
}

#[test]
fn a_row_variable_does_not_bind_to_a_row_that_holds_it() {
    let (mut s, mut p) = (store(), Probe::default());
    let inner = Ty::Record(extend("n", Ty::Int, Row::Var(7)));
    let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    let nested = Ty::Record(extend("x", Ty::Int, extend("y", inner, Row::Empty)));
    let run = unify_plain(&mut s, &mut p, &open, &nested, 8);
    assert!(!run.plain);
    assert_eq!((p.escapes, p.row_escapes), (0, 1));
    assert_eq!(row_of(&s, 7), None);
}

#[test]
fn a_row_too_big_to_bind_raises_the_budget_failure() {
    let (mut s, mut p) = (store(), Probe::default());
    p.row_budget = false;
    let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    let closed = Ty::Record(extend("x", Ty::Int, Row::Empty));
    let run = unify_plain(&mut s, &mut p, &open, &closed, 8);
    assert!(run.plain && !run.clean);
    assert_eq!((p.too_complex, p.row_escapes), (1, 0));
    assert_eq!(row_of(&s, 7), None);
}

#[test]
fn a_row_variable_unified_with_itself_changes_nothing() {
    let (mut s, mut p) = (store(), Probe::default());
    let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    let run = unify_plain(&mut s, &mut p, &open, &open, 8);
    assert!(run.plain && run.clean);
    assert_eq!(row_of(&s, 7), None);
}
