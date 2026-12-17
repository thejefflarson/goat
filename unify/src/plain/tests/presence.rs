use super::*;

#[test]
fn an_entry_of_uncertain_presence_meeting_an_extension_becomes_present() {
    let (mut s, mut p) = (store(), Probe::default());
    let maybe = Ty::Record(maybe("x", 5, Ty::Var(6), Row::Empty));
    let closed = Ty::Record(extend("x", Ty::Int, Row::Empty));
    let run = unify_plain(&mut s, &mut p, &maybe, &closed, 8);
    assert!(run.plain && run.clean);
    assert_eq!((p.escapes, p.row_escapes), (0, 0));
    assert_eq!(read(&s, &Ty::Var(5)), Ty::Unit);
    assert_eq!(read(&s, &Ty::Var(6)), Ty::Int);
}

#[test]
fn an_extension_meeting_an_entry_of_uncertain_presence_makes_it_present() {
    let (mut s, mut p) = (store(), Probe::default());
    let closed = Ty::Record(extend("x", Ty::Int, Row::Empty));
    let maybe = Ty::Record(maybe("x", 5, Ty::Var(6), Row::Empty));
    let run = unify_plain(&mut s, &mut p, &closed, &maybe, 8);
    assert!(run.plain && run.clean);
    assert_eq!(read(&s, &Ty::Var(5)), Ty::Unit);
    assert_eq!(read(&s, &Ty::Var(6)), Ty::Int);
}

#[test]
fn two_entries_of_uncertain_presence_share_one_presence() {
    let (mut s, mut p) = (store(), Probe::default());
    let a = Ty::Record(maybe("x", 5, Ty::Var(6), Row::Var(10)));
    let b = Ty::Record(maybe("x", 7, Ty::Int, Row::Var(11)));
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(run.plain && run.clean);
    assert_eq!(read(&s, &Ty::Var(5)), Ty::Var(7));
    assert_eq!(read(&s, &Ty::Var(6)), Ty::Int);
    assert_eq!(row_of(&s, 10), Some(Row::Var(11)));
}

#[test]
fn two_entries_whose_fields_could_clash_are_left_to_the_rest() {
    let (mut s, mut p) = (store(), Probe::default());
    let a = Ty::Record(maybe("x", 5, Ty::Int, Row::Empty));
    let b = Ty::Record(maybe("x", 7, Ty::Str, Row::Empty));
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(!run.plain);
    assert_eq!((p.escapes, p.row_escapes), (0, 1));
    assert_eq!(read(&s, &Ty::Var(5)), Ty::Var(5));
}

fn maybe_row(label: &str, pres: TypeVar) -> Row {
    maybe(label, pres, Ty::Int, Row::Empty)
}

#[test]
fn an_entry_of_uncertain_presence_against_a_closed_end_is_absent() {
    let (mut s, mut p) = (store(), Probe::default());
    let maybe = Ty::Record(maybe("x", 5, Ty::Int, Row::Empty));
    let closed = Ty::Record(Row::Empty);
    let run = unify_plain(&mut s, &mut p, &maybe, &closed, 8);
    assert!(run.plain && run.clean && run.unclaimed);
    assert_eq!((p.escapes, p.row_escapes), (0, 0));
    assert_eq!(read(&s, &Ty::Var(5)), Ty::Bool);
}

#[test]
fn a_closed_end_against_an_entry_of_uncertain_presence_is_absent() {
    let (mut s, mut p) = (store(), Probe::default());
    let closed = Ty::Record(Row::Empty);
    let maybe = Ty::Record(maybe("x", 5, Ty::Int, maybe_row("y", 6)));
    let run = unify_plain(&mut s, &mut p, &closed, &maybe, 8);
    assert!(run.plain && run.clean && run.unclaimed);
    assert_eq!((p.escapes, p.row_escapes), (0, 0));
    assert_eq!(read(&s, &Ty::Var(5)), Ty::Bool);
    assert_eq!(read(&s, &Ty::Var(6)), Ty::Bool);
}

#[test]
fn an_absent_entry_leaves_the_row_behind_it_to_meet_the_closed_end() {
    let (mut s, mut p) = (store(), Probe::default());
    let maybe = Ty::Record(maybe("x", 5, Ty::Int, extend("y", Ty::Int, Row::Empty)));
    let closed = Ty::Record(Row::Empty);
    let run = unify_plain(&mut s, &mut p, &maybe, &closed, 8);
    assert!(run.plain && !run.clean);
    assert_eq!((p.escapes, p.row_escapes), (0, 0));
    assert_eq!(p.unexpected, ["y"]);
    assert_eq!(read(&s, &Ty::Var(5)), Ty::Bool);
}

#[test]
fn an_extension_finds_its_label_past_an_entry_of_uncertain_presence() {
    let (mut s, mut p) = (store(), Probe::default());
    let closed = Ty::Record(extend("y", Ty::Int, Row::Empty));
    let open = Ty::Record(maybe("x", 5, Ty::Int, Row::Var(7)));
    let run = unify_plain(&mut s, &mut p, &closed, &open, 8);
    assert!(run.plain && run.clean && run.unclaimed);
    assert_eq!((p.escapes, p.row_escapes), (0, 0));
    assert_eq!(read(&s, &Ty::Var(5)), Ty::Bool);
    let grown = row_of(&s, 7).expect("the row variable grew");
    assert!(matches!(grown, Row::Extend { ref label, .. } if label == "y"));
}

#[test]
fn an_extension_whose_label_is_behind_an_entry_of_uncertain_presence_unifies_the_field() {
    let (mut s, mut p) = (store(), Probe::default());
    let closed = Ty::Record(extend("y", Ty::Var(1), Row::Empty));
    let open = Ty::Record(maybe("x", 5, Ty::Int, extend("y", Ty::Int, Row::Empty)));
    let run = unify_plain(&mut s, &mut p, &closed, &open, 8);
    assert!(run.plain && run.clean);
    assert_eq!(read(&s, &Ty::Var(1)), Ty::Int);
    assert_eq!(read(&s, &Ty::Var(5)), Ty::Bool);
}

#[test]
fn an_extension_does_not_pass_a_row_variable_that_lacks_its_label() {
    let (mut s, mut p) = (store(), Probe::default());
    ban(&mut s, 7, &["y"]);
    let closed = Ty::Record(extend("y", Ty::Int, Row::Empty));
    let open = Ty::Record(maybe("x", 5, Ty::Int, Row::Var(7)));
    let run = unify_plain(&mut s, &mut p, &closed, &open, 8);
    assert!(!run.plain);
    assert_eq!(p.row_escapes, 1);
}

#[test]
fn an_entry_of_uncertain_presence_finds_its_label_past_an_extension() {
    let (mut s, mut p) = (store(), Probe::default());
    let open = Ty::Record(maybe("x", 5, Ty::Int, extend("y", Ty::Var(1), Row::Empty)));
    let closed = Ty::Record(extend("y", Ty::Int, extend("x", Ty::Var(2), Row::Empty)));
    let run = unify_plain(&mut s, &mut p, &open, &closed, 8);
    assert!(run.plain && run.clean && run.unclaimed);
    assert_eq!((p.escapes, p.row_escapes), (0, 0));
    assert_eq!(read(&s, &Ty::Var(5)), Ty::Unit);
    assert_eq!(read(&s, &Ty::Var(1)), Ty::Int);
    assert_eq!(read(&s, &Ty::Var(2)), Ty::Int);
}

#[test]
fn an_entry_of_uncertain_presence_whose_label_the_extensions_lack_is_absent() {
    let (mut s, mut p) = (store(), Probe::default());
    let open = Ty::Record(maybe("x", 5, Ty::Int, extend("y", Ty::Var(1), Row::Empty)));
    let closed = Ty::Record(extend("y", Ty::Int, Row::Empty));
    let run = unify_plain(&mut s, &mut p, &open, &closed, 8);
    assert!(run.plain && run.clean && run.unclaimed);
    assert_eq!((p.escapes, p.row_escapes), (0, 0));
    assert_eq!(read(&s, &Ty::Var(5)), Ty::Bool);
    assert_eq!(read(&s, &Ty::Var(1)), Ty::Int);
}

#[test]
fn an_absent_entry_that_meets_an_extension_leaves_the_missing_label_to_the_rest() {
    let (mut s, mut p) = (store(), Probe::default());
    let open = Ty::Record(maybe("x", 5, Ty::Int, Row::Empty));
    let closed = Ty::Record(extend("y", Ty::Int, Row::Empty));
    let run = unify_plain(&mut s, &mut p, &open, &closed, 8);
    assert!(run.plain && !run.clean);
    assert_eq!((p.escapes, p.row_escapes), (0, 0));
    assert_eq!(p.missing, ["y"]);
    assert_eq!(read(&s, &Ty::Var(5)), Ty::Bool);
}

#[test]
fn an_entry_of_uncertain_presence_is_absent_against_a_tail_that_lacks_its_label() {
    let (mut s, mut p) = (store(), Probe::default());
    ban(&mut s, 7, &["x"]);
    let open = Ty::Record(maybe("x", 5, Ty::Int, Row::Var(8)));
    let closed = Ty::Record(extend("y", Ty::Int, Row::Var(7)));
    let run = unify_plain(&mut s, &mut p, &open, &closed, 8);
    assert!(run.plain && run.clean && run.unclaimed);
    assert_eq!((p.escapes, p.row_escapes), (0, 0));
    assert_eq!(read(&s, &Ty::Var(5)), Ty::Bool);
    assert!(matches!(row_of(&s, 8), Some(Row::Extend { ref label, .. }) if label == "y"));
}

#[test]
fn an_entry_of_uncertain_presence_does_not_grow_the_tail_it_would_have_to_grow() {
    let (mut s, mut p) = (store(), Probe::default());
    let open = Ty::Record(maybe("x", 5, Ty::Int, Row::Empty));
    let closed = Ty::Record(extend("y", Ty::Int, Row::Var(7)));
    let run = unify_plain(&mut s, &mut p, &open, &closed, 8);
    assert!(!run.plain);
    assert_eq!((p.escapes, p.row_escapes), (0, 1));
    assert_eq!(read(&s, &Ty::Var(5)), Ty::Var(5));
    assert_eq!(row_of(&s, 7), None);
}

#[test]
fn an_entry_of_uncertain_presence_with_kinds_against_an_extension_is_left_to_the_rest() {
    let (mut s, mut p) = (store(), Probe::default());
    s.set_kinds(5, Kinds::default().with(Kind::Numeric));
    let open = Ty::Record(maybe("x", 5, Ty::Int, Row::Empty));
    let closed = Ty::Record(extend("y", Ty::Int, Row::Empty));
    let run = unify_plain(&mut s, &mut p, &open, &closed, 8);
    assert!(!run.plain);
    assert_eq!((p.escapes, p.row_escapes), (0, 1));
    assert_eq!(read(&s, &Ty::Var(5)), Ty::Var(5));
}

#[test]
fn two_entries_whose_fields_clash_are_both_decided_absent() {
    let (mut s, mut p) = (store(), Probe::default());
    p.clashing_fields = true;
    let a = Ty::Record(maybe("x", 5, Ty::Int, Row::Empty));
    let b = Ty::Record(maybe("x", 6, Ty::Str, Row::Empty));
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(run.plain && run.clean && run.unclaimed);
    assert_eq!((p.escapes, p.row_escapes), (0, 0));
    assert_eq!(p.forced, ["x"]);
    assert_eq!(read(&s, &Ty::Var(5)), Ty::Bool);
    assert_eq!(read(&s, &Ty::Var(6)), Ty::Bool);
}

#[test]
fn entries_whose_fields_might_agree_are_not_decided_absent() {
    let (mut s, mut p) = (store(), Probe::default());
    let a = Ty::Record(maybe("x", 5, Ty::Int, Row::Empty));
    let b = Ty::Record(maybe("x", 6, Ty::Str, Row::Empty));
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(!run.plain);
    assert_eq!((p.row_escapes, p.forced.len()), (1, 0));
}

#[test]
fn entries_whose_rows_may_gain_the_label_are_not_decided_absent() {
    let (mut s, mut p) = (store(), Probe::default());
    p.clashing_fields = true;
    let a = Ty::Record(maybe("x", 5, Ty::Int, Row::Var(7)));
    let b = Ty::Record(maybe("x", 6, Ty::Str, Row::Empty));
    let run = unify_plain(&mut s, &mut p, &a, &b, 8);
    assert!(!run.plain);
    assert_eq!((p.row_escapes, p.forced.len()), (1, 0));
    assert_eq!(read(&s, &Ty::Var(5)), Ty::Var(5));
}

#[test]
fn an_entry_whose_presence_is_absent_is_left_to_the_rest() {
    let (mut s, mut p) = (store(), Probe::default());
    s.bind_ty(5, Rc::new(Ty::Bool));
    let maybe = Ty::Record(maybe("x", 5, Ty::Int, Row::Empty));
    let closed = Ty::Record(extend("x", Ty::Int, Row::Empty));
    let run = unify_plain(&mut s, &mut p, &maybe, &closed, 8);
    assert!(!run.plain);
    assert_eq!((p.escapes, p.row_escapes), (0, 1));
}
