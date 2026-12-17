use crate::span::Span;
use crate::subst::store::Store;
use crate::types::kinds::{Kind, Kinds, Offender};
use crate::types::ty::{ABSENT, PLAIN, Row, Ty, TypeVar};
use crate::unifier::{Forced, RowKind, Unifier, UnifyFailure, row_shape};
use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::Arc;

pub(crate) const SPAN: Span = Span::new(0, 1);

pub(crate) fn unifier() -> Unifier {
    Unifier {
        store: Store {
            next: 1000,
            ..Store::new()
        },
        ..Unifier::default()
    }
}

pub(crate) fn extend(label: &str, field: Ty, rest: Row) -> Row {
    Row::Extend {
        at: Default::default(),
        label: label.to_string(),
        field: Arc::new(field),
        method: Arc::new(PLAIN),
        rest: Arc::new(rest),
    }
}

pub(crate) fn maybe(label: &str, pres: TypeVar, field: Ty, rest: Row) -> Row {
    Row::Maybe {
        label: label.to_string(),
        pres,
        field: Arc::new(field),
        method: Arc::new(PLAIN),
        rest: Arc::new(rest),
    }
}

fn failures(u: &mut Unifier) -> Vec<UnifyFailure> {
    u.take_raised().into_iter().map(|r| r.failure).collect()
}

#[test]
fn a_variable_takes_the_type_it_meets() {
    let mut u = unifier();
    u.unify(&Ty::Var(1), &Ty::Int, SPAN);
    assert!(u.raised.is_empty());
    assert_eq!(u.resolve(&Ty::Var(1)), Ty::Int);
    assert_eq!(u.bound, [1]);
}

#[test]
fn between_two_variables_the_newer_binds_to_the_older() {
    let mut u = unifier();
    u.unify(&Ty::Var(2), &Ty::Var(1), SPAN);
    assert_eq!(u.resolve(&Ty::Var(2)), Ty::Var(1));
    assert!(!u.subst.contains_key(&1));
}

#[test]
fn different_heads_are_a_mismatch_raised_at_the_span() {
    let mut u = unifier();
    u.unify(&Ty::Int, &Ty::Str, SPAN);
    let raised = u.take_raised();
    assert_eq!(raised.len(), 1);
    assert_eq!(raised[0].span, SPAN);
    assert!(matches!(
        raised[0].failure,
        UnifyFailure::Mismatch {
            a: Ty::Int,
            b: Ty::Str
        }
    ));
}

#[test]
fn functions_of_different_arity_are_an_arity_failure() {
    let mut u = unifier();
    let one = Ty::func(vec![Ty::Int], Ty::Int);
    let two = Ty::func(vec![Ty::Int, Ty::Int], Ty::Int);
    u.unify(&one, &two, SPAN);
    assert!(matches!(failures(&mut u)[..], [UnifyFailure::Arity { .. }]));
}

#[test]
fn a_failure_is_read_at_the_marks_taken_when_it_was_raised() {
    let mut u = unifier();
    u.unify(&Ty::Var(1), &Ty::Int, SPAN);
    u.unify(&Ty::Var(1), &Ty::Str, SPAN);
    u.unify(&Ty::Var(2), &Ty::Bool, SPAN);
    let raised = u.take_raised();
    assert_eq!(raised.len(), 1);
    u.view(raised[0].mark);
    assert!(u.subst.get(&2).is_none());
    u.view_now();
    assert!(u.subst.get(&2).is_some());
}

#[test]
fn a_variable_inside_its_own_tag_becomes_a_recursive_type() {
    let mut u = unifier();
    let under_tag = Ty::Variant(extend("Link", Ty::Var(1), Row::Empty));
    u.unify(&Ty::Var(1), &under_tag, SPAN);
    assert!(u.raised.is_empty());
    assert!(matches!(u.resolve(&Ty::Var(1)), Ty::Rec(..)));
}

#[test]
fn a_variable_inside_its_own_function_is_a_cycle() {
    let mut u = unifier();
    let looped = Ty::func(vec![Ty::Var(1)], Ty::Unit);
    u.unify(&Ty::Var(1), &looped, SPAN);
    assert!(matches!(
        failures(&mut u)[..],
        [UnifyFailure::Cycle { var: 1, .. }]
    ));
}

#[test]
fn a_row_variable_inside_its_own_record_field_is_a_row_cycle() {
    let mut u = unifier();
    let row = extend("x", Ty::Record(Row::Var(1)), Row::Empty);
    u.unify_row(&Row::Var(1), &row, SPAN, RowKind::Record);
    assert!(matches!(
        failures(&mut u)[..],
        [UnifyFailure::RowCycle(RowKind::Record)]
    ));
}

#[test]
fn a_row_variable_inside_its_own_optional_entry_cuts_the_entry() {
    let mut u = unifier();
    let row = maybe("x", 2, Ty::Record(Row::Var(1)), Row::Empty);
    u.unify_row(&Row::Var(1), &row, SPAN, RowKind::Record);
    assert!(failures(&mut u).is_empty());
    assert_eq!(u.resolve(&Ty::Var(2)), ABSENT);
    assert_eq!(u.forced_absent.len(), 1);
    assert!(matches!(u.forced_absent[0].why, Forced::Cycle));
}

#[test]
fn every_optional_entry_on_the_path_to_the_row_variable_is_cut() {
    let mut u = unifier();
    let inner = maybe("y", 3, Ty::Record(Row::Var(1)), Row::Empty);
    let row = maybe("x", 2, Ty::Record(inner), Row::Empty);
    u.unify_row(&Row::Var(1), &row, SPAN, RowKind::Record);
    assert!(failures(&mut u).is_empty());
    assert_eq!(u.resolve(&Ty::Var(2)), ABSENT);
    assert_eq!(u.resolve(&Ty::Var(3)), ABSENT);
}

#[test]
fn an_optional_entry_off_the_path_is_kept() {
    let mut u = unifier();
    let off = maybe("z", 4, Ty::Int, Row::Empty);
    let row = maybe("x", 2, Ty::Record(Row::Var(1)), off);
    u.unify_row(&Row::Var(1), &row, SPAN, RowKind::Record);
    assert!(failures(&mut u).is_empty());
    assert_eq!(u.resolve(&Ty::Var(2)), ABSENT);
    assert_eq!(u.resolve(&Ty::Var(4)), Ty::Var(4));
}

#[test]
fn an_entry_that_cannot_be_absent_leaves_the_cycle_an_error() {
    let mut u = unifier();
    let rest = extend("x", Ty::Int, Row::Empty);
    let row = maybe("x", 2, Ty::Record(Row::Var(1)), rest);
    u.unify_row(&Row::Var(1), &row, SPAN, RowKind::Record);
    assert!(matches!(
        failures(&mut u)[..],
        [UnifyFailure::RowCycle(RowKind::Record)]
    ));
}

#[test]
fn the_assumed_set_and_budgets_reset_after_each_unify() {
    let mut u = unifier();
    let one = Ty::Rec(
        100,
        Arc::new(Ty::Variant(extend("A", Ty::Var(100), Row::Empty))),
    );
    let two = Ty::Rec(
        101,
        Arc::new(Ty::Variant(extend(
            "A",
            Ty::Variant(extend("A", Ty::Var(101), Row::Empty)),
            Row::Empty,
        ))),
    );
    u.unify(&one, &two, SPAN);
    assert!(u.raised.is_empty());
    assert_eq!(u.assumed.len(), 0);
}

#[test]
fn a_closed_row_refuses_a_label_it_lacks_and_a_label_it_has_too_few_of() {
    let mut u = unifier();
    let has_x = Ty::Record(extend("x", Ty::Int, Row::Empty));
    u.unify(&has_x, &Ty::Record(Row::Empty), SPAN);
    u.unify(&Ty::Record(Row::Empty), &has_x, SPAN);
    assert!(matches!(
        failures(&mut u)[..],
        [
            UnifyFailure::Unexpected { .. },
            UnifyFailure::Missing { .. }
        ]
    ));
}

#[test]
fn an_open_row_grows_the_field_it_is_asked_for_and_lacks_it_in_the_rest() {
    let mut u = unifier();
    let closed = Ty::Record(extend("x", Ty::Int, Row::Empty));
    let open = Ty::Record(Row::Var(1));
    u.unify(&open, &closed, SPAN);
    assert!(u.raised.is_empty());
    let wide = Ty::Record(extend("x", Ty::Int, extend("y", Ty::Int, Row::Empty)));
    let narrow = Ty::Record(extend("x", Ty::Int, Row::Var(2)));
    u.unify(&narrow, &wide, SPAN);
    assert!(u.raised.is_empty());
    assert_eq!(
        u.resolve_row(&Row::Var(2)),
        extend("y", Ty::Int, Row::Empty)
    );
}

#[test]
fn surfacing_labels_makes_the_shared_tail_lack_them() {
    let mut u = unifier();
    let a = Ty::Record(extend("y", Ty::Int, Row::Var(1)));
    let b = Ty::Record(extend("x", Ty::Int, Row::Var(2)));
    u.unify(&a, &b, SPAN);
    assert!(u.raised.is_empty());
    let (labels, tail) = row_shape(&u.resolve_row(&Row::Var(1)));
    assert_eq!(labels, ["x"]);
    let banned = u.lacks.get(&tail.expect("the row is open")).cloned();
    assert!(banned.is_some_and(|banned| banned.contains("y")));
}

#[test]
fn a_tail_that_lacks_a_label_refuses_to_gain_it() {
    let mut u = unifier();
    u.store.ban_labels(2, BTreeSet::from(["x".to_string()]));
    let again = Ty::Record(extend("x", Ty::Int, Row::Empty));
    u.unify(&Ty::Record(Row::Var(2)), &again, SPAN);
    assert!(matches!(
        failures(&mut u)[..],
        [UnifyFailure::HiddenLabel { forced: None, .. }]
    ));
}

#[test]
fn lacking_a_label_a_row_already_has_names_it() {
    let mut u = unifier();
    let row = extend("x", Ty::Int, Row::Var(1));
    let labels = BTreeSet::from(["x".to_string()]);
    assert_eq!(u.lack(&row, &labels), Some("x".to_string()));
    let other = BTreeSet::from(["y".to_string()]);
    assert_eq!(u.lack(&row, &other), None);
    assert!(u.lacks.get(&1).is_some_and(|banned| banned.contains("y")));
}

#[test]
fn two_open_entries_with_clashing_types_are_decided_absent_with_the_reason() {
    let mut u = unifier();
    let banned = BTreeSet::from(["x".to_string()]);
    u.store.ban_labels(10, banned.clone());
    u.store.ban_labels(11, banned);
    let a = Ty::Record(maybe("x", 1, Ty::Int, Row::Var(10)));
    let b = Ty::Record(maybe("x", 2, Ty::Str, Row::Var(11)));
    u.unify(&a, &b, SPAN);
    assert!(u.raised.is_empty());
    assert_eq!(u.resolve(&Ty::Var(1)), ABSENT);
    assert_eq!(u.resolve(&Ty::Var(2)), ABSENT);
    assert_eq!(u.forced_absent.len(), 1);
    assert_eq!(u.forced_absent[0].label, "x");
    assert!(matches!(
        &u.forced_absent[0].why,
        Forced::Clash {
            a: Ty::Int,
            b: Ty::Str
        }
    ));
}

#[test]
fn two_open_entries_that_can_still_agree_are_unified() {
    let mut u = unifier();
    let a = Ty::Record(maybe("x", 1, Ty::Var(5), Row::Var(10)));
    let b = Ty::Record(maybe("x", 2, Ty::Int, Row::Var(11)));
    u.unify(&a, &b, SPAN);
    assert!(u.raised.is_empty());
    assert!(u.forced_absent.is_empty());
    assert_eq!(u.resolve(&Ty::Var(5)), Ty::Int);
}

#[test]
fn a_present_field_meeting_an_absent_one_is_a_presence_failure() {
    let mut u = unifier();
    u.unify(&Ty::Var(1), &ABSENT, SPAN);
    let a = Ty::Record(maybe("x", 1, Ty::Int, Row::Empty));
    let b = Ty::Record(extend("x", Ty::Int, Row::Empty));
    u.unify(&a, &b, SPAN);
    assert!(matches!(
        failures(&mut u)[..],
        [UnifyFailure::Missing { .. }]
    ));
}

#[test]
fn method_flags_agree_or_fail() {
    let mut u = unifier();
    u.unify_method("f", &Ty::Var(1), &Ty::Int, SPAN);
    assert_eq!(u.resolve(&Ty::Var(1)), Ty::Int);
    u.unify_method("f", &Ty::Int, &Ty::Str, SPAN);
    assert!(matches!(
        failures(&mut u)[..],
        [UnifyFailure::MethodFlag { .. }]
    ));
}

#[test]
fn a_constraint_a_type_cannot_meet_is_a_violation() {
    let mut u = unifier();
    let violation = u
        .constrain(&Ty::Str, Kinds::of(Kind::Numeric))
        .expect_err("a string is not numeric");
    assert_eq!(violation.kind, Kind::Numeric);
    assert_eq!(violation.offender, Offender::Type(Ty::Str));
    assert!(u.constrain(&Ty::Int, Kinds::of(Kind::Numeric)).is_ok());
}

#[test]
fn a_variable_carries_its_constraint_until_it_is_bound() {
    let mut u = unifier();
    assert!(u.constrain(&Ty::Var(5), Kinds::of(Kind::Numeric)).is_ok());
    assert!(u.kinds.get(&5).is_some());
    u.unify(&Ty::Var(5), &Ty::Str, SPAN);
    assert!(matches!(
        failures(&mut u)[..],
        [UnifyFailure::Violation { .. }]
    ));
    assert_eq!(u.resolve(&Ty::Var(5)), Ty::Str);
}

#[test]
fn a_scalar_stays_a_number_after_a_mismatch() {
    let mut u = unifier();
    assert!(u.constrain(&Ty::Var(5), Kinds::of(Kind::Literal)).is_ok());
    u.unify(&Ty::Var(5), &Ty::Str, SPAN);
    assert!(matches!(
        failures(&mut u)[..],
        [UnifyFailure::NotNumber { .. }]
    ));
    assert!(u.kinds.get(&5).is_some());
    assert_eq!(u.resolve(&Ty::Var(5)), Ty::Var(5));
}

#[test]
fn a_literal_field_of_a_record_asked_for_quot_is_bound_to_float() {
    let mut u = unifier();
    assert!(u.constrain(&Ty::Var(5), Kinds::of(Kind::Literal)).is_ok());
    let record = Ty::Record(extend("x", Ty::Var(5), extend("y", Ty::Var(6), Row::Empty)));
    assert!(u.constrain(&record, Kinds::of(Kind::Quot)).is_ok());
    assert_eq!(u.resolve(&Ty::Var(5)), Ty::Float);
    assert!(u.kinds.get(&5).is_none());
    assert!(u.kinds.get(&6).is_some_and(|k| k.is_quot()));
    assert_eq!(u.bound, [5]);
}

#[test]
fn a_record_that_may_not_have_a_function_field_forces_an_open_entry_absent() {
    let mut u = unifier();
    u.sort_site = Some((SPAN, Some("==")));
    let record = Ty::Record(maybe("f", 1, Ty::func(vec![Ty::Int], Ty::Int), Row::Empty));
    assert!(u.constrain(&record, Kinds::of(Kind::Eq)).is_ok());
    assert_eq!(u.resolve(&Ty::Var(1)), ABSENT);
    assert_eq!(u.forced_absent.len(), 1);
    assert!(matches!(
        u.forced_absent[0].why,
        Forced::Violation { op: Some("=="), .. }
    ));
}

#[test]
fn a_clash_in_a_list_element_points_at_the_element() {
    let mut u = unifier();
    let element = Span::new(5, 6);
    u.unify_element(&Ty::Int, &Ty::Str, Some(element), SPAN);
    assert_eq!(u.raised[0].element, Some((SPAN, element)));
}

#[test]
fn an_element_written_at_the_use_or_in_the_prelude_is_not_pointed_at() {
    let mut u = unifier();
    u.unify_element(&Ty::Int, &Ty::Str, Some(SPAN), SPAN);
    let prelude = Span::in_file(0, 1, crate::span::FileId::Prelude);
    u.unify_element(&Ty::Int, &Ty::Str, Some(prelude), SPAN);
    u.unify_element(&Ty::Int, &Ty::Str, None, SPAN);
    assert!(u.raised.iter().all(|r| r.element.is_none()));
}

#[test]
fn an_element_names_only_the_clashes_raised_since_the_last_one_settled() {
    let mut u = unifier();
    let element = Span::new(7, 8);
    u.unify_element(&Ty::Int, &Ty::Str, None, SPAN);
    u.unify_element(&Ty::Bool, &Ty::Str, Some(element), SPAN);
    assert_eq!(u.raised[0].element, None);
    assert_eq!(u.raised[1].element, Some((SPAN, element)));
}

#[test]
fn a_receiver_variable_unifies_through_its_record() {
    let mut u = unifier();
    let record = Ty::Record(extend("x", Ty::Int, Row::Empty));
    u.store.define_self(1, Rc::new(record.clone()));
    u.unify(&Ty::Var(1), &record, SPAN);
    assert!(u.raised.is_empty());
    assert!(!u.subst.contains_key(&1));
    u.unify(&Ty::Var(1), &Ty::Int, SPAN);
    assert!(!u.raised.is_empty());
}

#[test]
fn a_type_over_the_unfolding_budget_is_too_complex_once() {
    let mut u = unifier();
    let mut big = Ty::Int;
    for _ in 0..crate::budget::MAX_UNFOLDED_DEPTH + 2 {
        big = Ty::func(vec![big], Ty::Unit);
    }
    u.unify(&Ty::Var(1), &big, SPAN);
    u.unify(&Ty::Var(2), &big, SPAN);
    let raised = failures(&mut u);
    assert_eq!(raised.len(), 2);
    assert!(raised.iter().all(|f| matches!(f, UnifyFailure::TooComplex)));
    assert!(!u.subst.contains_key(&1));
}

fn foreign(name: &str) -> Ty {
    Ty::Foreign(name.to_string())
}

#[test]
fn a_foreign_type_unifies_with_itself_and_nothing_else() {
    let mut u = unifier();
    u.unify(&foreign("canvas.image"), &foreign("canvas.image"), SPAN);
    assert!(u.raised.is_empty());
    for other in [
        foreign("audio.sound"),
        Ty::Int,
        Ty::Float,
        Ty::Str,
        Ty::Bool,
        Ty::Unit,
        Ty::func(vec![], foreign("canvas.image")),
        Ty::Record(Row::Empty),
    ] {
        let mut u = unifier();
        u.unify(&foreign("canvas.image"), &other, SPAN);
        assert!(!u.raised.is_empty(), "{other:?} met a foreign type");
        let mut u = unifier();
        u.unify(&other, &foreign("canvas.image"), SPAN);
        assert!(!u.raised.is_empty(), "{other:?} met a foreign type");
    }
}

#[test]
fn a_variable_takes_a_foreign_type() {
    let mut u = unifier();
    u.unify(&Ty::Var(1), &foreign("canvas.image"), SPAN);
    assert!(u.raised.is_empty());
    assert_eq!(u.resolve(&Ty::Var(1)), foreign("canvas.image"));
}

#[test]
fn a_foreign_type_is_comparable_and_nothing_more() {
    let image = foreign("canvas.image");
    let mut u = unifier();
    assert!(u.constrain(&image, Kinds::of(Kind::Eq)).is_ok());
    for kind in [
        Kind::Numeric,
        Kind::Ordered,
        Kind::Literal,
        Kind::Quot,
        Kind::Appendable,
    ] {
        let mut u = unifier();
        assert!(u.constrain(&image, Kinds::of(kind)).is_err(), "{kind:?}");
    }
}

#[test]
fn a_variable_comparable_then_bound_to_a_foreign_type_stays_clean() {
    let mut u = unifier();
    u.constrain(&Ty::Var(1), Kinds::of(Kind::Eq)).unwrap();
    u.unify(&Ty::Var(1), &foreign("canvas.image"), SPAN);
    assert!(u.raised.is_empty());
}

#[test]
fn a_foreign_type_prints_as_the_name_a_program_writes() {
    assert_eq!(foreign("canvas.image").to_string(), "image");
    assert_eq!(
        Ty::func(vec![foreign("canvas.image"), Ty::Float], Ty::Unit).to_string(),
        "(image, Number) -> Unit"
    );
}
