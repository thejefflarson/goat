use crate::scheme::inst;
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
    assert!(u.report.raised.is_empty());
    assert_eq!(u.resolve(&Ty::Var(1)), Ty::Int);
    assert_eq!(u.bound, [1]);
}

#[test]
fn between_two_variables_the_newer_binds_to_the_older() {
    let mut u = unifier();
    u.unify(&Ty::Var(2), &Ty::Var(1), SPAN);
    assert_eq!(u.resolve(&Ty::Var(2)), Ty::Var(1));
    assert!(!u.store.subst.contains_key(&1));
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
    assert!(u.store.subst.get(&2).is_none());
    u.view_now();
    assert!(u.store.subst.get(&2).is_some());
}

#[test]
fn a_variable_inside_its_own_tag_becomes_a_recursive_type() {
    let mut u = unifier();
    let under_tag = Ty::Variant(extend("Link", Ty::Var(1), Row::Empty));
    u.unify(&Ty::Var(1), &under_tag, SPAN);
    assert!(u.report.raised.is_empty());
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
    assert_eq!(u.report.forced_absent.len(), 1);
    assert!(matches!(u.report.forced_absent[0].why, Forced::Cycle));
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
    assert!(u.report.raised.is_empty());
    assert_eq!(u.run.assumed.len(), 0);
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
    assert!(u.report.raised.is_empty());
    let wide = Ty::Record(extend("x", Ty::Int, extend("y", Ty::Int, Row::Empty)));
    let narrow = Ty::Record(extend("x", Ty::Int, Row::Var(2)));
    u.unify(&narrow, &wide, SPAN);
    assert!(u.report.raised.is_empty());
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
    assert!(u.report.raised.is_empty());
    let (labels, tail) = row_shape(&u.resolve_row(&Row::Var(1)));
    assert_eq!(labels, ["x"]);
    let banned = u.store.lacks.get(&tail.expect("the row is open")).cloned();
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
    assert!(
        u.store
            .lacks
            .get(&1)
            .is_some_and(|banned| banned.contains("y"))
    );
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
    assert!(u.report.raised.is_empty());
    assert_eq!(u.resolve(&Ty::Var(1)), ABSENT);
    assert_eq!(u.resolve(&Ty::Var(2)), ABSENT);
    assert_eq!(u.report.forced_absent.len(), 1);
    assert_eq!(u.report.forced_absent[0].label, "x");
    assert!(matches!(
        &u.report.forced_absent[0].why,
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
    assert!(u.report.raised.is_empty());
    assert!(u.report.forced_absent.is_empty());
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
    assert!(u.store.kinds.get(&5).is_some());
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
    assert!(u.store.kinds.get(&5).is_some());
    assert_eq!(u.resolve(&Ty::Var(5)), Ty::Var(5));
}

#[test]
fn a_literal_field_of_a_record_asked_for_quot_is_bound_to_float() {
    let mut u = unifier();
    assert!(u.constrain(&Ty::Var(5), Kinds::of(Kind::Literal)).is_ok());
    let record = Ty::Record(extend("x", Ty::Var(5), extend("y", Ty::Var(6), Row::Empty)));
    assert!(u.constrain(&record, Kinds::of(Kind::Quot)).is_ok());
    assert_eq!(u.resolve(&Ty::Var(5)), Ty::Float);
    assert!(u.store.kinds.get(&5).is_none());
    assert!(u.store.kinds.get(&6).is_some_and(|k| k.is_quot()));
    assert_eq!(u.bound, [5]);
}

#[test]
fn a_record_that_may_not_have_a_function_field_forces_an_open_entry_absent() {
    let mut u = unifier();
    u.report.sort_site = Some((SPAN, Some("==")));
    let record = Ty::Record(maybe("f", 1, Ty::func(vec![Ty::Int], Ty::Int), Row::Empty));
    assert!(u.constrain(&record, Kinds::of(Kind::Eq)).is_ok());
    assert_eq!(u.resolve(&Ty::Var(1)), ABSENT);
    assert_eq!(u.report.forced_absent.len(), 1);
    assert!(matches!(
        u.report.forced_absent[0].why,
        Forced::Violation { op: Some("=="), .. }
    ));
}

#[test]
fn a_clash_in_a_list_element_points_at_the_element() {
    let mut u = unifier();
    let element = Span::new(5, 6);
    u.unify_element(&Ty::Int, &Ty::Str, Some(element), SPAN);
    assert_eq!(u.report.raised[0].element, Some((SPAN, element)));
}

#[test]
fn an_element_written_at_the_use_or_in_the_prelude_is_not_pointed_at() {
    let mut u = unifier();
    u.unify_element(&Ty::Int, &Ty::Str, Some(SPAN), SPAN);
    let prelude = Span::in_file(0, 1, crate::span::FileId::Prelude);
    u.unify_element(&Ty::Int, &Ty::Str, Some(prelude), SPAN);
    u.unify_element(&Ty::Int, &Ty::Str, None, SPAN);
    assert!(u.report.raised.iter().all(|r| r.element.is_none()));
}

#[test]
fn an_element_names_only_the_clashes_raised_since_the_last_one_settled() {
    let mut u = unifier();
    let element = Span::new(7, 8);
    u.unify_element(&Ty::Int, &Ty::Str, None, SPAN);
    u.unify_element(&Ty::Bool, &Ty::Str, Some(element), SPAN);
    assert_eq!(u.report.raised[0].element, None);
    assert_eq!(u.report.raised[1].element, Some((SPAN, element)));
}

#[test]
fn a_receiver_variable_unifies_through_its_record() {
    let mut u = unifier();
    let record = Ty::Record(extend("x", Ty::Int, Row::Empty));
    u.store.define_self(1, Rc::new(record.clone()));
    u.unify(&Ty::Var(1), &record, SPAN);
    assert!(u.report.raised.is_empty());
    assert!(!u.store.subst.contains_key(&1));
    u.unify(&Ty::Var(1), &Ty::Int, SPAN);
    assert!(!u.report.raised.is_empty());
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
    assert!(!u.store.subst.contains_key(&1));
}

fn foreign(name: &str) -> Ty {
    Ty::Foreign(name.to_string())
}

#[test]
fn a_foreign_type_unifies_with_itself_and_nothing_else() {
    let mut u = unifier();
    u.unify(&foreign("canvas.image"), &foreign("canvas.image"), SPAN);
    assert!(u.report.raised.is_empty());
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
        assert!(!u.report.raised.is_empty(), "{other:?} met a foreign type");
        let mut u = unifier();
        u.unify(&other, &foreign("canvas.image"), SPAN);
        assert!(!u.report.raised.is_empty(), "{other:?} met a foreign type");
    }
}

#[test]
fn a_variable_takes_a_foreign_type() {
    let mut u = unifier();
    u.unify(&Ty::Var(1), &foreign("canvas.image"), SPAN);
    assert!(u.report.raised.is_empty());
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
    assert!(u.report.raised.is_empty());
}

#[test]
fn a_foreign_type_prints_as_the_name_a_program_writes() {
    assert_eq!(foreign("canvas.image").to_string(), "image");
    assert_eq!(
        Ty::func(vec![foreign("canvas.image"), Ty::Float], Ty::Unit).to_string(),
        "(image, Number) -> Unit"
    );
}

/// `μbinder. [label: binder | tail]`
fn chain(binder: TypeVar, label: &str, tail: Row) -> Ty {
    Ty::Rec(
        binder,
        Arc::new(Ty::Variant(extend(label, Ty::Var(binder), tail))),
    )
}

/// `μbinder. [Empty, Link: {0: Number, 1: binder}]`
fn list(binder: TypeVar) -> Ty {
    let link = Ty::Record(extend(
        "0",
        Ty::Int,
        extend("1", Ty::Var(binder), Row::Empty),
    ));
    Ty::Rec(
        binder,
        Arc::new(Ty::Variant(extend(
            "Empty",
            Ty::Unit,
            extend("Link", link, Row::Empty),
        ))),
    )
}

/// `v_n = (v_{n-1}, v_{n-1})`: a type of 2^n terms that is n nodes as a graph.
fn doubled(u: &mut Unifier, depth: TypeVar) -> Ty {
    for var in 1..=depth {
        if u.store.bound_ty(&var).is_some() {
            continue;
        }
        let below = Ty::Var(var - 1);
        u.store
            .bind_ty(var, Rc::new(Ty::Func(vec![below.clone()], Arc::new(below))));
    }
    Ty::Var(depth)
}

fn unify_clean(a: &Ty, b: &Ty) -> Unifier {
    let mut u = unifier();
    u.unify(a, b, SPAN);
    assert!(u.report.raised.is_empty());
    u
}

#[test]
fn a_variable_an_enclosing_binder_shadows_is_left_alone() {
    let mut u = unifier();
    u.unify(&Ty::Var(7), &Ty::Str, SPAN);
    let shadowed = chain(7, "Link", Row::Empty);
    assert_eq!(u.resolve(&shadowed), shadowed);
    let outside = Ty::func(vec![Ty::Var(7)], shadowed.clone());
    assert_eq!(
        u.resolve(&outside),
        Ty::func(vec![Ty::Str], shadowed.clone())
    );
    let through = Ty::Rec(
        8,
        Arc::new(Ty::Variant(extend(
            "Cons",
            Ty::Record(extend("0", Ty::Var(7), Row::Empty)),
            extend("Link", Ty::Var(8), Row::Empty),
        ))),
    );
    let resolved = u.resolve(&through);
    assert!(resolved.to_string().contains("String"), "{resolved}");
}

#[test]
fn type_variable_ids_stop_at_the_maximum_instead_of_wrapping() {
    let mut u = unifier();
    u.store.skip_ids_to(TypeVar::MAX);
    assert_eq!(u.fresh_id(), TypeVar::MAX);
    assert_eq!(u.fresh_id(), TypeVar::MAX);
}

#[test]
fn recursive_types_that_unfold_to_each_other_unify() {
    let one = chain(100, "A", Row::Empty);
    let two = Ty::Rec(
        101,
        Arc::new(Ty::Variant(extend(
            "A",
            Ty::Variant(extend("A", Ty::Var(101), Row::Empty)),
            Row::Empty,
        ))),
    );
    unify_clean(&one, &two);
    unify_clean(&two, &one);
}

#[test]
fn mutually_recursive_open_shapes_unify_and_share_their_tails() {
    let one = chain(100, "A", Row::Var(1));
    let two = Ty::Rec(
        101,
        Arc::new(Ty::Variant(extend(
            "A",
            Ty::Variant(extend("A", Ty::Var(101), Row::Var(2))),
            Row::Var(2),
        ))),
    );
    let u = unify_clean(&one, &two);
    assert_eq!(u.resolve_row(&Row::Var(1)), u.resolve_row(&Row::Var(2)));
}

#[test]
fn recursive_types_that_differ_are_an_error_not_a_loop() {
    let mut u = unifier();
    u.unify(
        &chain(100, "A", Row::Empty),
        &chain(101, "B", Row::Empty),
        SPAN,
    );
    assert!(!u.report.raised.is_empty());

    let mut u = unifier();
    let finite = Ty::Variant(extend(
        "A",
        Ty::Variant(extend("A", Ty::Int, Row::Empty)),
        Row::Empty,
    ));
    u.unify(&chain(100, "A", Row::Empty), &finite, SPAN);
    assert!(!u.report.raised.is_empty());
}

#[test]
fn a_variable_bound_to_a_type_containing_it_under_a_tag_finishes_as_recursive() {
    let mut u = unifier();
    let under_tag = Ty::Variant(extend("A", Ty::Var(1), Row::Empty));
    u.unify(&Ty::Var(1), &under_tag, SPAN);
    assert!(u.report.raised.is_empty());
    let resolved = u.finish(&Ty::Var(1));
    let Ty::Rec(binder, body) = &resolved else {
        panic!("{resolved}");
    };
    assert_eq!(
        **body,
        Ty::Variant(extend("A", Ty::Var(*binder), Row::Empty))
    );
}

#[test]
fn a_variable_bound_to_a_type_containing_it_outside_a_tag_is_a_cycle() {
    for ty in [
        Ty::func(vec![Ty::Var(1)], Ty::Int),
        Ty::Record(extend("a", Ty::Var(1), Row::Empty)),
        // one mention under a tag does not excuse another outside it
        Ty::Record(extend(
            "a",
            Ty::Var(1),
            extend(
                "b",
                Ty::Variant(extend("A", Ty::Var(1), Row::Empty)),
                Row::Empty,
            ),
        )),
    ] {
        let mut u = unifier();
        u.unify(&Ty::Var(1), &ty, SPAN);
        assert!(
            matches!(failures(&mut u)[..], [UnifyFailure::Cycle { var: 1, .. }]),
            "{ty}"
        );
        assert!(!u.store.subst.contains_key(&1));
    }
}

#[test]
fn a_row_variable_mentioned_only_in_its_own_payload_finishes_as_recursive() {
    let mut u = unifier();
    let row = extend("Link", Ty::Variant(Row::Var(1)), Row::Var(2));
    u.unify_row(&Row::Var(1), &row, SPAN, RowKind::Variant);
    assert!(u.report.raised.is_empty());
    let resolved = u.finish(&Ty::Variant(Row::Var(1)));
    assert!(matches!(resolved, Ty::Rec(..)), "{resolved}");
}

#[test]
fn a_row_variable_that_is_its_own_tail_or_record_field_is_a_row_cycle() {
    for (kind, row) in [
        (RowKind::Variant, extend("A", Ty::Unit, Row::Var(1))),
        (
            RowKind::Record,
            extend("a", Ty::Record(Row::Var(1)), Row::Empty),
        ),
    ] {
        let mut u = unifier();
        u.unify_row(&Row::Var(1), &row, SPAN, kind);
        assert!(
            matches!(failures(&mut u)[..], [UnifyFailure::RowCycle(k)] if k == kind),
            "a row cycle of the kind unified"
        );
    }
}

#[test]
fn a_failure_reads_the_types_as_they_were_when_it_failed() {
    let record = Ty::Record(extend("x", Ty::Var(2), Row::Empty));
    let found = Ty::Func(vec![record, Ty::Var(2)], Arc::new(Ty::Unit));
    let expected = Ty::Func(vec![Ty::Int, Ty::Str], Arc::new(Ty::Unit));
    let mut u = unifier();
    u.unify(&found, &expected, SPAN);
    assert_eq!(u.report.raised.len(), 1);
    assert!(u.store.subst.contains_key(&2));
    let mark = u.report.raised[0].mark;
    u.view(mark);
    assert_eq!(u.resolve(&Ty::Var(2)), Ty::Var(2));
    u.view_now();
    assert_eq!(u.resolve(&Ty::Var(2)), Ty::Str);
}

#[test]
fn a_store_read_at_a_mark_ignores_later_and_replaced_bindings() {
    let mut u = unifier();
    u.store.bind_ty(1, Rc::new(Ty::Int));
    let mark = u.mark();
    u.store.bind_ty(2, Rc::new(Ty::Bool));
    // The table can replace a binding, though the store never does: this reads one back.
    u.store.subst.insert(1, Rc::new(Ty::Str));
    u.view(mark);
    assert_eq!(u.resolve(&Ty::Var(1)), Ty::Int);
    assert_eq!(u.resolve(&Ty::Var(2)), Ty::Var(2));
    u.view_now();
    assert_eq!(u.resolve(&Ty::Var(1)), Ty::Str);
    assert_eq!(u.resolve(&Ty::Var(2)), Ty::Bool);
}

#[test]
fn instantiating_a_recursive_scheme_renames_its_binder() {
    let mut u = unifier();
    let ty = Ty::func(vec![chain(5, "A", Row::Var(7))], Ty::Var(7));
    let mut binders = Vec::new();
    ty.rec_binders(&mut binders);
    let mut instance = || {
        let fresh = inst::instantiate(&mut u.store, &[7], &binders, false);
        inst::rename_ty(&ty, &fresh.minted.renaming)
    };
    let (first, second) = (instance(), instance());
    let binder = |t: &Ty| match t {
        Ty::Func(args, _) => match &args[0] {
            Ty::Rec(b, body) => {
                assert!(
                    matches!(&**body, Ty::Variant(Row::Extend { field, .. }) if **field == Ty::Var(*b))
                );
                *b
            }
            other => panic!("{other}"),
        },
        other => panic!("{other}"),
    };
    let (a, b) = (binder(&first), binder(&second));
    assert!(a != 5 && b != 5 && a != b);
}

#[test]
fn resolving_substitutes_inside_a_recursive_body_only_for_free_variables() {
    let mut u = unifier();
    u.store.bind_ty(1, Rc::new(Ty::Int));
    let rec = Ty::Rec(
        5,
        Arc::new(Ty::Variant(extend(
            "A",
            Ty::Record(extend("0", Ty::Var(1), extend("1", Ty::Var(5), Row::Empty))),
            Row::Empty,
        ))),
    );
    let Ty::Rec(_, body) = u.resolve(&rec) else {
        panic!("lost the binder");
    };
    assert_eq!(body.to_string(), "[A: {0: Number, 1: t5}]",);
}

#[test]
fn strings_and_lists_are_appendable() {
    let mut u = unifier();
    assert!(u.constrain(&Ty::Str, Kinds::of(Kind::Appendable)).is_ok());
    assert!(u.constrain(&list(100), Kinds::of(Kind::Appendable)).is_ok());
    let open = Ty::Variant(extend("Empty", Ty::Unit, Row::Var(1)));
    assert!(u.constrain(&open, Kinds::of(Kind::Appendable)).is_ok());
}

#[test]
fn nothing_else_is_appendable() {
    let mut u = unifier();
    let record = Ty::Record(extend("x", Ty::Int, Row::Empty));
    let shape = Ty::Variant(extend("Circle", Ty::Int, Row::Empty));
    let func = Ty::func(vec![Ty::Int], Ty::Int);
    for ty in [Ty::Int, Ty::Bool, record, shape, func] {
        let violation = u
            .constrain(&ty, Kinds::of(Kind::Appendable))
            .expect_err("not appendable");
        assert_eq!(violation.kind, Kind::Appendable);
        assert_eq!(violation.offender, Offender::Type(ty));
    }
}

#[test]
fn a_variable_is_checked_when_it_is_bound() {
    let mut u = unifier();
    let v = u.fresh();
    assert!(u.constrain(&v, Kinds::of(Kind::Appendable)).is_ok());
    u.unify(&v, &Ty::Str, SPAN);
    assert!(u.report.raised.is_empty());

    let w = u.fresh();
    u.constrain(&w, Kinds::of(Kind::Appendable)).unwrap();
    u.unify(&w, &Ty::Int, SPAN);
    assert!(matches!(
        failures(&mut u)[..],
        [UnifyFailure::Violation { .. }]
    ));
}

#[test]
fn two_constrained_variables_intersect_their_constraints() {
    let mut u = unifier();
    let (a, b) = (u.fresh(), u.fresh());
    u.constrain(&a, Kinds::of(Kind::Appendable)).unwrap();
    u.constrain(&b, Kinds::of(Kind::Numeric)).unwrap();
    u.unify(&a, &b, SPAN);
    assert!(matches!(
        &failures(&mut u)[..],
        [UnifyFailure::Violation { violation, .. }] if violation.offender == Offender::Both
    ));

    let mut u = unifier();
    let (a, b) = (u.fresh(), u.fresh());
    u.constrain(&a, Kinds::of(Kind::Eq)).unwrap();
    u.constrain(&b, Kinds::of(Kind::Numeric)).unwrap();
    u.unify(&a, &b, SPAN);
    u.unify(&b, &Ty::Int, SPAN);
    assert!(u.report.raised.is_empty());
    let func = Ty::func(vec![Ty::Int], Ty::Int);
    let c = u.fresh();
    u.constrain(&c, Kinds::of(Kind::Eq)).unwrap();
    u.unify(&c, &func, SPAN);
    assert!(matches!(
        &failures(&mut u)[..],
        [UnifyFailure::Violation { violation, .. }] if violation.kind == Kind::Eq
    ));
}

#[test]
fn an_open_list_row_refuses_a_tag_that_is_not_part_of_a_list() {
    let list_row = || Ty::Variant(extend("Empty", Ty::Unit, Row::Var(7)));
    let circle = Ty::Variant(extend("Circle", Ty::Int, Row::Var(8)));

    let mut u = unifier();
    u.constrain(&list_row(), Kinds::of(Kind::Appendable))
        .unwrap();
    u.unify(&circle, &list_row(), SPAN);
    assert!(matches!(
        failures(&mut u)[..],
        [UnifyFailure::Unexpected { .. }]
    ));

    let mut u = unifier();
    u.constrain(&list_row(), Kinds::of(Kind::Appendable))
        .unwrap();
    u.unify(&list_row(), &circle, SPAN);
    assert!(matches!(
        &failures(&mut u)[..],
        [UnifyFailure::Violation { violation, .. }] if violation.kind == Kind::Appendable
    ));
}

#[test]
fn a_row_variable_hands_its_constraint_to_the_fields_it_gains() {
    let mut u = unifier();
    let record = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    u.constrain(&record, Kinds::of(Kind::Numeric)).unwrap();
    let grown = Ty::Record(extend("y", Ty::Bool, Row::Var(8)));
    u.unify(&record, &grown, SPAN);
    assert!(matches!(
        &failures(&mut u)[..],
        [UnifyFailure::Violation { violation, .. }] if violation.kind == Kind::Numeric
    ));
}

#[test]
fn types_are_send_and_sync() {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<Ty>();
    assert_send_sync::<Row>();
}

#[test]
fn measuring_a_type_follows_variables_once_however_often_they_are_mentioned() {
    let mut u = unifier();
    let small = doubled(&mut u, 12);
    let huge = doubled(&mut u, 60);
    assert!(u.within_unfold_budget(&small));
    assert!(!u.within_unfold_budget(&huge));
    assert!(!u.within_term_budget(&small));
}

#[test]
fn finished_types_share_what_was_measured_without_changing_the_verdict() {
    let mut u = unifier();
    let small = doubled(&mut u, 12);
    let huge = doubled(&mut u, 60);
    for _ in 0..2 {
        assert!(u.within_finished_budget(&small));
        assert!(!u.within_finished_budget(&huge));
        assert!(u.within_finished_budget(&small));
    }
}

#[test]
fn the_occurs_check_searches_a_shared_part_once() {
    let mut u = unifier();
    let huge = doubled(&mut u, 60);
    assert!(!u.occurs_deep(999, &huge));
    u.store.bind_ty(0, Rc::new(Ty::Var(999)));
    assert!(u.occurs_deep(999, &huge));
}

#[test]
fn resolving_keeps_the_parts_the_substitution_leaves_alone() {
    let mut u = unifier();
    let receiver = Arc::new(Ty::Record(extend("n", Ty::Int, Row::Empty)));
    let before = Ty::Func(vec![Ty::Var(1)], Arc::clone(&receiver));
    u.store.bind_ty(1, Rc::new(Ty::Bool));
    let Ty::Func(args, after) = u.resolve(&Ty::Func(
        vec![Ty::Var(1)],
        Arc::new(Ty::Record(extend("m", before, Row::Empty))),
    )) else {
        panic!("a function resolves to a function");
    };
    assert_eq!(args, [Ty::Bool]);
    let Ty::Record(Row::Extend { field, .. }) = &*after else {
        panic!("the result stays a record");
    };
    let Ty::Func(_, kept) = &**field else {
        panic!("the field stays a function");
    };
    assert!(Arc::ptr_eq(kept, &receiver));
}

#[test]
fn a_variable_resolves_afresh_after_it_is_bound_further() {
    let mut u = unifier();
    u.store
        .bind_ty(1, Rc::new(Ty::Func(vec![Ty::Var(2)], Arc::new(Ty::Int))));
    assert_eq!(
        u.resolve(&Ty::Var(1)),
        Ty::Func(vec![Ty::Var(2)], Arc::new(Ty::Int))
    );
    u.store.bind_ty(2, Rc::new(Ty::Str));
    assert_eq!(
        u.resolve(&Ty::Var(1)),
        Ty::Func(vec![Ty::Str], Arc::new(Ty::Int))
    );
}
