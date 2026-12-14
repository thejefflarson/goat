use crate::kinds::{Kind, Kinds, Offender};
use crate::span::Span;
use crate::store::Store;
use crate::ty::{ABSENT, METHOD, Origin, PLAIN, Row, Ty, TypeVar};
use crate::unifier::{Forced, RowKind, Unifier, UnifyFailure, row_shape};
use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::Arc;

const SPAN: Span = Span::new(0, 1);

fn unifier() -> Unifier {
    Unifier {
        store: Store {
            next: 1000,
            ..Store::new()
        },
        ..Unifier::default()
    }
}

fn extend(label: &str, field: Ty, rest: Row) -> Row {
    Row::Extend {
        at: Default::default(),
        label: label.to_string(),
        field: Arc::new(field),
        method: Arc::new(PLAIN),
        rest: Arc::new(rest),
    }
}

fn maybe(label: &str, pres: TypeVar, field: Ty, rest: Row) -> Row {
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

mod plain_fragment {
    use super::*;
    use crate::plain::{Assume, Head, OCCURS_DEPTH, OCCURS_WORK, Outside, head, unify_plain};

    struct Probe {
        escapes: usize,
        row_escapes: usize,
        variant_escapes: usize,
        method_flags: Vec<String>,
        row_budget: bool,
        clashes: usize,
        not_numbers: usize,
        arities: usize,
        too_complex: usize,
        bound: Vec<TypeVar>,
        within_budget: bool,
        entries: usize,
        assumed: Vec<(Ty, Ty)>,
        assumed_limit: usize,
        grown: Vec<(TypeVar, TypeVar)>,
        clashing_fields: bool,
        forced: Vec<String>,
        unexpected: Vec<String>,
        missing: Vec<String>,
    }

    impl Default for Probe {
        fn default() -> Self {
            Probe {
                escapes: 0,
                row_escapes: 0,
                variant_escapes: 0,
                method_flags: Vec::new(),
                row_budget: true,
                clashes: 0,
                not_numbers: 0,
                arities: 0,
                too_complex: 0,
                bound: Vec::new(),
                within_budget: true,
                entries: 0,
                assumed: Vec::new(),
                assumed_limit: usize::MAX,
                grown: Vec::new(),
                clashing_fields: false,
                forced: Vec::new(),
                unexpected: Vec::new(),
                missing: Vec::new(),
            }
        }
    }

    impl Outside for Probe {
        fn within_budget(&mut self, _: &mut Store, _: &Ty) -> bool {
            self.within_budget
        }
        fn within_row_budget(&mut self, _: &mut Store, _: &Row) -> bool {
            self.row_budget
        }
        fn binding(&mut self, _: &Store, _: TypeVar, _: &Ty) {}
        fn row_binding(&mut self, _: TypeVar) {}
        fn note_bound(&mut self, var: TypeVar) {
            self.bound.push(var);
        }
        fn too_complex(&mut self, _: &mut Store) {
            self.too_complex += 1;
        }
        fn clash(&mut self, _: &mut Store, _: &Ty, _: &Ty) {
            self.clashes += 1;
        }
        fn not_number(&mut self, _: &mut Store, _: &Ty, _: bool) {
            self.not_numbers += 1;
        }
        fn arity(&mut self, _: &mut Store, _: &Ty, _: &Ty) {
            self.arities += 1;
        }
        fn method_flag(&mut self, _: &mut Store, label: &str) {
            self.method_flags.push(label.to_string());
        }
        fn fields_clash(&mut self, _: &mut Store, _: &Ty, _: &Ty) -> bool {
            self.clashing_fields
        }
        fn forced_absent(&mut self, _: &mut Store, label: &str, _: &Ty, _: &Ty) {
            self.forced.push(label.to_string());
        }
        fn entry_start(&mut self) -> usize {
            self.entries
        }
        fn entry_done(&mut self, _: usize, _: &Origin, _: &Origin) {
            self.entries += 1;
        }
        fn escape(&mut self, _: &mut Store, _: &Ty, _: &Ty) {
            self.escapes += 1;
        }
        fn escape_row(&mut self, _: &mut Store, _: &Row, _: &Row, variant: bool) {
            self.row_escapes += 1;
            self.variant_escapes += usize::from(variant);
        }
        fn unexpected_label(&mut self, _: &mut Store, label: &str, _: &Row, _: &Row, _: bool) {
            self.unexpected.push(label.to_string());
        }
        fn missing_label(&mut self, _: &mut Store, label: &str, _: &Row, _: &Row, _: bool) {
            self.missing.push(label.to_string());
        }
        fn surfaced(&mut self, grown: TypeVar, first: TypeVar) {
            self.grown.push((grown, first));
        }
        fn note_rows(&mut self, _: bool) {}
        fn assume(&mut self, a: &Ty, b: &Ty) -> Assume {
            if a == b {
                Assume::Same
            } else if self.assumed.len() > self.assumed_limit {
                Assume::TooMany
            } else if self.assumed.iter().any(|(x, y)| x == a && y == b) {
                Assume::Hit
            } else {
                self.assumed.push((a.clone(), b.clone()));
                Assume::New
            }
        }
    }

    fn store() -> Store {
        Store {
            next: 1000,
            ..Store::new()
        }
    }

    fn func(args: Vec<Ty>, ret: Ty) -> Ty {
        Ty::Func(args, Arc::new(ret))
    }

    fn read(store: &Store, ty: &Ty) -> Ty {
        match head(store, ty) {
            Head::Shared(rc) => (*rc).clone(),
            _ => ty.clone(),
        }
    }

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

    fn row_of(store: &Store, var: TypeVar) -> Option<Row> {
        store.row_subst.get(&var).map(|rc| (**rc).clone())
    }

    #[test]
    fn a_variable_meets_a_record_with_a_row_variable_and_is_bound_to_it() {
        let (mut s, mut p) = (store(), Probe::default());
        let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
        let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &open, 8);
        assert!(run.plain && run.clean);
        assert_eq!(p.bound, [1]);
        assert_eq!(read(&s, &Ty::Var(1)), open);
    }

    #[test]
    fn two_open_records_unify_their_fields_and_bind_the_first_row_variable() {
        let (mut s, mut p) = (store(), Probe::default());
        let a = Ty::Record(extend("x", Ty::Var(1), Row::Var(7)));
        let b = Ty::Record(extend("x", Ty::Int, Row::Var(8)));
        let run = unify_plain(&mut s, &mut p, &a, &b, 8);
        assert!(run.plain && run.clean);
        assert_eq!((p.escapes, p.row_escapes, p.entries), (0, 0, 1));
        assert_eq!(read(&s, &Ty::Var(1)), Ty::Int);
        assert_eq!(row_of(&s, 7), Some(Row::Var(8)));
        assert_eq!(row_of(&s, 8), None);
    }

    #[test]
    fn an_open_record_takes_the_rest_of_a_closed_one() {
        let rest = extend("y", Ty::Str, Row::Empty);
        let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
        let closed = Ty::Record(extend("x", Ty::Int, rest.clone()));
        for (a, b) in [(&open, &closed), (&closed, &open)] {
            let (mut s, mut p) = (store(), Probe::default());
            let run = unify_plain(&mut s, &mut p, a, b, 8);
            assert!(run.plain && run.clean);
            assert_eq!((p.escapes, p.row_escapes), (0, 0));
            assert_eq!(row_of(&s, 7), Some(rest.clone()));
        }
    }

    #[test]
    fn a_bound_row_variable_is_followed_to_its_row() {
        let (mut s, mut p) = (store(), Probe::default());
        s.bind_row(7, Rc::new(extend("y", Ty::Var(1), Row::Empty)));
        let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
        let closed = Ty::Record(extend("x", Ty::Int, extend("y", Ty::Bool, Row::Empty)));
        let run = unify_plain(&mut s, &mut p, &open, &closed, 8);
        assert!(run.plain && run.clean);
        assert_eq!((p.escapes, p.row_escapes), (0, 0));
        assert_eq!(read(&s, &Ty::Var(1)), Ty::Bool);
    }

    #[test]
    fn a_row_variable_with_kinds_binds_to_a_row_whose_fields_take_them() {
        let closed = Ty::Record(extend("x", Ty::Int, Row::Empty));
        let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
        let (mut s, mut p) = (store(), Probe::default());
        s.set_row_kinds(7, Kinds::of(Kind::Eq));
        let run = unify_plain(&mut s, &mut p, &open, &closed, 8);
        assert!(run.plain && run.clean && !run.unclaimed);
        assert_eq!((p.escapes, p.row_escapes), (0, 0));
        assert_eq!(row_of(&s, 7), Some(Row::Empty));
        assert_eq!(s.row_kinds_of(&7), None);

        let rest = extend("y", Ty::Var(3), Row::Var(8));
        for flip in [false, true] {
            let a = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
            let b = Ty::Record(extend("x", Ty::Int, rest.clone()));
            let (a, b) = if flip { (b, a) } else { (a, b) };
            let (mut s, mut p) = (store(), Probe::default());
            s.set_row_kinds(7, Kinds::of(Kind::Numeric));
            s.set_row_kinds(8, Kinds::of(Kind::Eq));
            let run = unify_plain(&mut s, &mut p, &a, &b, 8);
            assert!(run.plain && run.clean && !run.unclaimed);
            assert_eq!((p.escapes, p.row_escapes), (0, 0));
            assert_eq!(row_of(&s, 7), Some(rest.clone()));
            assert_eq!(s.row_kinds_of(&7), None);
            assert_eq!(s.kinds_of(&3), Some(Kinds::of(Kind::Numeric)));
            assert_eq!(
                s.row_kinds_of(&8),
                Some(Kinds::of(Kind::Eq).with(Kind::Numeric))
            );
        }
    }

    #[test]
    fn a_row_variable_with_kinds_against_a_row_that_breaks_them_is_left_to_the_rest() {
        let open = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
        let breaks = [
            (Kinds::of(Kind::Numeric), extend("y", Ty::Str, Row::Empty)),
            (Kinds::of(Kind::Eq), maybe("y", 9, Ty::Var(3), Row::Empty)),
            (
                Kinds::of(Kind::Appendable),
                extend("y", Ty::Str, Row::Empty),
            ),
            (Kinds::of(Kind::Quot), extend("y", Ty::Int, Row::Empty)),
        ];
        for (kinds, rest) in breaks {
            let other = Ty::Record(extend("x", Ty::Int, rest));
            let (mut s, mut p) = (store(), Probe::default());
            s.set_row_kinds(7, kinds);
            let run = unify_plain(&mut s, &mut p, &open, &other, 8);
            assert!(!run.plain, "{kinds:?}");
            assert_eq!((p.escapes, p.row_escapes), (0, 1));
            assert_eq!(row_of(&s, 7), None);
            assert_eq!(s.row_kinds_of(&7), Some(kinds));
            assert_eq!(s.kinds_of(&3), None);
        }
    }

    fn ban(s: &mut Store, var: TypeVar, labels: &[&str]) {
        s.ban_labels(var, labels.iter().map(|l| l.to_string()).collect());
    }

    fn lacked(s: &Store, var: TypeVar) -> Vec<String> {
        s.lacks
            .get(&var)
            .map_or_else(Vec::new, |set| set.iter().cloned().collect())
    }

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

    #[test]
    fn a_variable_meets_a_closed_record_and_is_bound_to_it() {
        let (mut s, mut p) = (store(), Probe::default());
        let rec = Ty::Record(extend("x", Ty::Var(2), Row::Empty));
        let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &rec, 8);
        assert!(run.plain && run.clean);
        assert_eq!(p.bound, [1]);
        assert_eq!(read(&s, &Ty::Var(1)), rec);
    }

    #[test]
    fn a_variable_does_not_bind_to_a_record_that_holds_it() {
        let (mut s, mut p) = (store(), Probe::default());
        let rec = Ty::Record(extend("x", Ty::Var(1), Row::Empty));
        let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &rec, 8);
        assert!(!run.plain);
        assert_eq!(p.escapes, 1);
        assert!(p.bound.is_empty());
    }

    #[test]
    fn closed_records_with_the_same_labels_unify_field_by_field() {
        let (mut s, mut p) = (store(), Probe::default());
        let a = Ty::Record(extend("x", Ty::Var(1), extend("y", Ty::Var(2), Row::Empty)));
        let b = Ty::Record(extend("x", Ty::Int, extend("y", Ty::Str, Row::Empty)));
        let run = unify_plain(&mut s, &mut p, &a, &b, 8);
        assert!(run.plain && run.clean);
        assert_eq!((p.escapes, p.clashes, p.entries), (0, 0, 2));
        assert_eq!(read(&s, &Ty::Var(1)), Ty::Int);
        assert_eq!(read(&s, &Ty::Var(2)), Ty::Str);
    }

    #[test]
    fn a_failed_field_does_not_stop_the_fields_after_it() {
        let (mut s, mut p) = (store(), Probe::default());
        let a = Ty::Record(extend("x", Ty::Int, extend("y", Ty::Var(1), Row::Empty)));
        let b = Ty::Record(extend("x", Ty::Bool, extend("y", Ty::Str, Row::Empty)));
        let run = unify_plain(&mut s, &mut p, &a, &b, 8);
        assert!(run.plain && !run.clean && run.refuted);
        assert_eq!(p.clashes, 1);
        assert_eq!(read(&s, &Ty::Var(1)), Ty::Str);
    }

    #[test]
    fn closed_rows_whose_labels_do_not_match_raise_the_failure_of_the_missing_label() {
        let closed = |ls: &[&str]| {
            Ty::Record(
                ls.iter()
                    .rev()
                    .fold(Row::Empty, |rest, l| extend(l, Ty::Int, rest)),
            )
        };
        for (a, b, entries, unexpected, missing) in [
            (closed(&["x"]), closed(&["x", "y"]), 1, &[][..], &["y"][..]),
            (closed(&["x", "y"]), closed(&["x"]), 1, &["y"][..], &[][..]),
            (closed(&["x"]), closed(&["z"]), 0, &["x"][..], &[][..]),
        ] {
            let (mut s, mut p) = (store(), Probe::default());
            let run = unify_plain(&mut s, &mut p, &a, &b, 8);
            assert!(run.plain && !run.clean && run.unclaimed);
            assert_eq!((p.escapes, p.row_escapes, p.entries), (0, 0, entries));
            assert_eq!(p.unexpected, unexpected);
            assert_eq!(p.missing, missing);
        }
    }

    #[test]
    fn closed_records_with_the_labels_in_another_order_unify_field_by_field() {
        let (mut s, mut p) = (store(), Probe::default());
        let a = Ty::Record(extend("x", Ty::Var(1), extend("y", Ty::Int, Row::Empty)));
        let b = Ty::Record(extend("y", Ty::Var(2), extend("x", Ty::Str, Row::Empty)));
        let run = unify_plain(&mut s, &mut p, &a, &b, 8);
        assert!(run.plain && run.clean);
        assert_eq!((p.escapes, p.row_escapes, p.entries), (0, 0, 2));
        assert!(p.grown.is_empty());
        assert_eq!(read(&s, &Ty::Var(1)), Ty::Str);
        assert_eq!(read(&s, &Ty::Var(2)), Ty::Int);
    }

    #[test]
    fn an_open_row_grows_the_label_the_other_record_has_first() {
        let (mut s, mut p) = (store(), Probe::default());
        let a = Ty::Record(extend("x", Ty::Var(1), extend("y", Ty::Int, Row::Empty)));
        let b = Ty::Record(extend("y", Ty::Int, Row::Var(8)));
        ban(&mut s, 8, &["z"]);
        let run = unify_plain(&mut s, &mut p, &a, &b, 8);
        assert!(run.plain && run.clean);
        assert_eq!((p.escapes, p.row_escapes), (0, 0));
        assert_eq!(p.grown, [(8, 1000)]);
        assert_eq!(read(&s, &Ty::Var(1000)), Ty::Var(1));
        assert_eq!(read(&s, &Ty::Var(1002)), PLAIN);
        let Some(Row::Extend { label, field, .. }) = row_of(&s, 8) else {
            panic!("the tail was not grown");
        };
        assert_eq!((label.as_str(), &*field), ("x", &Ty::Var(1000)));
        assert_eq!(row_of(&s, 1001), Some(Row::Empty));
        assert_eq!(lacked(&s, 1001), ["x", "z"]);
        assert_eq!(lacked(&s, 8), ["z"]);
    }

    #[test]
    fn a_tail_that_lacks_the_label_raises_the_failure_of_the_missing_label() {
        let a = Ty::Record(extend("x", Ty::Int, extend("y", Ty::Int, Row::Empty)));
        let b = Ty::Record(extend("y", Ty::Int, Row::Var(8)));
        let (mut s, mut p) = (store(), Probe::default());
        ban(&mut s, 8, &["x"]);
        let run = unify_plain(&mut s, &mut p, &a, &b, 8);
        assert!(run.plain && !run.clean);
        assert_eq!((p.escapes, p.row_escapes), (0, 0));
        assert_eq!(p.unexpected, ["x"]);
        assert_eq!(row_of(&s, 8), None);
    }

    #[test]
    fn surfacing_leaves_a_kinded_tail_or_the_end_of_the_ids_to_the_rest_of_the_unifier() {
        let a = Ty::Record(extend("x", Ty::Int, extend("y", Ty::Int, Row::Empty)));
        let b = Ty::Record(extend("y", Ty::Int, Row::Var(8)));
        let mut kinded = store();
        kinded.set_row_kinds(8, Kinds::of(Kind::Eq));
        let near_the_end = Store {
            next: u32::MAX - 4,
            ..Store::new()
        };
        for mut s in [kinded, near_the_end] {
            let mut p = Probe::default();
            let run = unify_plain(&mut s, &mut p, &a, &b, 8);
            assert!(!run.plain);
            assert_eq!((p.escapes, p.row_escapes), (0, 1));
            assert!(p.grown.is_empty());
            assert_eq!(row_of(&s, 8), None);
        }
    }

    fn kinded_tail_run(kinds: Kinds, label: &str) -> (Store, Probe, crate::plain::Run) {
        let (mut s, mut p) = (store(), Probe::default());
        s.set_row_kinds(8, kinds);
        let a = Ty::Record(extend(label, Ty::Var(2), Row::Var(9)));
        let b = Ty::Record(maybe("x", 5, Ty::Int, Row::Var(8)));
        let run = unify_plain(&mut s, &mut p, &a, &b, 8);
        (s, p, run)
    }

    fn kinds_of_var(s: &Store, t: Ty) -> Option<Kinds> {
        let Ty::Var(v) = read(s, &t) else {
            panic!("the field was bound");
        };
        s.kinds_of(&v)
    }

    #[test]
    fn a_kinded_row_variable_grows_for_an_entry_of_uncertain_presence() {
        let (s, p, run) = kinded_tail_run(Kinds::of(Kind::Eq), "y");
        assert!(run.plain);
        assert_eq!((p.escapes, p.row_escapes), (0, 0));
        assert_eq!(p.grown, [(8, 1000)]);
        let Some(Row::Extend { label, .. }) = row_of(&s, 8) else {
            panic!("the tail was not grown");
        };
        assert_eq!(label.as_str(), "y");
        assert_eq!(lacked(&s, 1001), ["y"]);
    }

    #[test]
    fn the_fresh_field_and_rest_carry_the_kinds_of_the_row_variable() {
        let numeric = Kinds::of(Kind::Numeric);
        let (s, p, run) = kinded_tail_run(numeric, "y");
        assert!(run.plain);
        assert_eq!(p.grown, [(8, 1000)]);
        assert_eq!(kinds_of_var(&s, Ty::Var(1000)), Some(numeric));
        assert_eq!(s.row_kinds_of(&1001).or(s.row_kinds_of(&9)), Some(numeric));
        assert_eq!(s.row_kinds_of(&8), Some(numeric));
    }

    #[test]
    fn the_fresh_field_drops_appendable() {
        let appendable = Kinds::of(Kind::Appendable);
        let (s, p, _) = kinded_tail_run(appendable, "Link");
        assert_eq!(p.grown, [(8, 1000)]);
        assert_eq!(
            kinds_of_var(&s, Ty::Var(1000)),
            Some(appendable.for_fields())
        );
        assert_eq!(
            s.row_kinds_of(&1001).or(s.row_kinds_of(&9)),
            Some(appendable)
        );
    }

    #[test]
    fn an_appendable_row_variable_still_escapes_for_a_label_that_is_no_list_tag() {
        let (s, p, run) = kinded_tail_run(Kinds::of(Kind::Appendable), "y");
        assert!(!run.plain);
        assert_eq!((p.escapes, p.row_escapes), (0, 1));
        assert!(p.grown.is_empty());
        assert_eq!(row_of(&s, 8), None);
    }

    #[test]
    fn surfacing_a_row_too_big_to_unfold_raises_the_budget_failure() {
        let (mut s, mut p) = (store(), Probe::default());
        p.row_budget = false;
        let a = Ty::Record(extend("x", Ty::Int, Row::Empty));
        let b = Ty::Record(extend("y", Ty::Int, extend("x", Ty::Int, Row::Empty)));
        let run = unify_plain(&mut s, &mut p, &a, &b, 8);
        assert!(run.plain && !run.clean);
        assert_eq!((p.too_complex, p.row_escapes), (1, 0));
    }

    #[test]
    fn surfaced_labels_are_unified_with_their_fields_and_flags() {
        let (mut s, mut p) = (store(), Probe::default());
        let flagged_x = |flag: Ty, rest: Row| Row::Extend {
            at: Default::default(),
            label: "x".to_string(),
            field: Arc::new(Ty::Int),
            method: Arc::new(flag),
            rest: Arc::new(rest),
        };
        let a = Ty::Record(flagged_x(PLAIN, extend("y", Ty::Int, Row::Empty)));
        let b = Ty::Record(extend("y", Ty::Int, flagged_x(METHOD, Row::Empty)));
        let run = unify_plain(&mut s, &mut p, &a, &b, 8);
        assert!(run.plain && !run.clean && run.refuted);
        assert_eq!(
            (p.method_flags.as_slice(), p.row_escapes),
            (["x".to_string()].as_slice(), 0)
        );
    }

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

    #[test]
    fn variants_unify_tag_by_tag_as_records_do() {
        let (mut s, mut p) = (store(), Probe::default());
        let a = Ty::Variant(extend(
            "some",
            Ty::Var(1),
            extend("none", Ty::Unit, Row::Var(7)),
        ));
        let b = Ty::Variant(extend(
            "some",
            Ty::Int,
            extend("none", Ty::Unit, Row::Empty),
        ));
        let run = unify_plain(&mut s, &mut p, &a, &b, 8);
        assert!(run.plain && run.clean);
        assert_eq!((p.escapes, p.row_escapes, p.entries), (0, 0, 2));
        assert_eq!(read(&s, &Ty::Var(1)), Ty::Int);
        assert_eq!(row_of(&s, 7), Some(Row::Empty));
    }

    #[test]
    fn a_variable_meets_a_variant_and_is_bound_to_it() {
        let (mut s, mut p) = (store(), Probe::default());
        let v = Ty::Variant(extend("a", Ty::Unit, Row::Var(4)));
        let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &v, 8);
        assert!(run.plain && run.clean);
        assert_eq!(read(&s, &Ty::Var(1)), v);
    }

    #[test]
    fn a_variable_does_not_bind_to_a_variant_that_holds_it() {
        let (mut s, mut p) = (store(), Probe::default());
        let v = Ty::Variant(extend("a", Ty::Var(1), Row::Empty));
        let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &v, 8);
        assert!(!run.plain);
        assert_eq!(p.escapes, 1);
    }

    #[test]
    fn variants_that_differ_in_tags_raise_the_failure_of_the_missing_tag() {
        let tags = |ls: &[&str]| {
            Ty::Variant(
                ls.iter()
                    .rev()
                    .fold(Row::Empty, |rest, l| extend(l, Ty::Unit, rest)),
            )
        };
        let (mut s, mut p) = (store(), Probe::default());
        let run = unify_plain(&mut s, &mut p, &tags(&["a"]), &tags(&["b"]), 8);
        assert!(run.plain && !run.clean);
        assert_eq!((p.row_escapes, p.variant_escapes), (0, 0));
        assert_eq!(p.unexpected, ["a"]);
    }

    #[test]
    fn a_variant_and_a_record_clash() {
        let (mut s, mut p) = (store(), Probe::default());
        let v = Ty::Variant(extend("x", Ty::Int, Row::Empty));
        let r = Ty::Record(extend("x", Ty::Int, Row::Empty));
        let run = unify_plain(&mut s, &mut p, &v, &r, 8);
        assert!(run.plain && run.refuted);
        assert_eq!((p.clashes, p.escapes), (1, 0));
    }

    #[test]
    fn a_record_and_a_function_clash() {
        let (mut s, mut p) = (store(), Probe::default());
        let rec = Ty::Record(extend("x", Ty::Int, Row::Var(4)));
        let run = unify_plain(&mut s, &mut p, &rec, &func(vec![], Ty::Int), 8);
        assert!(run.plain && run.refuted);
        assert_eq!((p.clashes, p.escapes), (1, 0));
    }

    #[test]
    fn records_nest_through_fields_and_functions() {
        let (mut s, mut p) = (store(), Probe::default());
        let inner = |t: Ty| Ty::Record(extend("n", t, Row::Empty));
        let a = func(vec![inner(Ty::Var(1))], inner(Ty::Int));
        let b = func(vec![inner(Ty::Bool)], inner(Ty::Var(2)));
        let run = unify_plain(&mut s, &mut p, &a, &b, 8);
        assert!(run.plain && run.clean);
        assert_eq!(read(&s, &Ty::Var(1)), Ty::Bool);
        assert_eq!(read(&s, &Ty::Var(2)), Ty::Int);
    }

    #[test]
    fn a_record_longer_than_the_fuel_is_left_to_the_rest_of_the_unifier() {
        let (mut s, mut p) = (store(), Probe::default());
        let rec = Ty::Record(extend("x", func(vec![Ty::Int], Ty::Int), Row::Empty));
        let run = unify_plain(&mut s, &mut p, &rec, &rec, 2);
        assert!(!run.plain);
        assert!(p.escapes > 0);
    }

    #[test]
    fn a_variable_with_kinds_is_bound_to_a_constructor_that_meets_them() {
        for (kinds, ty) in [
            (Kinds::of(Kind::Eq), Ty::Int),
            (Kinds::of(Kind::Eq), Ty::Str),
            (Kinds::of(Kind::Numeric), Ty::Float),
            (Kinds::of(Kind::Literal), Ty::Int),
            (Kinds::of(Kind::Quot), Ty::Float),
            (Kinds::of(Kind::Appendable), Ty::Str),
            (Kinds::of(Kind::Ordered), Ty::Int),
        ] {
            let (mut s, mut p) = (store(), Probe::default());
            s.set_kinds(1, kinds);
            let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &ty, 8);
            assert!(run.plain && run.clean, "{kinds:?} against {ty:?}");
            assert_eq!((p.escapes, p.bound.clone()), (0, vec![1]));
            assert_eq!(read(&s, &Ty::Var(1)), ty);
            assert!(s.kinds.get(&1).is_none());
        }
    }

    #[test]
    fn a_variable_with_kinds_meets_a_type_the_plain_step_does_not_take() {
        for (kinds, ty) in [
            (Kinds::of(Kind::Quot), Ty::Int),
            (Kinds::of(Kind::Numeric), Ty::Str),
            (Kinds::of(Kind::Eq), func(vec![Ty::Int], Ty::Int)),
            (Kinds::of(Kind::Appendable), Ty::Int),
            (Kinds::of(Kind::Appendable), Ty::Variant(Row::Empty)),
            (
                Kinds::of(Kind::Ordered).with(Kind::Eq),
                Ty::Foreign("Canvas".into()),
            ),
        ] {
            let (mut s, mut p) = (store(), Probe::default());
            s.set_kinds(1, kinds);
            let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &ty, 8);
            assert!(!run.plain, "{kinds:?} against {ty:?}");
            assert_eq!(p.escapes, 1);
            assert_eq!(s.kinds.get(&1), Some(&kinds));
            assert!(p.bound.is_empty());
        }
    }

    #[test]
    fn a_variable_with_kinds_hands_them_to_the_variable_it_is_bound_to() {
        let (mut s, mut p) = (store(), Probe::default());
        s.set_kinds(2, Kinds::of(Kind::Numeric));
        s.set_kinds(1, Kinds::of(Kind::Eq));
        let run = unify_plain(&mut s, &mut p, &Ty::Var(2), &Ty::Var(1), 8);
        assert!(run.plain && run.clean);
        assert_eq!(p.bound, [2]);
        assert!(s.kinds.get(&2).is_none());
        assert_eq!(
            s.kinds.get(&1),
            Some(&Kinds::of(Kind::Eq).with(Kind::Numeric))
        );
    }

    #[test]
    fn kinds_that_conflict_are_left_to_the_rest_of_the_unifier() {
        let (older, newer) = (Kinds::of(Kind::Appendable), Kinds::of(Kind::Numeric));
        let (mut s, mut p) = (store(), Probe::default());
        s.set_kinds(1, older);
        s.set_kinds(2, newer);
        let run = unify_plain(&mut s, &mut p, &Ty::Var(2), &Ty::Var(1), 8);
        assert!(!run.plain);
        assert_eq!(p.escapes, 1);
        assert_eq!(s.kinds.get(&1), Some(&older));
        assert_eq!(s.kinds.get(&2), Some(&newer));
    }

    fn numbers_record() -> Ty {
        Ty::Record(extend("x", Ty::Var(3), extend("y", Ty::Int, Row::Empty)))
    }

    #[test]
    fn a_variable_with_kinds_bound_to_a_record_passes_them_to_its_fields() {
        for kind in [Kind::Eq, Kind::Numeric, Kind::Quot] {
            let (mut s, mut p) = (store(), Probe::default());
            s.set_kinds(1, Kinds::of(kind));
            let record = Ty::Record(extend("x", Ty::Var(3), extend("y", Ty::Float, Row::Empty)));
            let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &record, 8);
            assert!(run.plain && run.clean, "{kind:?}");
            assert_eq!(read(&s, &Ty::Var(1)), record);
            assert_eq!(s.kinds_of(&1), None);
            assert_eq!(s.kinds_of(&3), Some(Kinds::of(kind)));
            assert_eq!(p.bound, [1]);
        }
    }

    #[test]
    fn a_field_that_already_has_kinds_takes_the_union() {
        let (mut s, mut p) = (store(), Probe::default());
        s.set_kinds(1, Kinds::of(Kind::Numeric));
        s.set_kinds(3, Kinds::of(Kind::Eq));
        let run = unify_plain(&mut s, &mut p, &numbers_record(), &Ty::Var(1), 8);
        assert!(run.plain && run.clean);
        assert_eq!(
            s.kinds_of(&3),
            Some(Kinds::of(Kind::Eq).with(Kind::Numeric))
        );
    }

    #[test]
    fn a_record_with_a_field_that_breaks_the_kinds_goes_to_the_rest_before_any_field_changes() {
        let (mut s, mut p) = (store(), Probe::default());
        s.set_kinds(1, Kinds::of(Kind::Numeric));
        let record = Ty::Record(extend("x", Ty::Var(3), extend("y", Ty::Str, Row::Empty)));
        let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &record, 8);
        assert!(!run.plain);
        assert_eq!(p.escapes, 1);
        assert_eq!(s.kinds_of(&3), None);
        assert_eq!(s.kinds_of(&1), Some(Kinds::of(Kind::Numeric)));
    }

    #[test]
    fn a_record_with_a_function_field_goes_to_the_rest() {
        let record = Ty::Record(extend("x", func(vec![], Ty::Int), Row::Empty));
        let (mut s, mut p) = (store(), Probe::default());
        s.set_kinds(1, Kinds::of(Kind::Eq));
        let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &record, 8);
        assert!(!run.plain);
        assert_eq!(p.escapes, 1);
    }

    #[test]
    fn an_open_record_passes_the_kinds_to_its_fields_and_its_row_variable() {
        let open = Ty::Record(extend("x", Ty::Var(3), Row::Var(7)));
        for flip in [false, true] {
            let (mut s, mut p) = (store(), Probe::default());
            s.set_kinds(1, Kinds::of(Kind::Numeric));
            s.set_row_kinds(7, Kinds::of(Kind::Eq));
            let (a, b) = if flip {
                (open.clone(), Ty::Var(1))
            } else {
                (Ty::Var(1), open.clone())
            };
            let run = unify_plain(&mut s, &mut p, &a, &b, 8);
            assert!(run.plain && run.clean && !run.unclaimed);
            assert_eq!(p.escapes, 0);
            assert_eq!(s.kinds_of(&1), None);
            assert_eq!(s.kinds_of(&3), Some(Kinds::of(Kind::Numeric)));
            assert_eq!(
                s.row_kinds_of(&7),
                Some(Kinds::of(Kind::Eq).with(Kind::Numeric))
            );
        }
    }

    #[test]
    fn an_open_record_whose_row_variable_conflicts_goes_to_the_rest_before_any_field_changes() {
        let open = Ty::Record(extend("x", Ty::Var(3), Row::Var(7)));
        let (mut s, mut p) = (store(), Probe::default());
        s.set_kinds(1, Kinds::of(Kind::Numeric));
        s.set_row_kinds(7, Kinds::of(Kind::Appendable));
        let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &open, 8);
        assert!(!run.plain);
        assert_eq!(p.escapes, 1);
        assert_eq!(s.kinds_of(&3), None);
        assert_eq!(s.row_kinds_of(&7), Some(Kinds::of(Kind::Appendable)));
    }

    #[test]
    fn a_literal_variable_against_a_type_that_is_not_a_number_is_refused() {
        let others = [
            Ty::Str,
            Ty::Bool,
            Ty::Unit,
            func(vec![Ty::Int], Ty::Int),
            numbers_record(),
            Ty::Variant(extend("a", Ty::Int, Row::Empty)),
        ];
        for other in others {
            for flip in [false, true] {
                let (mut s, mut p) = (store(), Probe::default());
                s.set_kinds(1, Kinds::of(Kind::Literal));
                let (a, b) = if flip {
                    (other.clone(), Ty::Var(1))
                } else {
                    (Ty::Var(1), other.clone())
                };
                let run = unify_plain(&mut s, &mut p, &a, &b, 8);
                assert!(run.plain && run.refuted && !run.clean, "{other:?}");
                assert_eq!((p.not_numbers, p.escapes), (1, 0));
                assert_eq!(read(&s, &Ty::Var(1)), Ty::Var(1));
                assert_eq!(s.kinds_of(&1), Some(Kinds::of(Kind::Literal)));
            }
        }
    }

    #[test]
    fn an_ordered_variable_against_a_string_is_refused_but_not_refuted() {
        let (mut s, mut p) = (store(), Probe::default());
        s.set_kinds(1, Kinds::of(Kind::Ordered));
        let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &Ty::Str, 8);
        assert!(run.plain && !run.refuted && !run.clean);
        assert_eq!((p.not_numbers, p.escapes), (1, 0));
        assert_eq!(read(&s, &Ty::Var(1)), Ty::Var(1));
    }

    #[test]
    fn an_eq_variable_binds_to_a_foreign_type_and_to_a_variant_whose_fields_take_eq() {
        let foreign = Ty::Foreign("Canvas".into());
        let (mut s, mut p) = (store(), Probe::default());
        s.set_kinds(1, Kinds::of(Kind::Eq));
        let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &foreign, 8);
        assert!(run.plain && run.clean);
        assert_eq!(read(&s, &Ty::Var(1)), foreign);
        assert_eq!(s.kinds_of(&1), None);

        let tags = Ty::Variant(extend("a", Ty::Var(2), extend("b", foreign, Row::Var(7))));
        let (mut s, mut p) = (store(), Probe::default());
        s.set_kinds(1, Kinds::of(Kind::Eq));
        let run = unify_plain(&mut s, &mut p, &tags, &Ty::Var(1), 8);
        assert!(run.plain && run.clean && !run.unclaimed);
        assert_eq!(p.escapes, 0);
        assert_eq!(read(&s, &Ty::Var(1)), tags);
        assert_eq!(s.kinds_of(&1), None);
        assert_eq!(s.kinds_of(&2), Some(Kinds::of(Kind::Eq)));
        assert_eq!(s.row_kinds_of(&7), Some(Kinds::of(Kind::Eq)));
    }

    #[test]
    fn a_number_variable_against_a_foreign_type_or_a_variant_is_refuted() {
        let others = [
            Ty::Foreign("Canvas".into()),
            Ty::Variant(extend("a", Ty::Int, Row::Empty)),
        ];
        for kind in [Kind::Numeric, Kind::Quot] {
            for other in &others {
                let (mut s, mut p) = (store(), Probe::default());
                s.set_kinds(1, Kinds::of(kind));
                let run = unify_plain(&mut s, &mut p, &Ty::Var(1), other, 8);
                assert!(!run.plain && run.refuted, "{kind:?} {other:?}");
                assert_eq!(p.escapes, 1);
            }
        }
    }

    #[test]
    fn an_eq_variable_against_a_variant_with_a_function_field_is_refuted() {
        let (mut s, mut p) = (store(), Probe::default());
        s.set_kinds(1, Kinds::of(Kind::Eq));
        let tags = Ty::Variant(extend("a", func(vec![Ty::Int], Ty::Int), Row::Empty));
        let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &tags, 8);
        assert!(!run.plain && run.refuted);
        assert_eq!(p.escapes, 1);
    }

    #[test]
    fn kinds_that_do_something_before_failing_are_left_to_the_rest() {
        let (mut s, mut p) = (store(), Probe::default());
        s.set_kinds(1, Kinds::of(Kind::Literal).with(Kind::Eq));
        let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &numbers_record(), 8);
        assert!(!run.plain);
        assert_eq!((p.not_numbers, p.escapes), (0, 1));
    }

    fn number_kinds(literal: bool, quot: bool) -> Kinds {
        let k = Kinds::of(Kind::Numeric).with(Kind::Ordered);
        let k = if literal { k.with(Kind::Literal) } else { k };
        if quot { k.with(Kind::Quot) } else { k }
    }

    #[test]
    fn a_literal_variable_and_a_quot_variable_meet_at_float() {
        let (literal, quot) = (number_kinds(true, false), number_kinds(false, true));
        for (k1, k2) in [(literal, quot), (quot, literal)] {
            for flip in [false, true] {
                let (mut s, mut p) = (store(), Probe::default());
                s.set_kinds(1, k1);
                s.set_kinds(2, k2);
                let (a, b) = if flip {
                    (Ty::Var(2), Ty::Var(1))
                } else {
                    (Ty::Var(1), Ty::Var(2))
                };
                let run = unify_plain(&mut s, &mut p, &a, &b, 8);
                assert!(run.plain && run.clean && !run.unclaimed && !run.refuted);
                assert_eq!(p.escapes, 0);
                assert_eq!(read(&s, &Ty::Var(1)), Ty::Float);
                assert_eq!(read(&s, &Ty::Var(2)), Ty::Float);
                assert_eq!((s.kinds_of(&1), s.kinds_of(&2)), (None, None));
                let quot_var = if k1 == quot { 1 } else { 2 };
                assert_eq!(p.bound, [quot_var, 3 - quot_var]);
            }
        }
    }

    #[test]
    fn a_literal_field_meets_a_quot_record_at_float() {
        let (mut s, mut p) = (store(), Probe::default());
        s.set_kinds(1, number_kinds(false, true));
        s.set_kinds(2, number_kinds(true, false));
        let record = Ty::Record(extend("x", Ty::Var(2), extend("y", Ty::Float, Row::Empty)));
        let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &record, 8);
        assert!(run.plain && run.clean && !run.unclaimed && !run.refuted);
        assert_eq!(p.escapes, 0);
        assert_eq!(read(&s, &Ty::Var(2)), Ty::Float);
        assert_eq!((s.kinds_of(&1), s.kinds_of(&2)), (None, None));
        assert_eq!(p.bound, [2, 1]);
    }

    #[test]
    fn a_literal_field_beside_one_quot_refuses_is_left_alone() {
        let (mut s, mut p) = (store(), Probe::default());
        s.set_kinds(1, number_kinds(false, true));
        s.set_kinds(2, number_kinds(true, false));
        let record = Ty::Record(extend("x", Ty::Var(2), extend("y", Ty::Str, Row::Empty)));
        let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &record, 8);
        assert!(!run.plain);
        assert_eq!(p.escapes, 1);
        assert_eq!(read(&s, &Ty::Var(2)), Ty::Var(2));
        assert_eq!(s.kinds_of(&2), Some(number_kinds(true, false)));
        assert!(p.bound.is_empty());
    }

    #[test]
    fn a_literal_variable_meets_a_quot_variable_with_appendable_in_the_rest() {
        let (mut s, mut p) = (store(), Probe::default());
        s.set_kinds(1, Kinds::of(Kind::Literal));
        s.set_kinds(2, Kinds::of(Kind::Quot).with(Kind::Appendable));
        let run = unify_plain(&mut s, &mut p, &Ty::Var(1), &Ty::Var(2), 8);
        assert!(!run.plain);
        assert_eq!(p.escapes, 1);
        assert_eq!(read(&s, &Ty::Var(1)), Ty::Var(1));
    }

    #[test]
    fn the_plain_kinds_step_leaves_what_the_rest_of_the_unifier_leaves() {
        let kinds = [
            None,
            Some(Kinds::of(Kind::Eq)),
            Some(Kinds::of(Kind::Appendable)),
            Some(Kinds::of(Kind::Numeric)),
            Some(Kinds::of(Kind::Ordered)),
            Some(Kinds::of(Kind::Literal)),
            Some(Kinds::of(Kind::Quot)),
            Some(Kinds::of(Kind::Eq).with(Kind::Numeric)),
            Some(Kinds::of(Kind::Literal).with(Kind::Eq)),
            Some(number_kinds(true, false)),
            Some(number_kinds(false, true)),
            Some(number_kinds(true, true)),
        ];
        let others = [
            Ty::Int,
            Ty::Float,
            Ty::Str,
            Ty::Bool,
            Ty::Unit,
            Ty::Var(2),
            func(vec![Ty::Int], Ty::Int),
            Ty::Record(Row::Empty),
            Ty::Record(extend("x", Ty::Var(3), extend("y", Ty::Var(4), Row::Empty))),
            Ty::Record(extend("x", Ty::Int, extend("y", Ty::Var(3), Row::Empty))),
            Ty::Record(extend("x", Ty::Str, Row::Empty)),
            Ty::Record(extend("x", Ty::Var(3), Row::Var(7))),
            Ty::Record(extend("x", Ty::Var(2), Row::Empty)),
            Ty::Record(extend(
                "x",
                Ty::Var(2),
                extend("y", Ty::Var(3), Row::Var(7)),
            )),
            Ty::Record(extend("x", Ty::Var(3), extend("y", Ty::Var(2), Row::Empty))),
            Ty::Record(extend("x", Ty::Var(2), extend("y", Ty::Str, Row::Empty))),
            Ty::Record(extend("x", Ty::Foreign("Canvas".into()), Row::Empty)),
            Ty::Foreign("Canvas".into()),
            Ty::Variant(extend("a", Ty::Var(3), Row::Empty)),
            Ty::Variant(extend("a", Ty::Var(3), Row::Var(7))),
            Ty::Variant(extend("a", Ty::Int, extend("b", Ty::Var(4), Row::Empty))),
            Ty::Variant(extend("a", Ty::Foreign("Canvas".into()), Row::Empty)),
            Ty::Variant(extend("a", Ty::Var(2), Row::Empty)),
            Ty::Variant(extend("a", func(vec![Ty::Int], Ty::Int), Row::Empty)),
        ];
        let tails = [
            None,
            Some(Kinds::of(Kind::Eq)),
            Some(Kinds::of(Kind::Appendable)),
            Some(Kinds::of(Kind::Quot)),
        ];
        for (kx, tail) in kinds.into_iter().flat_map(|k| tails.map(|t| (k, t))) {
            for ky in kinds {
                for other in &others {
                    let setup = || {
                        let mut u = unifier();
                        if let Some(k) = kx {
                            u.store.set_kinds(1, k);
                        }
                        if let Some(k) = ky {
                            u.store.set_kinds(2, k);
                        }
                        if let Some(k) = tail {
                            u.store.set_row_kinds(7, k);
                        }
                        u.store.set_kinds(4, Kinds::of(Kind::Eq));
                        u
                    };
                    let (mut plain, mut rest) = (setup(), setup());
                    plain.unify(&Ty::Var(1), other, SPAN);
                    rest.unify_node(&Ty::Var(1), other, SPAN);
                    let seen = |u: &mut Unifier| {
                        (
                            u.resolve(&Ty::Var(1)),
                            u.resolve(&Ty::Var(2)),
                            u.kinds.get(&1).copied(),
                            u.kinds.get(&2).copied(),
                            u.kinds.get(&3).copied(),
                            u.kinds.get(&4).copied(),
                            u.row_kinds.get(&7).copied(),
                            u.bound.clone(),
                            u.raised.len(),
                        )
                    };
                    assert_eq!(
                        seen(&mut plain),
                        seen(&mut rest),
                        "{kx:?} {ky:?} tail {tail:?} against {other:?}"
                    );
                }
            }
        }
    }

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
