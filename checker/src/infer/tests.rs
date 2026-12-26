//! What the checker adds to the unifier: the diagnostics it writes for a failure and the
//! resource error it raises when type variable ids run out. The unifier's own contract is
//! tested in `goat_unify`.

use super::Inferer;
use super::diagnose::cycle_route;
use super::held::clashing_pair;
use crate::error::ErrorKind;
use crate::hir::Span;
use crate::kinds::{Kind, Kinds, violation_message};
use crate::ty;
use crate::ty::{PLAIN, Row, Ty, TypeVar};
use goat_unify::budget::MAX_UNFOLDED_DEPTH;
use goat_unify::unifier::RowKind;
use std::sync::Arc;

const SPAN: Span = Span::new(0, 0);

fn extend(label: &str, field: Ty, rest: Row) -> Row {
    Row::Extend {
        at: Default::default(),
        label: label.to_string(),
        field: Arc::new(field),
        method: Arc::new(PLAIN),
        rest: Arc::new(rest),
    }
}

fn inferer() -> Inferer {
    inferer_at(1000)
}

fn inferer_at(next: TypeVar) -> Inferer {
    let mut inf = Inferer::default();
    inf.solver.u.store.skip_ids_to(next);
    inf
}

#[test]
fn a_cycle_route_deeper_than_a_type_may_nest_is_left_out() {
    let mut ty = Ty::Var(1);
    for _ in 0..=MAX_UNFOLDED_DEPTH {
        ty = Ty::Func(vec![ty], Arc::new(Ty::Unit));
    }
    assert!(cycle_route(1, &ty).is_empty());
    let shallow = Ty::Func(vec![Ty::Var(1)], Arc::new(Ty::Unit));
    assert_eq!(cycle_route(1, &shallow), ["its argument"]);
}

#[test]
fn running_out_of_type_variable_ids_is_a_spanned_resource_error() {
    let lowered = crate::lower::lower("id = program(x) do x done id(1)").unwrap();
    let mut inf = inferer_at(TypeVar::MAX - 3);
    inf.infer(&lowered.root);
    let spent: Vec<_> = inf
        .solver
        .diag
        .errors
        .iter()
        .filter(|e| e.message.starts_with("program too complex"))
        .collect();
    assert_eq!(spent.len(), 1, "{:?}", inf.solver.diag.errors);
    assert!(spent[0].span.end > spent[0].span.start);
}

#[test]
fn a_variable_bound_to_a_type_containing_it_outside_a_tag_is_an_error() {
    for ty in [
        Ty::func(vec![Ty::Var(1)], Ty::Int),
        Ty::Record(extend("a", Ty::Var(1), Row::Empty)),
    ] {
        let mut inf = inferer();
        inf.solver.unify(&Ty::Var(1), &ty, SPAN);
        assert_eq!(inf.solver.diag.errors.len(), 1, "{ty}");
        assert!(
            inf.solver.diag.errors[0].message.contains("contain itself"),
            "{ty}"
        );
    }
}

#[test]
fn a_row_variable_that_is_its_own_tail_or_record_field_is_an_error() {
    for (kind, row) in [
        (RowKind::Variant, extend("A", Ty::Unit, Row::Var(1))),
        (
            RowKind::Record,
            extend("a", Ty::Record(Row::Var(1)), Row::Empty),
        ),
    ] {
        let mut inf = inferer();
        inf.solver.u.unify_row(&Row::Var(1), &row, SPAN, kind);
        inf.solver.settle_unified();
        assert_eq!(inf.solver.diag.errors.len(), 1);
        assert!(inf.solver.diag.errors[0].message.contains("contain itself"));
    }
}

#[test]
fn an_error_reads_the_types_as_they_were_when_it_failed() {
    let record = Ty::Record(extend("x", Ty::Var(2), Row::Empty));
    let found = Ty::Func(vec![record, Ty::Var(2)], Arc::new(Ty::Unit));
    let expected = Ty::Func(vec![Ty::Int, Ty::Str], Arc::new(Ty::Unit));
    let mut inf = inferer();
    inf.solver.unify(&found, &expected, SPAN);
    assert_eq!(
        inf.solver.diag.errors.len(),
        1,
        "{:?}",
        inf.solver.diag.errors
    );
    assert!(inf.solver.u.store.subst.contains_key(&2));
    assert!(
        !inf.solver.diag.errors[0].message.contains("Str"),
        "{}",
        inf.solver.diag.errors[0].message
    );
}

#[test]
fn a_reworded_message_keeps_the_kind_the_rewrites_branch_on() {
    let cyclic = Ty::func(vec![Ty::Var(1)], Ty::Int);
    for (found, expected, kind) in [
        (Ty::Int, Ty::Str, ErrorKind::Mismatch),
        (Ty::Var(1), cyclic, ErrorKind::Cycle),
    ] {
        let mut inf = inferer();
        inf.solver.unify(&found, &expected, SPAN);
        let errors = &mut inf.solver.diag.errors;
        assert!(!errors.is_empty(), "{found} against {expected}");
        for error in errors.iter_mut() {
            error.message = "reworded".into();
        }
        assert!(
            errors.iter().any(|e| e.kind == kind),
            "{found} against {expected}: {errors:?}"
        );
    }
}

#[test]
fn a_missing_field_error_names_the_field_whatever_its_wording() {
    let found = Ty::Record(extend("b", Ty::Int, Row::Empty));
    let expected = Ty::Record(extend("a", Ty::Int, Row::Var(5)));
    let mut inf = inferer();
    inf.solver.unify(&found, &expected, SPAN);
    let errors = &mut inf.solver.diag.errors;
    for error in errors.iter_mut() {
        error.message = "reworded".into();
    }
    assert!(errors.iter().any(|e| e.subject.as_deref() == Some("a")));
    assert!(errors.iter().all(|e| e.subject.as_deref() != Some("b")));
}

fn appendable(inf: &mut Inferer, ty: &Ty) -> Result<(), String> {
    let names = ty::Names::default();
    inf.solver
        .u
        .constrain(ty, Kinds::of(Kind::Appendable))
        .map_err(|v| violation_message(&v, ty, &names, None))
}

#[test]
fn nothing_but_strings_and_lists_is_appendable_and_the_message_says_so() {
    let mut inf = inferer();
    assert_eq!(
        appendable(&mut inf, &Ty::Int),
        Err("`join` needs strings or lists, but this is `Number`".into())
    );
    assert_eq!(
        appendable(&mut inf, &Ty::Bool),
        Err("`join` needs strings or lists, but this is `Bool`".into())
    );
    assert_eq!(
        appendable(&mut inf, &Ty::Record(extend("x", Ty::Int, Row::Empty))),
        Err("`join` needs strings or lists, but this is `{x: Number}`".into())
    );
    let shape = Ty::Variant(extend("Circle", Ty::Int, Row::Empty));
    assert_eq!(
        appendable(&mut inf, &shape),
        Err("`join` needs strings or lists, but this is `[Circle: Number]`".into())
    );
}

#[test]
fn a_variable_bound_against_its_constraint_is_reported_in_words() {
    let mut inf = inferer();
    let w = inf.solver.u.fresh();
    appendable(&mut inf, &w).unwrap();
    inf.solver.unify(&w, &Ty::Int, SPAN);
    assert_eq!(
        inf.solver.diag.errors[0].message,
        "`join` needs strings or lists, but this is `Number`"
    );
}

#[test]
fn two_constrained_variables_that_cannot_agree_are_reported_in_words() {
    let mut inf = inferer();
    let (a, b) = (inf.solver.u.fresh(), inf.solver.u.fresh());
    appendable(&mut inf, &a).unwrap();
    inf.solver
        .u
        .constrain(&b, Kinds::of(Kind::Numeric))
        .unwrap();
    inf.solver.unify(&a, &b, SPAN);
    assert_eq!(
        inf.solver.diag.errors[0].message,
        "this would have to be both a number and a string or list"
    );

    let mut inf = inferer();
    let func = Ty::func(vec![Ty::Int], Ty::Int);
    let c = inf.solver.u.fresh();
    inf.solver.u.constrain(&c, Kinds::of(Kind::Eq)).unwrap();
    inf.solver.unify(&c, &func, SPAN);
    assert_eq!(inf.solver.diag.errors[0].message, "can't compare functions");
}

#[test]
fn an_open_list_row_refuses_a_tag_that_is_not_part_of_a_list_in_words() {
    let list_row = || Ty::Variant(extend("Empty", Ty::Unit, Row::Var(7)));
    let circle = Ty::Variant(extend("Circle", Ty::Int, Row::Var(8)));

    let mut inf = inferer();
    appendable(&mut inf, &list_row()).unwrap();
    inf.solver.unify(&circle, &list_row(), SPAN);
    assert_eq!(
        inf.solver.diag.errors[0].message,
        "the tag `Circle` is not allowed here; the other side never has it"
    );

    let mut inf = inferer();
    appendable(&mut inf, &list_row()).unwrap();
    inf.solver.unify(&list_row(), &circle, SPAN);
    assert_eq!(
        inf.solver.diag.errors[0].message,
        "`join` needs strings or lists, but this is `[Circle: Number | t1001]`"
    );
}

#[test]
fn a_constraint_a_row_variable_hands_on_is_reported_in_words() {
    let mut inf = inferer();
    let record = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
    inf.solver
        .u
        .constrain(&record, Kinds::of(Kind::Numeric))
        .unwrap();
    let grown = Ty::Record(extend("y", Ty::Bool, Row::Var(8)));
    inf.solver.unify(&record, &grown, SPAN);
    assert_eq!(
        inf.solver.diag.errors[0].message,
        "arithmetic needs numbers or records of numbers, but this is `{y: Bool | t1001}`"
    );
}

fn kinded(inf: &mut Inferer, kind: Kind) -> Ty {
    let var = inf.solver.u.fresh();
    inf.solver.u.constrain(&var, Kinds::of(kind)).unwrap();
    var
}

#[test]
fn the_first_clashing_pair_is_the_one_a_comparison_of_all_pairs_finds() {
    let mut inf = inferer();
    let number = kinded(&mut inf, Kind::Numeric);
    let another_number = kinded(&mut inf, Kind::Numeric);
    let appendable = kinded(&mut inf, Kind::Appendable);
    let holding = |v: &Ty| Ty::Record(extend("v", v.clone(), Row::Empty));
    let alphabet = [
        number.clone(),
        another_number,
        appendable,
        inf.solver.u.fresh(),
        Ty::Float,
        Ty::Str,
        Ty::func(Vec::new(), Ty::Unit),
        holding(&number),
        holding(&Ty::Str),
        Ty::Foreign("Image".to_string()),
        Ty::Foreign("Sound".to_string()),
    ];
    let u = &inf.solver.u;
    let mut sequences: Vec<Vec<&Ty>> = vec![Vec::new()];
    for _ in 0..4 {
        sequences = sequences
            .iter()
            .flat_map(|head| {
                alphabet.iter().map(move |ty| {
                    let mut longer = head.clone();
                    longer.push(ty);
                    longer
                })
            })
            .collect();
        for items in &sequences {
            let every_pair = items.iter().enumerate().find_map(|(i, a)| {
                let b = items[i + 1..].iter().find(|b| u.fields_clash(a, b))?;
                Some(((*a).clone(), (*b).clone()))
            });
            assert_eq!(clashing_pair(u, items), every_pair, "{items:?}");
        }
    }
}
