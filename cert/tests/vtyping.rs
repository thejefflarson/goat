//! Certificates for `vtyping`: the two of `proofs/Examples/Certificates.v`, certificates for the
//! constructs the checker lowers to (a trap, a host call, a tag group, a method literal), and
//! forged ones that must fail.

#[path = "vtyping/mod.rs"]
mod common;

use common::{L0, L1, TA, XA, app, bx, field, no_host, rejected, var};
use goat_cert::env::{RKind, Scheme, Sort};
use goat_cert::syntax::*;
use goat_cert::{ArmDeriv, Cert, Deriv, check};
use std::sync::Arc;

const XI: Atom = 3;

fn var_at((a, t): (Atom, Typ)) -> Deriv {
    Deriv::Var {
        cs: vec![(a, t)],
        cr: vec![],
    }
}

fn row2(a: Typ, b: Typ) -> Row {
    Row::ext(L0, a, Row::ext(L1, b, Row::Empty))
}

/// `let id = program(a) do a done in {l0: id(true), l1: id(())}`
fn id_cert(at_true: (Atom, Typ), at_unit: (Atom, Typ)) -> Cert {
    let id_ty = Typ::arrow(Typ::Var(TA), Typ::Var(TA));
    let exp = Exp::Let(
        bx(Exp::Abs(bx(Exp::Bvar(0)))),
        bx(Exp::Rec(vec![
            field(L0, Exp::App(bx(Exp::Bvar(0)), bx(Exp::True))),
            field(L1, Exp::App(bx(Exp::Bvar(0)), bx(Exp::Unit))),
        ])),
    );
    let deriv = Deriv::Let {
        t1: id_ty,
        tm: Typ::Unit,
        ks: vec![],
        rks: vec![],
        x: XI,
        value: bx(Deriv::Abs {
            x: XA,
            t1: Typ::Var(TA),
            body: bx(var()),
        }),
        body: bx(Deriv::Record(vec![
            app(var_at(at_true), Deriv::True),
            app(var_at(at_unit), Deriv::Unit),
        ])),
    };
    no_host(exp, Typ::record(row2(Typ::Bool, Typ::Unit)), deriv)
}

#[test]
fn let_polymorphism() {
    assert_eq!(check(&id_cert((TA, Typ::Bool), (TA, Typ::Unit))), Ok(()));
}

#[test]
fn a_wrong_instantiation_is_rejected() {
    rejected(&id_cert((TA, Typ::Unit), (TA, Typ::Unit)), "V_App");
}

#[test]
fn an_instantiation_of_a_variable_the_scheme_does_not_quantify_is_rejected() {
    rejected(&id_cert((99, Typ::Bool), (TA, Typ::Unit)), "V_Var");
}

#[test]
fn a_wrong_conclusion_is_rejected() {
    let mut cert = id_cert((TA, Typ::Bool), (TA, Typ::Unit));
    cert.ty = Typ::record(row2(Typ::Unit, Typ::Bool));
    rejected(&cert, "program");
}

#[test]
fn a_monomorphic_let_cannot_be_used_at_two_types() {
    let mut cert = id_cert((TA, Typ::Bool), (TA, Typ::Unit));
    let Deriv::Let { body, .. } = cert.deriv else {
        unreachable!()
    };
    cert.deriv = Deriv::LetMono {
        x: XI,
        value: bx(Deriv::Abs {
            x: XA,
            t1: Typ::Var(TA),
            body: bx(var()),
        }),
        body,
    };
    rejected(&cert, "V_Var");
}

/// `{l1: true} with l0 := 1`, read at the row `[l1; l0]`.
fn spread_cert() -> Cert {
    let exp = Exp::Spread(
        bx(Exp::Rec(vec![field(L1, Exp::True)])),
        L0,
        bx(Exp::Num(1)),
    );
    let ty = Typ::record(Row::ext(L1, Typ::Bool, Row::ext(L0, Typ::Int, Row::Empty)));
    let deriv = Deriv::Conv {
        to: ty.clone(),
        inner: bx(Deriv::SpreadL(
            bx(Deriv::Record(vec![Deriv::True])),
            bx(Deriv::Num(Typ::Int)),
        )),
    };
    no_host(exp, ty, deriv)
}

#[test]
fn a_spread_converts_by_reordering_its_row() {
    assert_eq!(check(&spread_cert()), Ok(()));
}

#[test]
fn a_conversion_to_a_different_row_is_rejected() {
    let mut cert = spread_cert();
    let ty = Typ::record(Row::ext(L1, Typ::Unit, Row::ext(L0, Typ::Int, Row::Empty)));
    cert.deriv = Deriv::Conv {
        to: ty.clone(),
        inner: match cert.deriv {
            Deriv::Conv { inner, .. } => inner,
            _ => unreachable!(),
        },
    };
    cert.ty = ty;
    rejected(&cert, "V_Conv");
}

/// `let f = program(p) do {...p, l0: 1} done in ()`, where `p`'s row variable lacks `l0` only if
/// the generalization says so.
fn lack_cert(lacks: Vec<Label>) -> Cert {
    const R: Atom = 7;
    let param = Typ::record(Row::Var(R));
    let result = Typ::record(Row::ext(L0, Typ::Int, Row::Var(R)));
    let exp = Exp::Let(
        bx(Exp::Abs(bx(Exp::Spread(
            bx(Exp::Bvar(0)),
            L0,
            bx(Exp::Num(1)),
        )))),
        bx(Exp::Unit),
    );
    let deriv = Deriv::Let {
        t1: Typ::arrow(param.clone(), result),
        tm: Typ::Unit,
        ks: vec![],
        rks: vec![(
            R,
            RKind {
                sort: Sort::Any,
                lacks,
            },
        )],
        x: XI,
        value: bx(Deriv::Abs {
            x: XA,
            t1: param,
            body: bx(Deriv::SpreadL(bx(var()), bx(Deriv::Num(Typ::Int)))),
        }),
        body: bx(Deriv::Unit),
    };
    no_host(exp, Typ::Unit, deriv)
}

#[test]
fn a_spread_adds_a_field_to_a_row_that_lacks_it() {
    assert_eq!(check(&lack_cert(vec![L0])), Ok(()));
}

#[test]
fn dropping_a_lack_is_rejected() {
    rejected(&lack_cert(vec![]), "V_SpreadL");
}

/// `{}` read at a record with an absent `l0` entry: the entry is no field when its presence is
/// `Bool` and the rest lacks `l0`, and a field when it is `Unit`.
fn presence_cert(presence: Typ) -> Cert {
    let ty = Typ::record(Row::maybe(L0, presence, Typ::Int, Row::Empty));
    let deriv = Deriv::Conv {
        to: ty.clone(),
        inner: bx(Deriv::Record(vec![])),
    };
    no_host(Exp::Rec(vec![]), ty, deriv)
}

#[test]
fn an_absent_entry_is_no_field() {
    assert_eq!(check(&presence_cert(Typ::Bool)), Ok(()));
}

#[test]
fn flipping_a_presence_is_rejected() {
    rejected(&presence_cert(Typ::Unit), "V_Conv");
}

/// A trap at type `t`: `letrec f = program(x) do f(x) done in f()`.
fn trap_cert(t: Typ) -> Cert {
    let call = |depth| Exp::Proj(bx(Exp::Bvar(depth)), L0);
    let exp = Exp::Letrec(
        vec![field(
            L0,
            Exp::Abs(bx(Exp::App(bx(call(1)), bx(Exp::Bvar(0))))),
        )],
        bx(Exp::App(bx(call(0)), bx(Exp::Unit))),
    );
    let row = Row::ext(L0, Typ::arrow(Typ::Unit, t.clone()), Row::Empty);
    let deriv = Deriv::Letrec {
        row,
        ks: vec![],
        rks: vec![],
        p: 1,
        q: 2,
        fields: vec![Deriv::Abs {
            x: 3,
            t1: Typ::Unit,
            body: bx(app(Deriv::Proj(bx(var())), var())),
        }],
        body: bx(app(Deriv::Proj(bx(var())), Deriv::Unit)),
    };
    no_host(exp, t, deriv)
}

#[test]
fn a_trap_has_every_type() {
    assert_eq!(check(&trap_cert(Typ::Int)), Ok(()));
    assert_eq!(check(&trap_cert(Typ::Var(5))), Ok(()));
    assert_eq!(
        check(&trap_cert(Typ::record(Row::ext(
            L0,
            Typ::Bool,
            Row::Var(6)
        )))),
        Ok(())
    );
}

#[test]
fn a_trap_at_the_wrong_type_is_rejected() {
    let mut cert = trap_cert(Typ::Int);
    cert.ty = Typ::Bool;
    rejected(&cert, "program");
}

fn host_cert(host_ty: Typ) -> Cert {
    Cert {
        host: vec![(10, Scheme::mono(host_ty))],
        exp: Exp::App(bx(Exp::Fvar(10)), bx(Exp::Str(b"hi".to_vec()))),
        ty: Typ::Unit,
        deriv: app(var(), Deriv::Str),
    }
}

#[test]
fn a_write_builtin_is_a_host_name() {
    assert_eq!(
        check(&host_cert(Typ::arrow(Typ::String, Typ::Unit))),
        Ok(())
    );
}

#[test]
fn a_host_name_must_be_at_a_host_type() {
    let not_host = Typ::arrow(Typ::arrow(Typ::Int, Typ::Int), Typ::Unit);
    rejected(&host_cert(not_host), "host");
}

#[test]
fn a_name_outside_the_host_is_rejected() {
    let mut cert = host_cert(Typ::arrow(Typ::String, Typ::Unit));
    cert.exp = Exp::App(bx(Exp::Fvar(11)), bx(Exp::Str(vec![])));
    rejected(&cert, "program");
}

fn option_int() -> Group {
    Arc::new(Gdecl {
        name: 0,
        tags: vec![vec![], vec![1]],
    })
}

/// `match Some(1) { None -> 0, Some(v) -> v.0 }`
fn match_cert(arm_for_none: bool) -> Cert {
    let w = option_int();
    let payload = Exp::Rec(vec![field(0, Exp::Num(1))]);
    let cases = vec![(0, Exp::Num(0)), (1, Exp::Proj(bx(Exp::Bvar(0)), 0))];
    let cases = if arm_for_none {
        cases
    } else {
        cases[1..].to_vec()
    };
    let exp = Exp::Match(
        w.clone(),
        bx(Exp::Con(w.clone(), 1, bx(payload))),
        Arms {
            cases,
            default: None,
        },
    );
    let mut arms = vec![ArmDeriv {
        x: XA,
        body: Deriv::Num(Typ::Int),
    }];
    arms.push(ArmDeriv {
        x: XI,
        body: Deriv::Proj(bx(var())),
    });
    if !arm_for_none {
        arms.remove(0);
    }
    let deriv = Deriv::Match {
        ts: vec![],
        result: Typ::Int,
        scrutinee: bx(Deriv::Con {
            ts: vec![],
            inner: bx(Deriv::Record(vec![Deriv::Num(Typ::Int)])),
        }),
        arms,
        default: None,
    };
    no_host(exp, Typ::Int, deriv)
}

#[test]
fn a_match_over_a_declared_group() {
    assert_eq!(check(&match_cert(true)), Ok(()));
}

#[test]
fn a_match_that_misses_a_tag_is_rejected() {
    rejected(&match_cert(false), "V_Match");
}

/// `{m: program(self) do 1 done}`: a method of a literal takes the whole literal, which is a
/// recursive type, so the field is folded and its receiver is read after one unrolling.
fn obj_cert(fuel: u32) -> Cert {
    let body = Typ::arrow(
        Typ::record(Row::ext(L0, Typ::Bvar(0), Row::Empty)),
        Typ::Int,
    );
    let mu = Typ::mu(body.clone());
    let receiver = Typ::record(Row::ext(L0, mu.clone(), Row::Empty));
    let exp = Exp::Rec(vec![Field {
        label: L0,
        value: Exp::Fold(bx(Exp::Abs(bx(Exp::Num(1))))),
        method: true,
    }]);
    let deriv = Deriv::Obj {
        rt: Row::Empty,
        fuel: vec![fuel],
        fields: vec![Deriv::Fold {
            mu_body: body,
            inner: bx(Deriv::Abs {
                x: XA,
                t1: receiver,
                body: bx(Deriv::Num(Typ::Int)),
            }),
        }],
    };
    no_host(exp, Typ::record(Row::ext(L0, mu, Row::Empty)), deriv)
}

#[test]
fn a_method_literal_shares_one_receiver() {
    assert_eq!(check(&obj_cert(1)), Ok(()));
}

#[test]
fn a_method_without_the_fuel_to_unroll_is_rejected() {
    rejected(&obj_cert(0), "V_Obj");
}

/// `mu s. {l0: (s) -> a, l1: (s) -> b}` for the given results, one field per result.
fn object(results: &[Typ]) -> Typ {
    let row = results
        .iter()
        .zip([L0, L1])
        .rev()
        .fold(Row::Empty, |rest, (result, l)| {
            Row::ext(l, Typ::arrow(Typ::Bvar(0), result.clone()), rest)
        });
    Typ::mu(Typ::record(row))
}

/// A literal of methods returning `1`, the `i`th one's parameter written as `params[i]`.
fn mu_receiver_cert(params: &[Typ]) -> Cert {
    let labels = [L0, L1];
    let fields = params.iter().zip(labels).map(|(_, label)| Field {
        label,
        value: Exp::Abs(bx(Exp::Num(1))),
        method: true,
    });
    let row = params
        .iter()
        .zip(labels)
        .rev()
        .fold(Row::Empty, |rest, (p, l)| {
            Row::ext(l, Typ::arrow(p.clone(), Typ::Int), rest)
        });
    let derivs = params.iter().map(|p| Deriv::Abs {
        x: XA,
        t1: p.clone(),
        body: bx(Deriv::Num(Typ::Int)),
    });
    let deriv = Deriv::Obj {
        rt: Row::Empty,
        fuel: vec![0; params.len()],
        fields: derivs.collect(),
    };
    no_host(Exp::Rec(fields.collect()), Typ::record(row), deriv)
}

#[test]
fn a_method_parameter_may_be_the_receiver_folded() {
    let one = object(&[Typ::Int]);
    assert_eq!(check(&mu_receiver_cert(std::slice::from_ref(&one))), Ok(()));
    let two = object(&[Typ::Int, Typ::Int]);
    assert_eq!(check(&mu_receiver_cert(&[two.clone(), two])), Ok(()));
}

#[test]
fn a_folded_parameter_that_unrolls_to_another_record_is_rejected() {
    rejected(&mu_receiver_cert(&[object(&[Typ::Bool])]), "V_Obj");
}

#[test]
fn methods_whose_folded_receivers_disagree_are_rejected() {
    let right = object(&[Typ::Int, Typ::Int]);
    let wrong = object(&[Typ::Int, Typ::Bool]);
    rejected(&mu_receiver_cert(&[right, wrong]), "V_Obj");
}

/// `let o = {m: program(self) do 1 done} in ()`, the receiver read as `{l1 ^ Bool: Int; m: o; r}`
/// where the generalized row variable `r` lacks `l1` in the kinding environment. `teq` alone does
/// not drop that absent entry, so the receiver is not the shared row `{m: o; r}`.
fn receiver_under_lacks_cert() -> Cert {
    let r = Row::Var(7);
    let receiver_in = |inner: Typ| {
        Typ::record(Row::maybe(
            L1,
            Typ::Bool,
            Typ::Int,
            Row::ext(L0, inner, r.clone()),
        ))
    };
    let body = Typ::arrow(receiver_in(Typ::Bvar(0)), Typ::Int);
    let mu = Typ::mu(body.clone());
    let exp = Exp::Let(
        bx(Exp::Rec(vec![Field {
            label: L0,
            value: Exp::Fold(bx(Exp::Abs(bx(Exp::Num(1))))),
            method: true,
        }])),
        bx(Exp::Unit),
    );
    let obj = Deriv::Obj {
        rt: Row::Var(7),
        fuel: vec![1],
        fields: vec![Deriv::Fold {
            mu_body: body,
            inner: bx(Deriv::Abs {
                x: XA,
                t1: receiver_in(mu.clone()),
                body: bx(Deriv::Num(Typ::Int)),
            }),
        }],
    };
    let deriv = Deriv::Let {
        t1: Typ::record(Row::ext(L0, mu, Row::Empty)),
        tm: Typ::Unit,
        ks: vec![],
        rks: vec![(
            7,
            RKind {
                sort: Sort::Any,
                lacks: vec![L1],
            },
        )],
        x: XI,
        value: bx(obj),
        body: bx(Deriv::Unit),
    };
    no_host(exp, Typ::Unit, deriv)
}

#[test]
fn a_method_receiver_is_compared_by_teq_not_by_the_kinding_environment() {
    rejected(&receiver_under_lacks_cert(), "V_Obj");
}

#[test]
fn an_unguarded_recursive_type_does_not_fold() {
    let body = Typ::Bvar(0);
    let cert = no_host(
        Exp::Fold(bx(Exp::Unit)),
        Typ::mu(body.clone()),
        Deriv::Fold {
            mu_body: body,
            inner: bx(Deriv::Unit),
        },
    );
    rejected(&cert, "V_Fold");
}

#[test]
fn a_derivation_that_does_not_fit_its_term_is_rejected() {
    rejected(&no_host(Exp::True, Typ::Bool, Deriv::False), "vtyping");
}

#[test]
fn a_fold_unfolds_back() {
    let body = Typ::record(Row::ext(L0, Typ::Unit, Row::Empty));
    let rec = Exp::Rec(vec![field(L0, Exp::Unit)]);
    let folded = Deriv::Fold {
        mu_body: body.clone(),
        inner: bx(Deriv::Record(vec![Deriv::Unit])),
    };
    let cert = no_host(
        Exp::Unfold(bx(Exp::Fold(bx(rec)))),
        body.clone(),
        Deriv::Unfold {
            mu_body: body,
            inner: bx(folded),
        },
    );
    assert_eq!(check(&cert), Ok(()));
}

fn unit_record() -> Exp {
    Exp::Rec(vec![field(L0, Exp::Unit), field(L1, Exp::True)])
}

fn unit_record_deriv() -> Deriv {
    Deriv::Record(vec![Deriv::Unit, Deriv::True])
}

#[test]
fn a_projection_reads_the_first_field_of_a_row() {
    let exp = Exp::Proj(bx(unit_record()), L0);
    let deriv = Deriv::Proj(bx(unit_record_deriv()));
    assert_eq!(check(&no_host(exp, Typ::Unit, deriv)), Ok(()));
}

#[test]
fn a_projection_of_a_later_field_is_rejected() {
    let exp = Exp::Proj(bx(unit_record()), L1);
    let deriv = Deriv::Proj(bx(unit_record_deriv()));
    rejected(&no_host(exp, Typ::Bool, deriv), "V_Proj");
}

#[test]
fn a_projection_of_a_non_record_is_rejected() {
    let exp = Exp::Proj(bx(Exp::Unit), L0);
    rejected(
        &no_host(exp, Typ::Unit, Deriv::Proj(bx(Deriv::Unit))),
        "V_Proj",
    );
}

#[test]
fn a_restriction_drops_a_field_wherever_it_sits() {
    let exp = Exp::Restrict(bx(unit_record()), L1);
    let ty = Typ::record(Row::ext(L0, Typ::Unit, Row::Empty));
    let deriv = Deriv::Restrict(bx(unit_record_deriv()));
    assert_eq!(check(&no_host(exp, ty, deriv)), Ok(()));
}

#[test]
fn a_restriction_of_a_missing_field_is_rejected() {
    let exp = Exp::Restrict(bx(unit_record()), 9);
    let ty = Typ::record(Row::ext(L0, Typ::Unit, Row::ext(L1, Typ::Bool, Row::Empty)));
    let deriv = Deriv::Restrict(bx(unit_record_deriv()));
    rejected(&no_host(exp, ty, deriv), "V_Restrict");
}

/// `{} with l0 := 1` read at `{l0 ^ P: Int}`, where the spread rule needs `P` to be the entry's
/// presence: the base is `{}` converted to a record whose `l0` is a `Maybe` entry of presence
/// `pres`.
fn maybe_spread_cert(entry: Typ, value: Exp, value_deriv: Deriv) -> Cert {
    let base = Typ::record(Row::maybe(L0, Typ::Bool, entry.clone(), Row::Empty));
    let exp = Exp::Spread(bx(Exp::Rec(vec![])), L0, bx(value));
    let ty = Typ::record(Row::ext(L0, entry, Row::Empty));
    let deriv = Deriv::Spread(
        bx(Deriv::Conv {
            to: base,
            inner: bx(Deriv::Record(vec![])),
        }),
        bx(value_deriv),
    );
    no_host(exp, ty, deriv)
}

#[test]
fn a_spread_fills_a_maybe_entry() {
    let cert = maybe_spread_cert(Typ::Int, Exp::Num(1), Deriv::Num(Typ::Int));
    assert_eq!(check(&cert), Ok(()));
}

#[test]
fn a_spread_value_of_another_type_is_rejected() {
    let cert = maybe_spread_cert(Typ::Int, Exp::True, Deriv::True);
    rejected(&cert, "V_Spread");
}

#[test]
fn a_record_repeating_a_label_is_rejected() {
    let exp = Exp::Rec(vec![field(L0, Exp::Unit), field(L0, Exp::True)]);
    let ty = Typ::record(Row::ext(L0, Typ::Unit, Row::ext(L0, Typ::Bool, Row::Empty)));
    rejected(
        &no_host(exp, ty, Deriv::Record(vec![Deriv::Unit, Deriv::True])),
        "V_Record",
    );
}

#[test]
fn a_record_with_a_method_field_is_rejected() {
    let exp = Exp::Rec(vec![Field {
        label: L0,
        value: Exp::Unit,
        method: true,
    }]);
    let ty = Typ::record(Row::ext(L0, Typ::Unit, Row::Empty));
    rejected(
        &no_host(exp, ty, Deriv::Record(vec![Deriv::Unit])),
        "V_Record",
    );
}

#[test]
fn a_record_with_a_missing_field_derivation_is_rejected() {
    let ty = Typ::record(Row::ext(L0, Typ::Unit, Row::Empty));
    rejected(
        &no_host(
            Exp::Rec(vec![field(L0, Exp::Unit)]),
            ty,
            Deriv::Record(vec![]),
        ),
        "V_Record",
    );
}

#[test]
fn a_recursive_group_of_a_row_the_fields_do_not_have_is_rejected() {
    let mut cert = trap_cert(Typ::Int);
    if let Deriv::Letrec { row, .. } = &mut cert.deriv {
        *row = Row::ext(
            L0,
            Typ::arrow(Typ::Unit, Typ::Int),
            Row::ext(L1, Typ::Bool, Row::Empty),
        );
    }
    rejected(&cert, "V_Letrec");
}

#[test]
fn a_recursive_group_of_a_non_function_is_rejected() {
    let exp = Exp::Letrec(vec![field(L0, Exp::Unit)], bx(Exp::Unit));
    let deriv = Deriv::Letrec {
        row: Row::ext(L0, Typ::Unit, Row::Empty),
        ks: vec![],
        rks: vec![],
        p: 1,
        q: 2,
        fields: vec![Deriv::Unit],
        body: bx(Deriv::Unit),
    };
    rejected(&no_host(exp, Typ::Unit, deriv), "V_Letrec");
}

/// `Some(1)` at the group `option_int`, with the payload record and its derivation.
fn some_cert(payload: Exp, payload_deriv: Deriv, tag: u32) -> Cert {
    let w = option_int();
    let exp = Exp::Con(w.clone(), tag, bx(payload));
    let deriv = Deriv::Con {
        ts: vec![],
        inner: bx(payload_deriv),
    };
    no_host(exp, Typ::grp(&w, Typ::Unit), deriv)
}

#[test]
fn a_constructor_applied_to_its_payload() {
    let payload = Exp::Rec(vec![field(0, Exp::Num(1))]);
    let deriv = Deriv::Record(vec![Deriv::Num(Typ::Int)]);
    assert_eq!(check(&some_cert(payload, deriv, 1)), Ok(()));
}

#[test]
fn a_bare_constructor_has_the_unit_payload() {
    assert_eq!(check(&some_cert(Exp::Unit, Deriv::Unit, 0)), Ok(()));
}

#[test]
fn a_constructor_of_a_tag_outside_the_group_is_rejected() {
    rejected(&some_cert(Exp::Unit, Deriv::Unit, 2), "V_Con");
}

#[test]
fn a_constructor_with_too_many_slots_is_rejected() {
    let payload = Exp::Rec(vec![field(0, Exp::Num(1)), field(1, Exp::Num(2))]);
    let deriv = Deriv::Record(vec![Deriv::Num(Typ::Int), Deriv::Num(Typ::Int)]);
    rejected(&some_cert(payload, deriv, 1), "V_Con");
}

#[test]
fn a_constructor_with_a_payload_of_the_wrong_type_is_rejected() {
    let payload = Exp::Rec(vec![field(0, Exp::True)]);
    let deriv = Deriv::Record(vec![Deriv::True]);
    rejected(&some_cert(payload, deriv, 1), "V_Con");
}

#[test]
fn a_bare_tag_given_a_payload_is_rejected() {
    let payload = Exp::Rec(vec![field(0, Exp::Num(1))]);
    let deriv = Deriv::Record(vec![Deriv::Num(Typ::Int)]);
    rejected(&some_cert(payload, deriv, 0), "V_Con");
}

/// A group whose one tag holds a group parameter (slot 6), at the parameter `Bool`.
#[test]
fn a_constructor_reads_a_group_parameter_from_its_type_arguments() {
    let w = Arc::new(Gdecl {
        name: 7,
        tags: vec![vec![6]],
    });
    let exp = Exp::Con(w.clone(), 0, bx(Exp::Rec(vec![field(0, Exp::True)])));
    let ts = vec![Typ::Bool];
    let ty = Typ::grp(&w, Typ::arrow(Typ::Bool, Typ::Unit));
    let ok = Deriv::Con {
        ts: ts.clone(),
        inner: bx(Deriv::Record(vec![Deriv::True])),
    };
    assert_eq!(check(&no_host(exp.clone(), ty, ok)), Ok(()));
    let wrong = Deriv::Con {
        ts: vec![Typ::Int],
        inner: bx(Deriv::Record(vec![Deriv::True])),
    };
    rejected(
        &no_host(exp, Typ::grp(&w, Typ::arrow(Typ::Int, Typ::Unit)), wrong),
        "V_Con",
    );
}

/// `match None { None -> 0, Some(v) -> v.0 }` with each part replaced in turn.
struct OptionMatch {
    cases: Vec<(u32, Exp)>,
    default: Option<Box<Exp>>,
    arms: Vec<ArmDeriv>,
    default_deriv: Option<Box<Deriv>>,
    result: Typ,
}

fn arm(x: Atom, body: Deriv) -> ArmDeriv {
    ArmDeriv { x, body }
}

impl OptionMatch {
    fn new() -> Self {
        OptionMatch {
            cases: vec![(0, Exp::Num(0)), (1, Exp::Proj(bx(Exp::Bvar(0)), 0))],
            default: None,
            arms: vec![
                arm(XA, Deriv::Num(Typ::Int)),
                arm(XI, Deriv::Proj(bx(var()))),
            ],
            default_deriv: None,
            result: Typ::Int,
        }
    }

    fn cert(self) -> Cert {
        let w = option_int();
        let exp = Exp::Match(
            w.clone(),
            bx(Exp::Con(w, 0, bx(Exp::Unit))),
            Arms {
                cases: self.cases,
                default: self.default,
            },
        );
        let deriv = Deriv::Match {
            ts: vec![],
            result: self.result.clone(),
            scrutinee: bx(Deriv::Con {
                ts: vec![],
                inner: bx(Deriv::Unit),
            }),
            arms: self.arms,
            default: self.default_deriv,
        };
        no_host(exp, self.result, deriv)
    }
}

#[test]
fn a_match_accepts_the_arms_of_its_group() {
    assert_eq!(check(&OptionMatch::new().cert()), Ok(()));
}

#[test]
fn a_match_with_an_else_may_omit_a_tag() {
    let mut m = OptionMatch::new();
    m.cases.truncate(1);
    m.arms.truncate(1);
    m.default = Some(bx(Exp::Num(9)));
    m.default_deriv = Some(bx(Deriv::Num(Typ::Int)));
    assert_eq!(check(&m.cert()), Ok(()));
}

#[test]
fn a_match_of_only_an_else_is_accepted() {
    let mut m = OptionMatch::new();
    m.cases.clear();
    m.arms.clear();
    m.default = Some(bx(Exp::Num(9)));
    m.default_deriv = Some(bx(Deriv::Num(Typ::Int)));
    assert_eq!(check(&m.cert()), Ok(()));
}

#[test]
fn a_match_with_no_arms_and_no_else_is_rejected() {
    let mut m = OptionMatch::new();
    m.cases.clear();
    m.arms.clear();
    rejected(&m.cert(), "V_Match");
}

#[test]
fn a_match_naming_a_tag_twice_is_rejected() {
    let mut m = OptionMatch::new();
    m.cases[1].0 = 0;
    m.cases[1].1 = Exp::Num(1);
    m.arms[1] = arm(XI, Deriv::Num(Typ::Int));
    rejected(&m.cert(), "V_Match");
}

#[test]
fn a_match_naming_a_tag_outside_the_group_is_rejected() {
    let mut m = OptionMatch::new();
    m.cases[1].0 = 2;
    m.cases[1].1 = Exp::Num(1);
    m.arms[1] = arm(XI, Deriv::Num(Typ::Int));
    m.default = Some(bx(Exp::Num(9)));
    m.default_deriv = Some(bx(Deriv::Num(Typ::Int)));
    rejected(&m.cert(), "V_Match");
}

#[test]
fn a_match_arm_of_another_type_is_rejected() {
    let mut m = OptionMatch::new();
    m.cases[0].1 = Exp::True;
    m.arms[0] = arm(XA, Deriv::True);
    rejected(&m.cert(), "VA_cons");
}

#[test]
fn a_match_else_of_another_type_is_rejected() {
    let mut m = OptionMatch::new();
    m.cases.truncate(1);
    m.arms.truncate(1);
    m.default = Some(bx(Exp::True));
    m.default_deriv = Some(bx(Deriv::True));
    rejected(&m.cert(), "VA_else");
}

#[test]
fn a_match_else_without_its_derivation_is_rejected() {
    let mut m = OptionMatch::new();
    m.cases.truncate(1);
    m.arms.truncate(1);
    m.default = Some(bx(Exp::Num(9)));
    rejected(&m.cert(), "V_Match");
}

#[test]
fn a_match_with_a_missing_arm_derivation_is_rejected() {
    let mut m = OptionMatch::new();
    m.arms.pop();
    rejected(&m.cert(), "V_Match");
}

#[test]
fn a_match_with_an_extra_arm_derivation_is_rejected() {
    let mut m = OptionMatch::new();
    m.arms.push(arm(XA + 10, Deriv::Num(Typ::Int)));
    rejected(&m.cert(), "V_Match");
}

#[test]
fn sibling_match_arms_may_open_at_the_same_atom() {
    let mut m = OptionMatch::new();
    m.cases[1].1 = Exp::Num(1);
    m.arms[1] = arm(XA, Deriv::Num(Typ::Int));
    assert_eq!(check(&m.cert()), Ok(()));
}

#[test]
fn a_binder_inside_an_arm_may_not_reuse_the_arms_atom() {
    let mut m = OptionMatch::new();
    m.result = Typ::arrow(Typ::Int, Typ::Int);
    m.cases[0].1 = Exp::Abs(bx(Exp::Bvar(0)));
    m.cases[1].1 = Exp::Abs(bx(Exp::Bvar(0)));
    let id = |x| Deriv::Abs {
        x,
        t1: Typ::Int,
        body: bx(var()),
    };
    m.arms = vec![arm(XA, id(XI)), arm(XA, id(XA))];
    rejected(&m.cert(), "V_Abs");
}

#[test]
fn a_match_scrutinee_that_is_not_the_group_is_rejected() {
    let w = option_int();
    let exp = Exp::Match(
        w,
        bx(Exp::Unit),
        Arms {
            cases: vec![],
            default: Some(bx(Exp::Num(9))),
        },
    );
    let deriv = Deriv::Match {
        ts: vec![],
        result: Typ::Int,
        scrutinee: bx(Deriv::Unit),
        arms: vec![],
        default: Some(bx(Deriv::Num(Typ::Int))),
    };
    rejected(&no_host(exp, Typ::Int, deriv), "V_Match");
}

fn method_field(label: Label, value: Exp) -> Field {
    Field {
        label,
        value,
        method: true,
    }
}

fn obj(rt: Row, fuel: Vec<u32>, fields: Vec<Deriv>) -> Deriv {
    Deriv::Obj { rt, fuel, fields }
}

#[test]
fn an_object_of_plain_fields_needs_no_fuel() {
    let cert = no_host(
        Exp::Rec(vec![field(L0, Exp::Unit)]),
        Typ::record(Row::ext(L0, Typ::Unit, Row::Empty)),
        obj(Row::Empty, vec![], vec![Deriv::Unit]),
    );
    assert_eq!(check(&cert), Ok(()));
}

#[test]
fn an_object_repeating_a_label_is_rejected() {
    let cert = no_host(
        Exp::Rec(vec![field(L0, Exp::Unit), field(L0, Exp::Unit)]),
        Typ::record(row2(Typ::Unit, Typ::Unit)),
        obj(Row::Empty, vec![], vec![Deriv::Unit, Deriv::Unit]),
    );
    rejected(&cert, "V_Obj");
}

#[test]
fn a_method_that_is_not_a_function_is_rejected() {
    let cert = no_host(
        Exp::Rec(vec![method_field(L0, Exp::Unit)]),
        Typ::record(Row::ext(L0, Typ::Unit, Row::Empty)),
        obj(Row::Empty, vec![0], vec![Deriv::Unit]),
    );
    rejected(&cert, "V_Obj");
}

#[test]
fn a_method_whose_receiver_is_another_record_is_rejected() {
    let other = Typ::record(Row::ext(L1, Typ::Unit, Row::Empty));
    let body = Typ::arrow(other.clone(), Typ::Int);
    let cert = no_host(
        Exp::Rec(vec![method_field(L0, Exp::Abs(bx(Exp::Num(1))))]),
        Typ::record(Row::ext(L0, body, Row::Empty)),
        obj(
            Row::Empty,
            vec![0],
            vec![Deriv::Abs {
                x: XA,
                t1: other,
                body: bx(Deriv::Num(Typ::Int)),
            }],
        ),
    );
    rejected(&cert, "V_Obj");
}

#[test]
fn a_surplus_fuel_entry_is_rejected() {
    let mut cert = obj_cert(1);
    let Deriv::Obj { fuel, .. } = &mut cert.deriv else {
        unreachable!()
    };
    fuel.push(1);
    rejected(&cert, "V_Obj");
}

#[test]
fn a_receiver_unrolls_with_fuel_to_spare() {
    assert_eq!(check(&obj_cert(5)), Ok(()));
}

fn fold_body() -> Typ {
    Typ::record(Row::ext(L0, Typ::Unit, Row::Empty))
}

#[test]
fn a_fold_of_something_that_is_not_the_unrolling_is_rejected() {
    let body = fold_body();
    let cert = no_host(
        Exp::Fold(bx(Exp::Unit)),
        Typ::mu(body.clone()),
        Deriv::Fold {
            mu_body: body,
            inner: bx(Deriv::Unit),
        },
    );
    rejected(&cert, "V_Fold");
}

#[test]
fn an_unfold_of_something_that_is_not_the_recursive_type_is_rejected() {
    let body = fold_body();
    let cert = no_host(
        Exp::Unfold(bx(Exp::Unit)),
        body.clone(),
        Deriv::Unfold {
            mu_body: body,
            inner: bx(Deriv::Unit),
        },
    );
    rejected(&cert, "V_Unfold");
}

#[test]
fn an_unfold_of_an_unguarded_recursive_type_is_rejected() {
    let body = Typ::Bvar(0);
    let mu = Typ::mu(body.clone());
    let cert = no_host(
        Exp::Unfold(bx(Exp::Fold(bx(Exp::Unit)))),
        mu.clone(),
        Deriv::Unfold {
            mu_body: body.clone(),
            inner: bx(Deriv::Fold {
                mu_body: body,
                inner: bx(Deriv::Unit),
            }),
        },
    );
    rejected(&cert, "V_Unfold");
}
