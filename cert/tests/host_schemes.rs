//! The built-in host schemes of the concurrency track (`host_poly` in `proofs/Calculus/Values.v`):
//! `channel`, `bounded_channel` and `spawn`, each `forall a h.`, are accepted at a host name and
//! instantiated by `V_Var`; a near-miss is rejected as a host entry.

#[path = "vtyping/mod.rs"]
mod common;

use common::{app, bx, rejected};
use goat_cert::env::{RKind, Scheme, Sort};
use goat_cert::syntax::*;
use goat_cert::{TreeCert as Cert, TreeDeriv as Deriv};
use std::collections::BTreeSet;
use std::sync::Arc;

const A: Atom = 1;
const H: Atom = 2;
const NAME: Atom = 10;
const SEND: Label = 0;
const RECEIVE: Label = 1;
const TRY_RECEIVE: Label = 2;

fn group(tags: Vec<Vec<u32>>) -> Group {
    Arc::new(Gdecl { name: 7, tags })
}

fn arrow(a: Typ, b: Typ) -> Typ {
    Typ::arrow(a, b)
}

fn var(a: Atom) -> Typ {
    Typ::Var(a)
}

fn send_ty() -> Typ {
    arrow(var(H), arrow(var(A), Typ::Unit))
}

fn receive_ty() -> Typ {
    arrow(var(H), var(A))
}

fn try_receive_ty(w: &Group) -> Typ {
    arrow(var(H), Typ::grp(w, arrow(var(A), Typ::Unit)))
}

/// `Result(a, why)` in the group `r`.
fn outcome(r: &Group, why: Typ) -> Typ {
    Typ::grp(r, arrow(var(A), arrow(why, Typ::Unit)))
}

fn task_receive_ty(r: &Group) -> Typ {
    arrow(var(H), outcome(r, Typ::String))
}

fn task_try_receive_ty(w: &Group, r: &Group) -> Typ {
    arrow(
        var(H),
        Typ::grp(w, arrow(outcome(r, Typ::String), Typ::Unit)),
    )
}

fn handle_row(labels: [Label; 2], receive: Typ, try_receive: Typ) -> Row {
    let [at_receive, at_try_receive] = labels;
    Row::ext(
        at_receive,
        receive,
        Row::ext(at_try_receive, try_receive, Row::Empty),
    )
}

fn channel_tail(w: &Group, receive: Label, try_receive: Label) -> Row {
    handle_row([receive, try_receive], receive_ty(), try_receive_ty(w))
}

fn task_row(r: &Group, receive: Label, try_receive: Label) -> Row {
    let w = option_group();
    handle_row(
        [receive, try_receive],
        task_receive_ty(r),
        task_try_receive_ty(&w, r),
    )
}

fn channel_row(w: &Group, labels: [Label; 3]) -> Row {
    let [send, receive, try_receive] = labels;
    Row::ext(send, send_ty(), channel_tail(w, receive, try_receive))
}

fn poly(body: Typ) -> Scheme {
    Scheme {
        tq: BTreeSet::from([A, H]),
        rq: BTreeSet::new(),
        body,
        sk: vec![],
        rk: vec![],
    }
}

fn option_group() -> Group {
    group(vec![vec![], vec![6]])
}

fn result_group() -> Group {
    group(vec![vec![6], vec![7]])
}

fn channel(param: Typ) -> Scheme {
    poly(arrow(
        param,
        Typ::record(channel_row(&option_group(), [SEND, RECEIVE, TRY_RECEIVE])),
    ))
}

fn task(row: Row) -> Scheme {
    poly(arrow(arrow(Typ::Unit, var(A)), Typ::record(row)))
}

fn spawn() -> Scheme {
    task(task_row(&result_group(), RECEIVE, TRY_RECEIVE))
}

fn with_host(scheme: Scheme) -> Cert {
    Cert {
        host: vec![(NAME, scheme)],
        exp: Exp::Unit,
        ty: Typ::Unit,
        deriv: Deriv::Unit,
    }
}

/// The host name applied to `arg`, at `a := Int` and `h := Unit`.
fn instantiated(host: Scheme, arg: Exp, arg_deriv: Deriv) -> Cert {
    let Typ::Arrow(_, handle) = &host.body else {
        panic!("a host scheme is an arrow");
    };
    Cert {
        ty: subst(handle),
        host: vec![(NAME, host)],
        exp: Exp::App(bx(Exp::Fvar(NAME)), bx(arg)),
        deriv: app(
            Deriv::Var {
                cs: vec![(A, Typ::Int), (H, Typ::Unit)],
                cr: vec![],
            },
            arg_deriv,
        ),
    }
}

/// The handle type with `a := Int` and `h := Unit`.
fn subst(t: &Typ) -> Typ {
    match t {
        Typ::Var(x) if *x == A => Typ::Int,
        Typ::Var(x) if *x == H => Typ::Unit,
        Typ::Arrow(p, r) => arrow(subst(p), subst(r)),
        Typ::Record(r) => Typ::record(subst_row(r)),
        Typ::Grp(w, a) => Typ::grp(w, subst(a)),
        other => other.clone(),
    }
}

fn subst_row(r: &Row) -> Row {
    match r {
        Row::Ext(l, t, rest) => Row::ext(*l, subst(t), subst_row(rest)),
        _ => Row::Empty,
    }
}

#[test]
fn channel_is_a_host_scheme_and_instantiates() {
    let cert = instantiated(channel(Typ::Unit), Exp::Unit, Deriv::Unit);
    assert_eq!(cert.check(), Ok(()));
}

#[test]
fn bounded_channel_is_a_host_scheme_and_instantiates() {
    let cert = instantiated(channel(Typ::Int), Exp::Num(2), Deriv::Num(Typ::Int));
    assert_eq!(cert.check(), Ok(()));
}

#[test]
fn spawn_is_a_host_scheme_and_instantiates() {
    assert_eq!(with_host(spawn()).check(), Ok(()));
    let task = Exp::Abs(bx(Exp::Num(1)));
    let typed = Deriv::Abs {
        x: 30,
        t1: Typ::Unit,
        body: bx(Deriv::Num(Typ::Int)),
    };
    assert_eq!(instantiated(spawn(), task, typed).check(), Ok(()));
}

#[test]
fn the_type_arguments_may_come_in_either_order() {
    let mut s = spawn();
    s.tq = BTreeSet::from([H, A]);
    assert_eq!(with_host(s).check(), Ok(()));
}

#[test]
fn a_mono_host_entry_still_works() {
    let mono = Scheme::mono(arrow(Typ::String, Typ::Unit));
    assert_eq!(with_host(mono).check(), Ok(()));
}

#[test]
fn a_mono_entry_must_still_be_at_a_host_type() {
    let not_host = Scheme::mono(arrow(arrow(Typ::Int, Typ::Int), Typ::Unit));
    rejected(&with_host(not_host), "host");
}

#[test]
fn a_poly_entry_that_is_not_built_in_is_rejected() {
    let identity = poly(arrow(var(A), var(A)));
    rejected(&with_host(identity), "host");
}

#[test]
fn a_handle_whose_send_ignores_the_message_is_rejected() {
    let w = option_group();
    let bad_send = arrow(var(H), Typ::Unit);
    let row = Row::ext(SEND, bad_send, channel_tail(&w, RECEIVE, TRY_RECEIVE));
    let s = poly(arrow(Typ::Unit, Typ::record(row)));
    rejected(&with_host(s), "host");
}

#[test]
fn a_channel_with_a_repeated_label_is_rejected() {
    let w = option_group();
    let s = poly(arrow(
        Typ::Unit,
        Typ::record(channel_row(&w, [SEND, RECEIVE, SEND])),
    ));
    rejected(&with_host(s), "host");
}

#[test]
fn a_spawn_with_equal_labels_is_rejected() {
    let s = task(task_row(&result_group(), RECEIVE, RECEIVE));
    rejected(&with_host(s), "host");
}

#[test]
fn a_task_handle_that_gives_the_plain_value_is_rejected() {
    let row = channel_tail(&option_group(), RECEIVE, TRY_RECEIVE);
    rejected(&with_host(task(row)), "host");
}

#[test]
fn a_task_result_with_wrong_slots_is_rejected() {
    for slots in [
        vec![vec![7], vec![6]],
        vec![vec![6], vec![6]],
        vec![vec![], vec![6]],
        vec![vec![6], vec![1]],
    ] {
        let s = task(task_row(&group(slots), RECEIVE, TRY_RECEIVE));
        rejected(&with_host(s), "host");
    }
}

#[test]
fn a_task_result_whose_failure_is_not_text_is_rejected() {
    let (w, r) = (option_group(), result_group());
    let row = handle_row(
        [RECEIVE, TRY_RECEIVE],
        arrow(var(H), outcome(&r, Typ::Int)),
        task_try_receive_ty(&w, &r),
    );
    rejected(&with_host(task(row)), "host");
}

#[test]
fn a_task_that_tries_for_the_plain_value_is_rejected() {
    let (w, r) = (option_group(), result_group());
    let row = handle_row(
        [RECEIVE, TRY_RECEIVE],
        task_receive_ty(&r),
        try_receive_ty(&w),
    );
    rejected(&with_host(task(row)), "host");
}

#[test]
fn a_channel_that_receives_a_result_is_rejected() {
    let r = result_group();
    let row = Row::ext(SEND, send_ty(), task_row(&r, RECEIVE, TRY_RECEIVE));
    let s = poly(arrow(Typ::Unit, Typ::record(row)));
    rejected(&with_host(s), "host");
}

#[test]
fn a_try_receive_outside_the_option_group_is_rejected() {
    let (other, r) = (group(vec![vec![], vec![1]]), result_group());
    let row = handle_row(
        [RECEIVE, TRY_RECEIVE],
        task_receive_ty(&r),
        task_try_receive_ty(&other, &r),
    );
    rejected(&with_host(task(row)), "host");
}

#[test]
fn a_channel_made_from_a_string_is_rejected() {
    rejected(&with_host(channel(Typ::String)), "host");
}

#[test]
fn a_third_quantified_variable_is_rejected() {
    let mut s = spawn();
    s.tq.insert(3);
    rejected(&with_host(s), "host");
}

#[test]
fn a_single_quantified_variable_is_rejected() {
    let mut s = spawn();
    s.tq = BTreeSet::from([A]);
    rejected(&with_host(s), "host");
}

#[test]
fn a_quantified_row_variable_is_rejected() {
    let mut s = spawn();
    s.rq.insert(5);
    rejected(&with_host(s), "host");
}

#[test]
fn a_constrained_quantified_variable_is_rejected() {
    let mut s = spawn();
    s.sk = vec![(A, Sort::Numeric)];
    rejected(&with_host(s), "host");
    let mut s = spawn();
    s.rk = vec![(
        5,
        RKind {
            sort: Sort::Any,
            lacks: vec![0],
        },
    )];
    rejected(&with_host(s), "host");
}
