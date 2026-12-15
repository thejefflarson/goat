//! The worked examples of `proofs/GoatPhase1.v` to `GoatPhase6.v` as certificates: each accepted
//! example is a derivation of `vtyping`, each rejected one a forged derivation that fails at the
//! rule the Rocq example says is missing. The last tests mutate valid certificates one choice at
//! a time and require each mutant to fail.

use goat_cert::env::Sort;
use goat_cert::syntax::*;
use goat_cert::{ArmDeriv, Cert, Deriv, check};
use std::sync::Arc;

const TA: Atom = 1;
const XA: Atom = 2;
const XB: Atom = 3;
const XP: Atom = 4;
const XQ: Atom = 5;
const L0: Label = 0;
const L1: Label = 1;

fn bx<T>(t: T) -> Box<T> {
    Box::new(t)
}

fn num(n: i64) -> Exp {
    Exp::Num(n)
}

fn bin(a: Exp, o: Bop, b: Exp) -> Exp {
    Exp::Bin(bx(a), o, bx(b))
}

fn field(label: Label, value: Exp) -> Field {
    Field {
        label,
        value,
        method: false,
    }
}

fn row(entries: &[(Label, Typ)]) -> Row {
    entries
        .iter()
        .rev()
        .fold(Row::Empty, |rest, (l, t)| Row::ext(*l, t.clone(), rest))
}

fn record(entries: &[(Label, Typ)]) -> Typ {
    Typ::record(row(entries))
}

fn var() -> Deriv {
    var_at(&[])
}

fn var_at(cs: &[(Atom, Typ)]) -> Deriv {
    Deriv::Var {
        cs: cs.to_vec(),
        cr: vec![],
    }
}

fn app(f: Deriv, a: Deriv) -> Deriv {
    Deriv::App(bx(f), bx(a))
}

fn proj(d: Deriv) -> Deriv {
    Deriv::Proj(bx(d))
}

fn bin_d(a: Deriv, b: Deriv) -> Deriv {
    Deriv::Bin(bx(a), bx(b))
}

fn abs_d(x: Atom, t1: Typ, body: Deriv) -> Deriv {
    Deriv::Abs {
        x,
        t1,
        body: bx(body),
    }
}

fn cert(exp: Exp, ty: Typ, deriv: Deriv) -> Cert {
    Cert {
        host: vec![],
        exp,
        ty,
        deriv,
    }
}

fn accepted(cert: &Cert) {
    assert_eq!(check(cert), Ok(()));
}

fn rejected(cert: &Cert, rule: &str) {
    match check(cert) {
        Ok(()) => panic!("a forged certificate verified"),
        Err(e) => assert_eq!(e.rule, rule, "{e}"),
    }
}

// ---- Phase 1: base types, operators, coercion ----

#[test]
fn quotient_of_floats_is_a_float() {
    accepted(&cert(
        bin(Exp::Dec, Bop::Div, Exp::Dec),
        Typ::Float,
        bin_d(Deriv::Dec, Deriv::Dec),
    ));
}

#[test]
fn integer_subtraction_and_floor_division_are_ints() {
    let operands = || bin_d(Deriv::Num(Typ::Int), Deriv::Num(Typ::Int));
    accepted(&cert(bin(num(1), Bop::Sub, num(2)), Typ::Int, operands()));
    accepted(&cert(bin(num(5), Bop::FDiv, num(0)), Typ::Int, operands()));
}

#[test]
fn a_coerced_mixed_sum_is_a_float() {
    accepted(&cert(
        bin(Exp::Dec, Bop::Add, Exp::ToFloat(bx(num(2)))),
        Typ::Float,
        bin_d(Deriv::Dec, Deriv::ToFloat(bx(Deriv::Num(Typ::Int)))),
    ));
}

#[test]
fn an_uncoerced_mixed_sum_is_rejected() {
    rejected(
        &cert(
            bin(Exp::Dec, Bop::Add, num(2)),
            Typ::Float,
            bin_d(Deriv::Dec, Deriv::Num(Typ::Int)),
        ),
        "V_Bin",
    );
}

#[test]
fn a_numeral_read_as_a_float_needs_no_coercion() {
    accepted(&cert(
        bin(Exp::Dec, Bop::Add, num(2)),
        Typ::Float,
        bin_d(Deriv::Dec, Deriv::Num(Typ::Float)),
    ));
}

#[test]
fn strings_bools_and_units_compare() {
    accepted(&cert(
        bin(Exp::Str(vec![1]), Bop::Lt, Exp::Str(vec![2])),
        Typ::Bool,
        bin_d(Deriv::Str, Deriv::Str),
    ));
    accepted(&cert(
        bin(Exp::False, Bop::Lt, Exp::True),
        Typ::Bool,
        bin_d(Deriv::False, Deriv::True),
    ));
    accepted(&cert(
        bin(Exp::Unit, Bop::Eq, Exp::Unit),
        Typ::Bool,
        bin_d(Deriv::Unit, Deriv::Unit),
    ));
}

#[test]
fn a_bool_does_not_coerce_to_float() {
    rejected(
        &cert(
            Exp::ToFloat(bx(Exp::True)),
            Typ::Float,
            Deriv::ToFloat(bx(Deriv::True)),
        ),
        "V_ToFloat",
    );
}

#[test]
fn boolean_arithmetic_is_rejected() {
    rejected(
        &cert(
            bin(Exp::True, Bop::Add, Exp::False),
            Typ::Bool,
            bin_d(Deriv::True, Deriv::False),
        ),
        "V_Bin",
    );
}

#[test]
fn a_number_is_not_a_condition() {
    rejected(
        &cert(
            Exp::Ite(bx(num(1)), bx(num(2)), bx(num(3))),
            Typ::Int,
            Deriv::If(
                bx(Deriv::Num(Typ::Int)),
                bx(Deriv::Num(Typ::Int)),
                bx(Deriv::Num(Typ::Int)),
            ),
        ),
        "V_If",
    );
}

fn float_branches(else_branch: Typ) -> Cert {
    cert(
        Exp::Ite(bx(Exp::True), bx(Exp::Dec), bx(num(2))),
        Typ::Float,
        Deriv::If(bx(Deriv::True), bx(Deriv::Dec), bx(Deriv::Num(else_branch))),
    )
}

#[test]
fn an_int_branch_is_read_at_float_to_meet_a_float_branch() {
    accepted(&float_branches(Typ::Float));
    rejected(&float_branches(Typ::Int), "V_If");
}

/// `let n = 1 in {l0: n + 1, l1: n + 1.0}`: a bare numeral generalizes at the sort `Literal`.
fn numeral_let(first: Typ, second: Typ) -> Cert {
    let exp = Exp::Let(
        bx(num(1)),
        bx(Exp::Rec(vec![
            field(L0, bin(Exp::Bvar(0), Bop::Add, num(1))),
            field(L1, bin(Exp::Bvar(0), Bop::Add, Exp::Dec)),
        ])),
    );
    let deriv = Deriv::Let {
        t1: Typ::Var(TA),
        tm: Typ::Unit,
        ks: vec![(TA, Sort::Literal)],
        rks: vec![],
        x: XP,
        value: bx(Deriv::Num(Typ::Var(TA))),
        body: bx(Deriv::Record(vec![
            bin_d(var_at(&[(TA, first)]), Deriv::Num(Typ::Int)),
            bin_d(var_at(&[(TA, second)]), Deriv::Dec),
        ])),
    };
    cert(exp, record(&[(L0, Typ::Int), (L1, Typ::Float)]), deriv)
}

#[test]
fn a_numeral_binding_is_used_at_int_and_at_float() {
    accepted(&numeral_let(Typ::Int, Typ::Float));
}

#[test]
fn a_numeral_binding_is_not_a_string() {
    rejected(&numeral_let(Typ::String, Typ::Float), "V_Var");
}

// ---- Phase 2: recursion ----

/// `letrec p = {l0: program(n) do p.l0(n) done} in p.l0(1)`
fn countdown(member: Exp, member_deriv: Deriv) -> Cert {
    let exp = Exp::Letrec(
        vec![field(L0, member)],
        bx(Exp::App(bx(Exp::Proj(bx(Exp::Bvar(0)), L0)), bx(num(1)))),
    );
    let deriv = Deriv::Letrec {
        row: row(&[(L0, Typ::arrow(Typ::Int, Typ::Int))]),
        ks: vec![],
        rks: vec![],
        p: XP,
        q: XQ,
        fields: vec![member_deriv],
        body: bx(app(proj(var()), Deriv::Num(Typ::Int))),
    };
    cert(exp, Typ::Int, deriv)
}

#[test]
fn a_recursive_group_types() {
    let member = Exp::Abs(bx(Exp::App(
        bx(Exp::Proj(bx(Exp::Bvar(1)), L0)),
        bx(Exp::Bvar(0)),
    )));
    let member_deriv = abs_d(XA, Typ::Int, app(proj(var()), var()));
    accepted(&countdown(member, member_deriv));
}

#[test]
fn a_binder_atom_must_be_fresh() {
    let exp = Exp::Abs(bx(Exp::Abs(bx(Exp::Bvar(0)))));
    let inner = abs_d(XA, Typ::Unit, var());
    rejected(
        &cert(
            exp,
            Typ::arrow(Typ::Unit, Typ::arrow(Typ::Unit, Typ::Unit)),
            abs_d(XA, Typ::Unit, inner),
        ),
        "V_Abs",
    );
}

#[test]
fn a_group_member_must_be_a_function() {
    rejected(&countdown(num(1), Deriv::Num(Typ::Int)), "V_Letrec");
}

// ---- Phase 3: tag groups ----

fn group(name: u32, tags: Vec<Vec<u32>>) -> Group {
    Arc::new(Gdecl { name, tags })
}

fn shot() -> Group {
    group(1, vec![vec![], vec![1]])
}

fn level() -> Group {
    group(2, vec![vec![], vec![], vec![]])
}

fn list_g() -> Group {
    group(3, vec![vec![], vec![6, 0]])
}

fn con(w: &Group, tg: u32, e: Exp) -> Exp {
    Exp::Con(w.clone(), tg, bx(e))
}

fn con_d(ts: &[Typ], inner: Deriv) -> Deriv {
    Deriv::Con {
        ts: ts.to_vec(),
        inner: bx(inner),
    }
}

#[test]
fn a_tag_with_a_payload_and_a_bare_tag_build() {
    let w = shot();
    let ty = Typ::grp(&w, spine(&[]));
    accepted(&cert(
        con(&w, 1, Exp::Rec(vec![field(L0, num(3))])),
        ty.clone(),
        con_d(&[], Deriv::Record(vec![Deriv::Num(Typ::Int)])),
    ));
    accepted(&cert(con(&w, 0, Exp::Unit), ty, con_d(&[], Deriv::Unit)));
}

fn link(h: Exp, t: Exp) -> Exp {
    con(&list_g(), 1, Exp::Rec(vec![field(L0, h), field(L1, t)]))
}

fn link_d(ts: &[Typ], h: Deriv, t: Deriv) -> Deriv {
    con_d(ts, Deriv::Record(vec![h, t]))
}

#[test]
fn a_generic_list_builds_at_its_parameter() {
    let ts = [Typ::Int];
    let empty = con_d(&ts, Deriv::Unit);
    let two = link_d(&ts, Deriv::Num(Typ::Int), empty);
    let one_two = link_d(&ts, Deriv::Num(Typ::Int), two);
    accepted(&cert(
        link(num(1), link(num(2), con(&list_g(), 0, Exp::Unit))),
        Typ::grp(&list_g(), spine(&ts)),
        one_two,
    ));
}

#[test]
fn a_list_of_mixed_elements_is_rejected() {
    let empty_str = con_d(&[Typ::String], Deriv::Unit);
    let tail = link_d(&[Typ::String], Deriv::Str, empty_str);
    let mixed = link_d(&[Typ::Bool], Deriv::True, tail);
    rejected(
        &cert(
            link(
                Exp::True,
                link(Exp::Str(vec![97]), con(&list_g(), 0, Exp::Unit)),
            ),
            Typ::grp(&list_g(), spine(&[Typ::Bool])),
            mixed,
        ),
        "V_Con",
    );
}

#[test]
fn a_tag_outside_the_group_is_rejected() {
    let w = shot();
    rejected(
        &cert(
            con(&w, 5, Exp::Unit),
            Typ::grp(&w, spine(&[])),
            con_d(&[], Deriv::Unit),
        ),
        "V_Con",
    );
}

fn shot_match(cases: Vec<(u32, Exp)>, default: Option<Exp>, arms: Vec<ArmDeriv>) -> Cert {
    let w = shot();
    let has_default = default.is_some();
    let exp = Exp::Match(
        w.clone(),
        bx(con(&w, 0, Exp::Unit)),
        Arms {
            cases,
            default: default.map(Box::new),
        },
    );
    let deriv = Deriv::Match {
        ts: vec![],
        result: Typ::Int,
        scrutinee: bx(con_d(&[], Deriv::Unit)),
        arms,
        default: has_default.then(|| bx(Deriv::Num(Typ::Int))),
    };
    cert(exp, Typ::Int, deriv)
}

fn hit_arm() -> (u32, Exp) {
    (1, Exp::Proj(bx(Exp::Bvar(0)), L0))
}

fn hit_arm_d(x: Atom) -> ArmDeriv {
    ArmDeriv {
        x,
        body: proj(var()),
    }
}

#[test]
fn an_else_arm_covers_the_tags_no_arm_names() {
    accepted(&shot_match(
        vec![hit_arm()],
        Some(num(0)),
        vec![hit_arm_d(XA)],
    ));
}

#[test]
fn a_match_without_an_else_must_name_every_tag() {
    rejected(
        &shot_match(vec![hit_arm()], None, vec![hit_arm_d(XA)]),
        "V_Match",
    );
}

#[test]
fn a_repeated_arm_is_rejected() {
    rejected(
        &shot_match(
            vec![hit_arm(), hit_arm()],
            Some(num(0)),
            vec![hit_arm_d(XA), hit_arm_d(XB)],
        ),
        "V_Match",
    );
}

// ---- Phase 4: records ----

fn xy_exp() -> Exp {
    Exp::Rec(vec![field(L0, num(1)), field(L1, num(2))])
}

fn xy_d() -> Deriv {
    Deriv::Record(vec![Deriv::Num(Typ::Int), Deriv::Num(Typ::Int)])
}

fn row_y() -> Row {
    row(&[(L1, Typ::Int)])
}

fn row_xy() -> Row {
    row(&[(L0, Typ::Int), (L1, Typ::Int)])
}

#[test]
fn a_record_literal_types() {
    accepted(&cert(
        xy_exp(),
        record(&[(L0, Typ::Int), (L1, Typ::Int)]),
        xy_d(),
    ));
}

#[test]
fn a_repeated_label_is_not_a_record() {
    let exp = Exp::Rec(vec![field(L0, num(1)), field(L0, num(2))]);
    rejected(
        &cert(exp, record(&[(L0, Typ::Int), (L0, Typ::Int)]), xy_d()),
        "V_Record",
    );
}

#[test]
fn a_spread_adds_a_missing_field() {
    let only_y = Exp::Rec(vec![field(L1, num(2))]);
    accepted(&cert(
        Exp::Spread(bx(only_y), L0, bx(num(5))),
        Typ::record(row_xy()),
        Deriv::SpreadL(
            bx(Deriv::Record(vec![Deriv::Num(Typ::Int)])),
            bx(Deriv::Num(Typ::Int)),
        ),
    ));
}

#[test]
fn a_spread_updates_a_present_field_through_its_maybe_reading() {
    let maybe = Typ::record(Row::maybe(L0, Typ::Unit, Typ::Int, row_y()));
    let base = Deriv::Conv {
        to: maybe,
        inner: bx(xy_d()),
    };
    accepted(&cert(
        Exp::Spread(bx(xy_exp()), L0, bx(num(5))),
        Typ::record(row_xy()),
        Deriv::Spread(bx(base), bx(Deriv::Num(Typ::Int))),
    ));
}

#[test]
fn a_spread_cannot_change_the_type_of_a_field() {
    let bool_x = Exp::Rec(vec![field(L0, Exp::True)]);
    let maybe = Typ::record(Row::maybe(L0, Typ::Unit, Typ::Bool, Row::Empty));
    let base = Deriv::Conv {
        to: maybe,
        inner: bx(Deriv::Record(vec![Deriv::True])),
    };
    rejected(
        &cert(
            Exp::Spread(bx(bool_x), L0, bx(num(1))),
            record(&[(L0, Typ::Int)]),
            Deriv::Spread(bx(base), bx(Deriv::Num(Typ::Int))),
        ),
        "V_Spread",
    );
}

#[test]
fn a_restrict_drops_a_present_field() {
    accepted(&cert(
        Exp::Restrict(bx(xy_exp()), L0),
        Typ::record(row_y()),
        Deriv::Restrict(bx(xy_d())),
    ));
}

#[test]
fn a_restrict_of_a_missing_field_is_rejected() {
    let only_y = Exp::Rec(vec![field(L1, num(2))]);
    rejected(
        &cert(
            Exp::Restrict(bx(only_y), L0),
            Typ::record(Row::Empty),
            Deriv::Restrict(bx(Deriv::Record(vec![Deriv::Num(Typ::Int)]))),
        ),
        "V_Restrict",
    );
}

// ---- Phase 6: the Eq sort ----

#[test]
fn tags_of_a_group_compare() {
    let w = level();
    let exp = bin(con(&w, 0, Exp::Unit), Bop::Lt, con(&w, 1, Exp::Unit));
    let operand = || con_d(&[], Deriv::Unit);
    accepted(&cert(exp, Typ::Bool, bin_d(operand(), operand())));
}

#[test]
fn a_function_is_not_eq() {
    let id = || Exp::Abs(bx(Exp::Bvar(0)));
    let id_d = || abs_d(XA, Typ::Unit, var());
    rejected(
        &cert(bin(id(), Bop::Eq, id()), Typ::Bool, bin_d(id_d(), id_d())),
        "V_Bin",
    );
}

#[test]
fn a_record_compares_when_its_fields_do() {
    let one = || Exp::Rec(vec![field(L0, num(1))]);
    accepted(&cert(
        bin(one(), Bop::Eq, one()),
        Typ::Bool,
        bin_d(
            Deriv::Record(vec![Deriv::Num(Typ::Int)]),
            Deriv::Record(vec![Deriv::Num(Typ::Int)]),
        ),
    ));
}

#[test]
fn a_record_with_a_function_is_not_eq() {
    let f = || Exp::Rec(vec![field(L0, Exp::Abs(bx(Exp::Bvar(0))))]);
    let f_d = || Deriv::Record(vec![abs_d(XA, Typ::Unit, var())]);
    rejected(
        &cert(bin(f(), Bop::Eq, f()), Typ::Bool, bin_d(f_d(), f_d())),
        "V_Bin",
    );
}

/// `let same = program(a) do program(b) do a == b done done in same(true)(false)`, with the
/// parameter's type generalized at the sort `Eq`; `at` is the type `same` is used at.
fn same_cert(at: Typ) -> Cert {
    let a = Typ::Var(TA);
    let exp = Exp::Let(
        bx(Exp::Abs(bx(Exp::Abs(bx(bin(
            Exp::Bvar(1),
            Bop::Eq,
            Exp::Bvar(0),
        )))))),
        bx(Exp::App(
            bx(Exp::App(bx(Exp::Bvar(0)), bx(Exp::True))),
            bx(Exp::False),
        )),
    );
    let deriv = Deriv::Let {
        t1: Typ::arrow(a.clone(), Typ::arrow(a.clone(), Typ::Bool)),
        tm: Typ::Unit,
        ks: vec![(TA, Sort::Eq)],
        rks: vec![],
        x: XP,
        value: bx(abs_d(XA, a.clone(), abs_d(XB, a, bin_d(var(), var())))),
        body: bx(app(app(var_at(&[(TA, at)]), Deriv::True), Deriv::False)),
    };
    cert(exp, Typ::Bool, deriv)
}

#[test]
fn an_eq_generic_function_is_used_at_an_eq_type() {
    accepted(&same_cert(Typ::Bool));
}

#[test]
fn an_eq_generic_function_is_not_used_at_a_function() {
    rejected(&same_cert(Typ::arrow(Typ::Int, Typ::Int)), "V_Var");
}

// ---- Forged certificates: one choice mutated at a time ----

fn id_let() -> Cert {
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
        x: XP,
        value: bx(abs_d(XA, Typ::Var(TA), var())),
        body: bx(Deriv::Record(vec![
            app(var_at(&[(TA, Typ::Bool)]), Deriv::True),
            app(var_at(&[(TA, Typ::Unit)]), Deriv::Unit),
        ])),
    };
    cert(exp, record(&[(L0, Typ::Bool), (L1, Typ::Unit)]), deriv)
}

fn one_list() -> Cert {
    let ts = [Typ::Int];
    let empty = con_d(&ts, Deriv::Unit);
    cert(
        link(num(1), con(&list_g(), 0, Exp::Unit)),
        Typ::grp(&list_g(), spine(&ts)),
        link_d(&ts, Deriv::Num(Typ::Int), empty),
    )
}

fn spread_into_missing() -> Cert {
    let only_y = Exp::Rec(vec![field(L1, num(2))]);
    cert(
        Exp::Spread(bx(only_y), L0, bx(num(5))),
        Typ::record(row_xy()),
        Deriv::SpreadL(
            bx(Deriv::Record(vec![Deriv::Num(Typ::Int)])),
            bx(Deriv::Num(Typ::Int)),
        ),
    )
}

type Mutation = (&'static str, fn(&mut Cert));

fn every_mutant_fails(base: fn() -> Cert, mutations: &[Mutation]) {
    accepted(&base());
    for (name, mutate) in mutations {
        let mut forged = base();
        mutate(&mut forged);
        assert!(check(&forged).is_err(), "the mutant `{name}` verified");
    }
}

#[test]
fn forged_numeral_lets_fail() {
    every_mutant_fails(
        || numeral_let(Typ::Int, Typ::Float),
        &[
            ("the Literal sort is dropped", |c| {
                if let Deriv::Let { ks, .. } = &mut c.deriv {
                    ks.clear();
                }
            }),
            ("the let is made monomorphic", |c| {
                let Deriv::Let { x, value, body, .. } =
                    std::mem::replace(&mut c.deriv, Deriv::Unit)
                else {
                    unreachable!()
                };
                c.deriv = Deriv::LetMono { x, value, body };
            }),
            ("the conclusion is another type", |c| c.ty = Typ::Unit),
            ("a node is another constructor", |c| {
                if let Deriv::Let { value, .. } = &mut c.deriv {
                    **value = Deriv::Dec;
                }
            }),
            ("the generalized type is not the value's", |c| {
                if let Deriv::Let { t1, .. } = &mut c.deriv {
                    *t1 = Typ::Float;
                }
            }),
        ],
    );
}

#[test]
fn forged_polymorphic_lets_fail() {
    every_mutant_fails(
        id_let,
        &[
            (
                "the instantiation names a variable the scheme does not quantify",
                |c| {
                    if let Deriv::Let { body, .. } = &mut c.deriv
                        && let Deriv::Record(fs) = &mut **body
                    {
                        fs[0] = app(var_at(&[(99, Typ::Bool)]), Deriv::True);
                    }
                },
            ),
            ("the pinned type captures the quantified variable", |c| {
                if let Deriv::Let { tm, .. } = &mut c.deriv {
                    *tm = Typ::Var(TA);
                }
            }),
            ("the two fields swap derivations", |c| {
                if let Deriv::Let { body, .. } = &mut c.deriv
                    && let Deriv::Record(fs) = &mut **body
                {
                    fs.swap(0, 1);
                }
            }),
            ("the parameter's type is another variable", |c| {
                if let Deriv::Let { value, .. } = &mut c.deriv
                    && let Deriv::Abs { t1, .. } = &mut **value
                {
                    *t1 = Typ::Var(77);
                }
            }),
        ],
    );
}

#[test]
fn forged_groups_fail() {
    every_mutant_fails(
        one_list,
        &[
            ("the parameters change at the root", |c| {
                if let Deriv::Con { ts, .. } = &mut c.deriv {
                    *ts = vec![Typ::Bool];
                }
            }),
            ("the parameters change in the payload", |c| {
                if let Deriv::Con { inner, .. } = &mut c.deriv
                    && let Deriv::Record(fs) = &mut **inner
                {
                    fs[1] = con_d(&[Typ::Bool], Deriv::Unit);
                }
            }),
            ("the head's derivation is another type's", |c| {
                if let Deriv::Con { inner, .. } = &mut c.deriv
                    && let Deriv::Record(fs) = &mut **inner
                {
                    fs[0] = Deriv::True;
                }
            }),
            ("a conversion targets another group", |c| {
                let inner = std::mem::replace(&mut c.deriv, Deriv::Unit);
                c.deriv = Deriv::Conv {
                    to: Typ::grp(&shot(), spine(&[])),
                    inner: bx(inner),
                };
            }),
        ],
    );
}

#[test]
fn forged_spreads_fail() {
    every_mutant_fails(
        spread_into_missing,
        &[
            ("the lacking spread reads the field as present", |c| {
                let Deriv::SpreadL(base, value) = std::mem::replace(&mut c.deriv, Deriv::Unit)
                else {
                    unreachable!()
                };
                c.deriv = Deriv::Spread(base, value);
            }),
            ("the value has the wrong type", |c| {
                if let Deriv::SpreadL(_, value) = &mut c.deriv {
                    **value = Deriv::True;
                }
            }),
            ("a conversion reorders into another row", |c| {
                let inner = std::mem::replace(&mut c.deriv, Deriv::Unit);
                c.deriv = Deriv::Conv {
                    to: record(&[(L1, Typ::Bool), (L0, Typ::Int)]),
                    inner: bx(inner),
                };
            }),
            ("the base is not a record", |c| {
                if let Deriv::SpreadL(base, _) = &mut c.deriv {
                    **base = Deriv::Unit;
                }
            }),
        ],
    );
}
