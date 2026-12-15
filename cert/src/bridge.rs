//! What the executable checker's proofs say about the specification, apart from `spec.rs` itself:
//! the atoms a list holds, a term closed under its binders, a binder's stack of atoms read as
//! the term opened at them, and what it is for a judgement to have some derivation.

use crate::spec::*;
use vstd::prelude::*;
use vstd::seq_lib::*;

verus! {

/// The atoms a list holds, as the specification's `Set<nat>`.
pub open spec fn atoms(v: Seq<u32>) -> Set<nat> {
    Seq::new(v.len(), |i: int| v[i] as nat).to_set()
}

/// Every index of `e` is under `depth` binders and every free name is in `names`.
pub open spec fn closed(e: SExp, depth: nat, names: Set<Atom>) -> bool
    decreases e,
{
    match e {
        SExp::Bvar(n) => n < depth,
        SExp::Fvar(a) => names.contains(a),
        SExp::Abs(b) => closed(*b, depth + 1, names),
        SExp::App(a, b) => closed(*a, depth, names) && closed(*b, depth, names),
        SExp::Let(a, b) => closed(*a, depth, names) && closed(*b, depth + 1, names),
        SExp::Letrec(fs, b) => closed_fields(*fs, depth + 1, names) && closed(*b, depth + 1, names),
        SExp::Rec(fs) => closed_fields(*fs, depth, names),
        SExp::Proj(a, _) => closed(*a, depth, names),
        SExp::Ite(a, b, c) => closed(*a, depth, names) && closed(*b, depth, names) && closed(
            *c,
            depth,
            names,
        ),
        SExp::Bin(a, _, b) => closed(*a, depth, names) && closed(*b, depth, names),
        SExp::ToFloat(a) => closed(*a, depth, names),
        SExp::Con(_, _, a) => closed(*a, depth, names),
        SExp::Match(_, a, ars) => closed(*a, depth, names) && closed_arms(*ars, depth, names),
        SExp::Spread(a, _, b) => closed(*a, depth, names) && closed(*b, depth, names),
        SExp::Restrict(a, _) => closed(*a, depth, names),
        SExp::Fold(a) => closed(*a, depth, names),
        SExp::Unfold(a) => closed(*a, depth, names),
        _ => true,
    }
}

pub open spec fn closed_fields(fs: SFields, depth: nat, names: Set<Atom>) -> bool
    decreases fs,
{
    match fs {
        SFields::Nil => true,
        SFields::Cons(_, e, rest) => closed(*e, depth, names) && closed_fields(*rest, depth, names),
        SFields::Meth(_, e, rest) => closed(*e, depth, names) && closed_fields(*rest, depth, names),
    }
}

pub open spec fn closed_arms(ars: SArms, depth: nat, names: Set<Atom>) -> bool
    decreases ars,
{
    match ars {
        SArms::Nil => true,
        SArms::Else(e) => closed(*e, depth, names),
        SArms::Cons(_, e, rest) => closed(*e, depth + 1, names) && closed_arms(*rest, depth, names),
    }
}

/// `e` under the binder stack `sc` (innermost last), starting at the index `k`: each index the
/// stack binds is replaced by its atom. The executable checker reads an index through the stack
/// instead of opening the body, and this is what it reads.
pub open spec fn op(e: SExp, k: nat, sc: Seq<Atom>) -> SExp
    decreases e,
{
    match e {
        SExp::Bvar(n) => if k <= n && n - k < sc.len() {
            SExp::Fvar(sc[sc.len() - 1 - (n - k)])
        } else {
            e
        },
        SExp::Abs(b) => SExp::Abs(Box::new(op(*b, k + 1, sc))),
        SExp::App(a, b) => SExp::App(Box::new(op(*a, k, sc)), Box::new(op(*b, k, sc))),
        SExp::Let(a, b) => SExp::Let(Box::new(op(*a, k, sc)), Box::new(op(*b, k + 1, sc))),
        SExp::Letrec(fs, b) => SExp::Letrec(
            Box::new(op_fields(*fs, k + 1, sc)),
            Box::new(op(*b, k + 1, sc)),
        ),
        SExp::Rec(fs) => SExp::Rec(Box::new(op_fields(*fs, k, sc))),
        SExp::Proj(a, l) => SExp::Proj(Box::new(op(*a, k, sc)), l),
        SExp::Ite(a, b, c) => SExp::Ite(
            Box::new(op(*a, k, sc)),
            Box::new(op(*b, k, sc)),
            Box::new(op(*c, k, sc)),
        ),
        SExp::Bin(a, o, b) => SExp::Bin(Box::new(op(*a, k, sc)), o, Box::new(op(*b, k, sc))),
        SExp::ToFloat(a) => SExp::ToFloat(Box::new(op(*a, k, sc))),
        SExp::Con(w, tg, a) => SExp::Con(w, tg, Box::new(op(*a, k, sc))),
        SExp::Match(w, a, ars) => SExp::Match(
            w,
            Box::new(op(*a, k, sc)),
            Box::new(op_arms(*ars, k, sc)),
        ),
        SExp::Spread(a, l, b) => SExp::Spread(Box::new(op(*a, k, sc)), l, Box::new(op(*b, k, sc))),
        SExp::Restrict(a, l) => SExp::Restrict(Box::new(op(*a, k, sc)), l),
        SExp::Fold(a) => SExp::Fold(Box::new(op(*a, k, sc))),
        SExp::Unfold(a) => SExp::Unfold(Box::new(op(*a, k, sc))),
        _ => e,
    }
}

pub open spec fn op_fields(fs: SFields, k: nat, sc: Seq<Atom>) -> SFields
    decreases fs,
{
    match fs {
        SFields::Nil => SFields::Nil,
        SFields::Cons(l, e, rest) => SFields::Cons(
            l,
            Box::new(op(*e, k, sc)),
            Box::new(op_fields(*rest, k, sc)),
        ),
        SFields::Meth(l, e, rest) => SFields::Meth(
            l,
            Box::new(op(*e, k, sc)),
            Box::new(op_fields(*rest, k, sc)),
        ),
    }
}

pub open spec fn op_arms(ars: SArms, k: nat, sc: Seq<Atom>) -> SArms
    decreases ars,
{
    match ars {
        SArms::Nil => SArms::Nil,
        SArms::Else(e) => SArms::Else(Box::new(op(*e, k, sc))),
        SArms::Cons(tg, e, rest) => SArms::Cons(
            tg,
            Box::new(op(*e, k + 1, sc)),
            Box::new(op_arms(*rest, k, sc)),
        ),
    }
}

/// With no binder on the stack, a term reads as itself.
pub proof fn lemma_op_empty(e: SExp, k: nat)
    ensures
        op(e, k, Seq::empty()) == e,
    decreases e,
{
    match e {
        SExp::Abs(b) => lemma_op_empty(*b, k + 1),
        SExp::App(a, b) | SExp::Let(a, b) | SExp::Spread(a, _, b) | SExp::Bin(a, _, b) => {
            lemma_op_empty(*a, k);
            lemma_op_empty(*b, k + 1);
            lemma_op_empty(*b, k);
        },
        SExp::Ite(a, b, c) => {
            lemma_op_empty(*a, k);
            lemma_op_empty(*b, k);
            lemma_op_empty(*c, k);
        },
        SExp::Letrec(fs, b) => {
            lemma_op_fields_empty(*fs, k + 1);
            lemma_op_empty(*b, k + 1);
        },
        SExp::Rec(fs) => lemma_op_fields_empty(*fs, k),
        SExp::Proj(a, _) | SExp::ToFloat(a) | SExp::Con(_, _, a) | SExp::Restrict(a, _)
        | SExp::Fold(a) | SExp::Unfold(a) => lemma_op_empty(*a, k),
        SExp::Match(_, a, ars) => {
            lemma_op_empty(*a, k);
            lemma_op_arms_empty(*ars, k);
        },
        _ => {},
    }
}

pub proof fn lemma_op_fields_empty(fs: SFields, k: nat)
    ensures
        op_fields(fs, k, Seq::empty()) == fs,
    decreases fs,
{
    match fs {
        SFields::Nil => {},
        SFields::Cons(_, e, rest) | SFields::Meth(_, e, rest) => {
            lemma_op_empty(*e, k);
            lemma_op_fields_empty(*rest, k);
        },
    }
}

pub proof fn lemma_op_arms_empty(ars: SArms, k: nat)
    ensures
        op_arms(ars, k, Seq::empty()) == ars,
    decreases ars,
{
    match ars {
        SArms::Nil => {},
        SArms::Else(e) => lemma_op_empty(*e, k),
        SArms::Cons(_, e, rest) => {
            lemma_op_empty(*e, k + 1);
            lemma_op_arms_empty(*rest, k);
        },
    }
}

/// Opening the body at the atom `x` is pushing `x` on the stack.
pub proof fn lemma_open_op(e: SExp, k: nat, sc: Seq<Atom>, x: Atom)
    ensures
        open_exp(op(e, k + 1, sc), k, x) == op(e, k, sc.push(x)),
    decreases e,
{
    match e {
        SExp::Abs(b) => lemma_open_op(*b, k + 1, sc, x),
        SExp::App(a, b) | SExp::Spread(a, _, b) | SExp::Bin(a, _, b) => {
            lemma_open_op(*a, k, sc, x);
            lemma_open_op(*b, k, sc, x);
        },
        SExp::Let(a, b) => {
            lemma_open_op(*a, k, sc, x);
            lemma_open_op(*b, k + 1, sc, x);
        },
        SExp::Ite(a, b, c) => {
            lemma_open_op(*a, k, sc, x);
            lemma_open_op(*b, k, sc, x);
            lemma_open_op(*c, k, sc, x);
        },
        SExp::Letrec(fs, b) => {
            lemma_open_op_fields(*fs, k + 1, sc, x);
            lemma_open_op(*b, k + 1, sc, x);
        },
        SExp::Rec(fs) => lemma_open_op_fields(*fs, k, sc, x),
        SExp::Proj(a, _) | SExp::ToFloat(a) | SExp::Con(_, _, a) | SExp::Restrict(a, _)
        | SExp::Fold(a) | SExp::Unfold(a) => lemma_open_op(*a, k, sc, x),
        SExp::Match(_, a, ars) => {
            lemma_open_op(*a, k, sc, x);
            lemma_open_op_arms(*ars, k, sc, x);
        },
        _ => {},
    }
}

pub proof fn lemma_open_op_fields(fs: SFields, k: nat, sc: Seq<Atom>, x: Atom)
    ensures
        open_fields(op_fields(fs, k + 1, sc), k, x) == op_fields(fs, k, sc.push(x)),
    decreases fs,
{
    match fs {
        SFields::Nil => {},
        SFields::Cons(_, e, rest) | SFields::Meth(_, e, rest) => {
            lemma_open_op(*e, k, sc, x);
            lemma_open_op_fields(*rest, k, sc, x);
        },
    }
}

pub proof fn lemma_open_op_arms(ars: SArms, k: nat, sc: Seq<Atom>, x: Atom)
    ensures
        open_arms(op_arms(ars, k + 1, sc), k, x) == op_arms(ars, k, sc.push(x)),
    decreases ars,
{
    match ars {
        SArms::Nil => {},
        SArms::Else(e) => lemma_open_op(*e, k, sc, x),
        SArms::Cons(_, e, rest) => {
            lemma_open_op(*e, k + 1, sc, x);
            lemma_open_op_arms(*rest, k, sc, x);
        },
    }
}

/// A closed term read through a stack of known names has only known free names.
pub proof fn lemma_fv_op(e: SExp, k: nat, sc: Seq<Atom>, names: Set<Atom>)
    requires
        closed(e, k + sc.len(), names),
    ensures
        fv_exp(op(e, k, sc)).subset_of(names.union(sc.to_set())),
    decreases e,
{
    match e {
        SExp::Bvar(n) => {
            if k <= n && n - k < sc.len() {
                assert(sc.contains(sc[sc.len() - 1 - (n - k)]));
            }
        },
        SExp::Abs(b) => lemma_fv_op(*b, k + 1, sc, names),
        SExp::App(a, b) | SExp::Spread(a, _, b) | SExp::Bin(a, _, b) => {
            lemma_fv_op(*a, k, sc, names);
            lemma_fv_op(*b, k, sc, names);
        },
        SExp::Let(a, b) => {
            lemma_fv_op(*a, k, sc, names);
            lemma_fv_op(*b, k + 1, sc, names);
        },
        SExp::Ite(a, b, c) => {
            lemma_fv_op(*a, k, sc, names);
            lemma_fv_op(*b, k, sc, names);
            lemma_fv_op(*c, k, sc, names);
        },
        SExp::Letrec(fs, b) => {
            lemma_fv_op_fields(*fs, k + 1, sc, names);
            lemma_fv_op(*b, k + 1, sc, names);
        },
        SExp::Rec(fs) => lemma_fv_op_fields(*fs, k, sc, names),
        SExp::Proj(a, _) | SExp::ToFloat(a) | SExp::Con(_, _, a) | SExp::Restrict(a, _)
        | SExp::Fold(a) | SExp::Unfold(a) => lemma_fv_op(*a, k, sc, names),
        SExp::Match(_, a, ars) => {
            lemma_fv_op(*a, k, sc, names);
            lemma_fv_op_arms(*ars, k, sc, names);
        },
        _ => {},
    }
}

pub proof fn lemma_fv_op_fields(fs: SFields, k: nat, sc: Seq<Atom>, names: Set<Atom>)
    requires
        closed_fields(fs, k + sc.len(), names),
    ensures
        fv_fields(op_fields(fs, k, sc)).subset_of(names.union(sc.to_set())),
    decreases fs,
{
    match fs {
        SFields::Nil => {},
        SFields::Cons(_, e, rest) | SFields::Meth(_, e, rest) => {
            lemma_fv_op(*e, k, sc, names);
            lemma_fv_op_fields(*rest, k, sc, names);
        },
    }
}

pub proof fn lemma_fv_op_arms(ars: SArms, k: nat, sc: Seq<Atom>, names: Set<Atom>)
    requires
        closed_arms(ars, k + sc.len(), names),
    ensures
        fv_arms(op_arms(ars, k, sc)).subset_of(names.union(sc.to_set())),
    decreases ars,
{
    match ars {
        SArms::Nil => {},
        SArms::Else(e) => lemma_fv_op(*e, k, sc, names),
        SArms::Cons(_, e, rest) => {
            lemma_fv_op(*e, k + 1, sc, names);
            lemma_fv_op_arms(*rest, k, sc, names);
        },
    }
}

pub proof fn lemma_dom_contains(g: Ctx, a: Atom)
    ensures
        dom(g).contains(a) <==> exists|i: int| 0 <= i < g.len() && (#[trigger] g[i]).0 == a,
    decreases g.len(),
{
    if g.len() > 0 {
        lemma_dom_contains(g.drop_first(), a);
        if dom(g.drop_first()).contains(a) {
            let i = choose|i: int| 0 <= i < g.drop_first().len() && (#[trigger] g.drop_first()[i]).0 == a;
            assert(g[i + 1] == g.drop_first()[i]);
        }
        if exists|i: int| 0 <= i < g.len() && (#[trigger] g[i]).0 == a {
            let i = choose|i: int| 0 <= i < g.len() && (#[trigger] g[i]).0 == a;
            if i > 0 {
                assert(g.drop_first()[i - 1] == g[i]);
            }
        }
    }
}

pub proof fn lemma_dom_cons(x: Atom, s: SScheme, g: Ctx)
    ensures
        dom(cons_ctx(x, s, g)) == dom(g).insert(x),
{
    let c = cons_ctx(x, s, g);
    assert(c.drop_first() =~= g);
    assert(dom(c) =~= dom(g).insert(x));
}

pub proof fn lemma_uniq_cons(x: Atom, s: SScheme, g: Ctx)
    requires
        uniq(g),
        !dom(g).contains(x),
    ensures
        uniq(cons_ctx(x, s, g)),
{
    let c = cons_ctx(x, s, g);
    assert forall|i: int, j: int| 0 <= i < j < c.len() implies #[trigger] c[i].0 != #[trigger] c[j].0 by {
        if i == 0 {
            lemma_dom_contains(g, x);
            assert(c[j] == g[j - 1]);
        } else {
            assert(c[i] == g[i - 1]);
            assert(c[j] == g[j - 1]);
        }
    }
}

/// The rules of `valid` that need only the pieces of their premises, as `derivable`.
pub proof fn lemma_const(d: Denv, g: Ctx, e: SExp, t: STyp, dv: Deriv)
    requires
        valid(dv, d, g, e, t),
    ensures
        derivable(d, g, e, t),
{
}

pub proof fn lemma_abs(d: Denv, g: Ctx, b: SExp, t1: STyp, t2: STyp, x: Atom)
    requires
        fresh(x, g, fv_exp(b)),
        derivable(d, cons_ctx(x, sch_mono(t1), g), open_exp(b, 0, x), t2),
    ensures
        derivable(d, g, SExp::Abs(Box::new(b)), STyp::Arrow(Box::new(t1), Box::new(t2))),
{
    let p1 = choose|p: Deriv| valid(p, d, cons_ctx(x, sch_mono(t1), g), open_exp(b, 0, x), t2);
    let dv = Deriv::V_Abs { x, p1: Box::new(p1) };
    assert(valid(dv, d, g, SExp::Abs(Box::new(b)), STyp::Arrow(Box::new(t1), Box::new(t2))));
}

pub proof fn lemma_app(d: Denv, g: Ctx, e1: SExp, e2: SExp, t1: STyp, t: STyp)
    requires
        derivable(d, g, e1, STyp::Arrow(Box::new(t1), Box::new(t))),
        derivable(d, g, e2, t1),
    ensures
        derivable(d, g, SExp::App(Box::new(e1), Box::new(e2)), t),
{
    let p1 = choose|p: Deriv| valid(p, d, g, e1, STyp::Arrow(Box::new(t1), Box::new(t)));
    let p2 = choose|p: Deriv| valid(p, d, g, e2, t1);
    let dv = Deriv::V_App { t1, p1: Box::new(p1), p2: Box::new(p2) };
    assert(valid(dv, d, g, SExp::App(Box::new(e1), Box::new(e2)), t));
}

pub proof fn lemma_if(d: Denv, g: Ctx, e1: SExp, e2: SExp, e3: SExp, t: STyp)
    requires
        derivable(d, g, e1, STyp::Bool),
        derivable(d, g, e2, t),
        derivable(d, g, e3, t),
    ensures
        derivable(d, g, SExp::Ite(Box::new(e1), Box::new(e2), Box::new(e3)), t),
{
    let p1 = choose|p: Deriv| valid(p, d, g, e1, STyp::Bool);
    let p2 = choose|p: Deriv| valid(p, d, g, e2, t);
    let p3 = choose|p: Deriv| valid(p, d, g, e3, t);
    let dv = Deriv::V_If { p1: Box::new(p1), p2: Box::new(p2), p3: Box::new(p3) };
    assert(valid(dv, d, g, SExp::Ite(Box::new(e1), Box::new(e2), Box::new(e3)), t));
}

pub proof fn lemma_conv(d: Denv, g: Ctx, e: SExp, t0: STyp, t: STyp)
    requires
        derivable(d, g, e, t0),
        teq_d(d, t0, t),
    ensures
        derivable(d, g, e, t),
{
    let p1 = choose|p: Deriv| valid(p, d, g, e, t0);
    let dv = Deriv::V_Conv { t0, p1: Box::new(p1) };
    assert(valid(dv, d, g, e, t));
}

pub proof fn lemma_let_mono(d: Denv, g: Ctx, e1: SExp, e2: SExp, t1: STyp, t: STyp, x: Atom)
    requires
        derivable(d, g, e1, t1),
        fresh(x, g, fv_exp(e2)),
        derivable(d, cons_ctx(x, sch_mono(t1), g), open_exp(e2, 0, x), t),
    ensures
        derivable(d, g, SExp::Let(Box::new(e1), Box::new(e2)), t),
{
    let p1 = choose|p: Deriv| valid(p, d, g, e1, t1);
    let p2 = choose|p: Deriv| valid(p, d, cons_ctx(x, sch_mono(t1), g), open_exp(e2, 0, x), t);
    let dv = Deriv::V_LetMono { t1, x, p1: Box::new(p1), p2: Box::new(p2) };
    assert(valid(dv, d, g, SExp::Let(Box::new(e1), Box::new(e2)), t));
}

/// Reading a term through the binder stack changes neither whether it is a value to generalize
/// nor whether it is a function or a numeral.
pub proof fn lemma_gen_value_op(e: SExp, k: nat, sc: Seq<Atom>)
    ensures
        is_gen_value(op(e, k, sc)) == is_gen_value(e),
        let_open(op(e, k, sc)) == let_open(e),
    decreases e,
{
    match e {
        SExp::Rec(fs) => lemma_gen_fields_op(*fs, k, sc),
        SExp::Letrec(fs, b) => {
            lemma_gen_fields_op(*fs, k + 1, sc);
            lemma_gen_value_op(*b, k + 1, sc);
        },
        SExp::ToFloat(a) | SExp::Fold(a) | SExp::Unfold(a) | SExp::Con(_, _, a) => {
            lemma_gen_value_op(*a, k, sc)
        },
        SExp::Spread(a, _, b) => {
            lemma_gen_value_op(*a, k, sc);
            lemma_gen_value_op(*b, k, sc);
        },
        _ => {},
    }
}

pub proof fn lemma_gen_fields_op(fs: SFields, k: nat, sc: Seq<Atom>)
    ensures
        is_gen_fields(op_fields(fs, k, sc)) == is_gen_fields(fs),
    decreases fs,
{
    match fs {
        SFields::Nil => {},
        SFields::Cons(_, e, rest) | SFields::Meth(_, e, rest) => {
            lemma_gen_value_op(*e, k, sc);
            lemma_gen_fields_op(*rest, k, sc);
        },
    }
}

/// What a `let` keeps monomorphic adds exactly the pin's variables to the context's.
pub proof fn lemma_pin_ctx(tm: STyp, g: Ctx)
    ensures
        ftv_ctx(pin_ctx(tm, g)) == ftv_typ(tm).union(ftv_ctx(g)),
        frv_ctx(pin_ctx(tm, g)) == frv_typ(tm).union(frv_ctx(g)),
{
    let c = pin_ctx(tm, g);
    assert(c.drop_first() =~= g);
    assert(ftv_ctx(c) =~= ftv_typ(tm).union(ftv_ctx(g)));
    assert(frv_ctx(c) =~= frv_typ(tm).union(frv_ctx(g)));
}

pub proof fn lemma_let_gen(
    d: Denv,
    g: Ctx,
    e1: SExp,
    e2: SExp,
    t1: STyp,
    tm: STyp,
    t: STyp,
    vt: Set<Atom>,
    vr: Set<Atom>,
    ks: Seq<(Atom, Sort)>,
    rks: Seq<(Atom, (Sort, Seq<Label>))>,
    x: Atom,
)
    requires
        is_gen_value(e1),
        vt == ftv_typ(t1).difference(ftv_ctx(pin_ctx(tm, g))),
        vr == frv_typ(t1).difference(frv_ctx(pin_ctx(tm, g))),
        lit_pinned(e1, vt, ks),
        derivable(gen_env(d, vt, vr, ks, rks), g, e1, t1),
        fresh(x, g, fv_exp(e2)),
        derivable(d, cons_ctx(x, gen_sch(pin_ctx(tm, g), t1, ks, rks), g), open_exp(e2, 0, x), t),
    ensures
        derivable(d, g, SExp::Let(Box::new(e1), Box::new(e2)), t),
{
    let p1 = choose|p: Deriv| valid(p, gen_env(d, vt, vr, ks, rks), g, e1, t1);
    let p2 = choose|p: Deriv|
        valid(p, d, cons_ctx(x, gen_sch(pin_ctx(tm, g), t1, ks, rks), g), open_exp(e2, 0, x), t);
    let dv = Deriv::V_Let { t1, tm, vt, vr, ks, rks, x, p1: Box::new(p1), p2: Box::new(p2) };
    assert(valid(dv, d, g, SExp::Let(Box::new(e1), Box::new(e2)), t));
}

/// A binder's atom, new to the context, is new to the body read through the binder stack.
pub proof fn lemma_fresh_binder(b: SExp, k: nat, g: Ctx, sc: Seq<Atom>, hosts: Set<Atom>, x: Atom)
    requires
        closed(b, k + sc.len(), hosts),
        hosts.subset_of(dom(g)),
        forall|i: int| 0 <= i < sc.len() ==> dom(g).contains(#[trigger] sc[i]),
        !dom(g).contains(x),
    ensures
        fresh(x, g, fv_exp(op(b, k, sc))),
{
    broadcast use Seq::to_set_ensures;

    lemma_fv_op(b, k, sc, hosts);
    assert(!fv_exp(op(b, k, sc)).contains(x)) by {
        if fv_exp(op(b, k, sc)).contains(x) {
            assert(hosts.union(sc.to_set()).contains(x));
            if sc.contains(x) {
                let i = choose|i: int| 0 <= i < sc.len() && sc[i] == x;
                assert(dom(g).contains(sc[i]));
            }
        }
    }
}

pub proof fn lemma_var(d: Denv, g: Ctx, x: Atom, s: SScheme, cs: Seq<(Atom, STyp)>, cr: Seq<(Atom, SRow)>)
    requires
        uniq(g),
        binds(x, s, g),
        vinst(d, s, cs, cr),
    ensures
        derivable(d, g, SExp::Fvar(x), ap_typ(cs, cr, s.body)),
{
    let dv = Deriv::V_Var { s, cs, cr };
    assert(valid(dv, d, g, SExp::Fvar(x), ap_typ(cs, cr, s.body)));
}

/// The first entry of a lookup list that matches decides it.
pub proof fn lemma_lookup_skip<A>(l: Seq<(Atom, A)>, a: Atom, i: int)
    requires
        0 <= i <= l.len(),
        forall|j: int| 0 <= j < i ==> (#[trigger] l[j]).0 != a,
    ensures
        lookup(l, a) == lookup(l.skip(i), a),
    decreases i,
{
    if i > 0 {
        assert(l[0].0 != a);
        assert(lookup(l, a) == lookup(l.drop_first(), a));
        assert forall|j: int| 0 <= j < i - 1 implies (#[trigger] l.drop_first()[j]).0 != a by {
            assert(l.drop_first()[j] == l[j + 1]);
        }
        assert(l.drop_first() =~= l.skip(1));
        lemma_lookup_skip(l.drop_first(), a, i - 1);
        assert(l.drop_first().skip(i - 1) =~= l.skip(i));
    } else {
        assert(l.skip(0) =~= l);
    }
}

pub proof fn lemma_to_float(d: Denv, g: Ctx, e1: SExp, a: STyp)
    requires
        derivable(d, g, e1, a),
        sat(d, Sort::Literal, a),
    ensures
        derivable(d, g, SExp::ToFloat(Box::new(e1)), STyp::Float),
{
    let p1 = choose|p: Deriv| valid(p, d, g, e1, a);
    let dv = Deriv::V_ToFloat { a, p1: Box::new(p1) };
    assert(valid(dv, d, g, SExp::ToFloat(Box::new(e1)), STyp::Float));
}

pub proof fn lemma_bin(d: Denv, g: Ctx, e1: SExp, e2: SExp, o: Bop, a: STyp, b: STyp, t: STyp)
    requires
        derivable(d, g, e1, a),
        derivable(d, g, e2, b),
        bin_sig(d, o, a, b, t),
    ensures
        derivable(d, g, SExp::Bin(Box::new(e1), o, Box::new(e2)), t),
{
    let p1 = choose|p: Deriv| valid(p, d, g, e1, a);
    let p2 = choose|p: Deriv| valid(p, d, g, e2, b);
    let dv = Deriv::V_Bin { a, b, p1: Box::new(p1), p2: Box::new(p2) };
    assert(valid(dv, d, g, SExp::Bin(Box::new(e1), o, Box::new(e2)), t));
}

/// `vfield_typing D G fs R` has some derivation.
pub open spec fn derivable_fields(d: Denv, g: Ctx, fs: SFields, r: SRow) -> bool {
    exists|pf: FDeriv| valid_fields(pf, d, g, fs, r)
}

pub proof fn lemma_fields_nil(d: Denv, g: Ctx)
    requires
        uniq(g),
    ensures
        derivable_fields(d, g, SFields::Nil, SRow::Empty),
{
    assert(valid_fields(FDeriv::VF_nil, d, g, SFields::Nil, SRow::Empty));
}

pub proof fn lemma_fields_cons(d: Denv, g: Ctx, l: Label, e: SExp, rest: SFields, t: STyp, r: SRow)
    requires
        derivable(d, g, e, t),
        derivable_fields(d, g, rest, r),
    ensures
        derivable_fields(
            d,
            g,
            SFields::Cons(l, Box::new(e), Box::new(rest)),
            SRow::Ext(l, Box::new(t), Box::new(r)),
        ),
{
    let p1 = choose|p: Deriv| valid(p, d, g, e, t);
    let p2 = choose|p: FDeriv| valid_fields(p, d, g, rest, r);
    let pf = FDeriv::VF_cons { p1: Box::new(p1), p2: Box::new(p2) };
    assert(valid_fields(
        pf,
        d,
        g,
        SFields::Cons(l, Box::new(e), Box::new(rest)),
        SRow::Ext(l, Box::new(t), Box::new(r)),
    ));
}

pub proof fn lemma_fields_meth(d: Denv, g: Ctx, l: Label, e: SExp, rest: SFields, t: STyp, r: SRow)
    requires
        derivable(d, g, e, t),
        derivable_fields(d, g, rest, r),
    ensures
        derivable_fields(
            d,
            g,
            SFields::Meth(l, Box::new(e), Box::new(rest)),
            SRow::Ext(l, Box::new(t), Box::new(r)),
        ),
{
    let p1 = choose|p: Deriv| valid(p, d, g, e, t);
    let p2 = choose|p: FDeriv| valid_fields(p, d, g, rest, r);
    let pf = FDeriv::VF_meth { p1: Box::new(p1), p2: Box::new(p2) };
    assert(valid_fields(
        pf,
        d,
        g,
        SFields::Meth(l, Box::new(e), Box::new(rest)),
        SRow::Ext(l, Box::new(t), Box::new(r)),
    ));
}

pub proof fn lemma_op_abs(e: SExp, k: nat, sc: Seq<Atom>)
    ensures
        (op(e, k, sc) is Abs) == (e is Abs),
{
    match e {
        SExp::Bvar(_) => {},
        _ => {},
    }
}

/// Reading fields through the binder stack keeps what a record or a recursive group needs of them.
pub proof fn lemma_op_fields_shape(fs: SFields, k: nat, sc: Seq<Atom>)
    ensures
        no_meth(op_fields(fs, k, sc)) == no_meth(fs),
        fs_labels(op_fields(fs, k, sc)) == fs_labels(fs),
        fn_group(op_fields(fs, k, sc)) == fn_group(fs),
    decreases fs,
{
    match fs {
        SFields::Nil => {},
        SFields::Cons(_, e, rest) | SFields::Meth(_, e, rest) => {
            lemma_op_fields_shape(*rest, k, sc);
            lemma_op_abs(*e, k, sc);
        },
    }
}

pub proof fn lemma_fresh_binder_fields(
    fs: SFields,
    k: nat,
    g: Ctx,
    sc: Seq<Atom>,
    hosts: Set<Atom>,
    x: Atom,
)
    requires
        closed_fields(fs, k + sc.len(), hosts),
        hosts.subset_of(dom(g)),
        forall|i: int| 0 <= i < sc.len() ==> dom(g).contains(#[trigger] sc[i]),
        !dom(g).contains(x),
    ensures
        fresh(x, g, fv_fields(op_fields(fs, k, sc))),
{
    broadcast use Seq::to_set_ensures;

    lemma_fv_op_fields(fs, k, sc, hosts);
    assert(!fv_fields(op_fields(fs, k, sc)).contains(x)) by {
        if fv_fields(op_fields(fs, k, sc)).contains(x) {
            assert(hosts.union(sc.to_set()).contains(x));
            if sc.contains(x) {
                let i = choose|i: int| 0 <= i < sc.len() && sc[i] == x;
                assert(dom(g).contains(sc[i]));
            }
        }
    }
}

pub proof fn lemma_proj(d: Denv, g: Ctx, e1: SExp, l: Label, t: STyp, r: SRow)
    requires
        derivable(d, g, e1, STyp::Record(Box::new(SRow::Ext(l, Box::new(t), Box::new(r))))),
    ensures
        derivable(d, g, SExp::Proj(Box::new(e1), l), t),
{
    let p1 = choose|p: Deriv|
        valid(p, d, g, e1, STyp::Record(Box::new(SRow::Ext(l, Box::new(t), Box::new(r)))));
    let dv = Deriv::V_Proj { r, p1: Box::new(p1) };
    assert(valid(dv, d, g, SExp::Proj(Box::new(e1), l), t));
}

pub proof fn lemma_spread(
    d: Denv,
    g: Ctx,
    e1: SExp,
    l: Label,
    e2: SExp,
    pp: STyp,
    t: STyp,
    rr: SRow,
)
    requires
        derivable(
            d,
            g,
            e1,
            STyp::Record(Box::new(SRow::Maybe(l, Box::new(pp), Box::new(t), Box::new(rr)))),
        ),
        derivable(d, g, e2, t),
    ensures
        derivable(
            d,
            g,
            SExp::Spread(Box::new(e1), l, Box::new(e2)),
            STyp::Record(Box::new(SRow::Ext(l, Box::new(t), Box::new(rr)))),
        ),
{
    let p1 = choose|p: Deriv|
        valid(
            p,
            d,
            g,
            e1,
            STyp::Record(Box::new(SRow::Maybe(l, Box::new(pp), Box::new(t), Box::new(rr)))),
        );
    let p2 = choose|p: Deriv| valid(p, d, g, e2, t);
    let dv = Deriv::V_Spread { pp, p1: Box::new(p1), p2: Box::new(p2) };
    assert(valid(
        dv,
        d,
        g,
        SExp::Spread(Box::new(e1), l, Box::new(e2)),
        STyp::Record(Box::new(SRow::Ext(l, Box::new(t), Box::new(rr)))),
    ));
}

pub proof fn lemma_spread_l(d: Denv, g: Ctx, e1: SExp, l: Label, e2: SExp, r: SRow, v: STyp)
    requires
        derivable(d, g, e1, STyp::Record(Box::new(r))),
        rlacks_d(d, l, r),
        derivable(d, g, e2, v),
    ensures
        derivable(
            d,
            g,
            SExp::Spread(Box::new(e1), l, Box::new(e2)),
            STyp::Record(Box::new(SRow::Ext(l, Box::new(v), Box::new(r)))),
        ),
{
    let p1 = choose|p: Deriv| valid(p, d, g, e1, STyp::Record(Box::new(r)));
    let p2 = choose|p: Deriv| valid(p, d, g, e2, v);
    let dv = Deriv::V_SpreadL { p1: Box::new(p1), p2: Box::new(p2) };
    assert(valid(
        dv,
        d,
        g,
        SExp::Spread(Box::new(e1), l, Box::new(e2)),
        STyp::Record(Box::new(SRow::Ext(l, Box::new(v), Box::new(r)))),
    ));
}

pub proof fn lemma_restrict(d: Denv, g: Ctx, e1: SExp, l: Label, r0: SRow, t: STyp, r: SRow)
    requires
        derivable(d, g, e1, STyp::Record(Box::new(r0))),
        rm(l, r0, t, r),
    ensures
        derivable(d, g, SExp::Restrict(Box::new(e1), l), STyp::Record(Box::new(r))),
{
    let p1 = choose|p: Deriv| valid(p, d, g, e1, STyp::Record(Box::new(r0)));
    let dv = Deriv::V_Restrict { r0, t, p1: Box::new(p1) };
    assert(valid(dv, d, g, SExp::Restrict(Box::new(e1), l), STyp::Record(Box::new(r))));
}

pub proof fn lemma_record(d: Denv, g: Ctx, fs: SFields, r: SRow)
    requires
        derivable_fields(d, g, fs, r),
        no_meth(fs),
        fs_labels(fs).no_duplicates(),
    ensures
        derivable(d, g, SExp::Rec(Box::new(fs)), STyp::Record(Box::new(r))),
{
    let pf = choose|p: FDeriv| valid_fields(p, d, g, fs, r);
    let dv = Deriv::V_Record { pf: Box::new(pf) };
    assert(valid(dv, d, g, SExp::Rec(Box::new(fs)), STyp::Record(Box::new(r))));
}

/// Reading fields through the binder stack keeps which are methods, so the receiver check
/// reads the same.
pub proof fn lemma_meths_op(rs: SRow, fs: SFields, k: nat, sc: Seq<Atom>, r: SRow)
    ensures
        meths_shared(rs, op_fields(fs, k, sc), r) == meths_shared(rs, fs, r),
    decreases fs,
{
    match fs {
        SFields::Nil => {},
        SFields::Cons(_, _, rest) | SFields::Meth(_, _, rest) => {
            if let SRow::Ext(_, _, r2) = r {
                lemma_meths_op(rs, *rest, k, sc, *r2);
            }
        },
    }
}

pub proof fn lemma_obj(d: Denv, g: Ctx, fs: SFields, r: SRow, rt: SRow)
    requires
        derivable_fields(d, g, fs, r),
        meths_shared(row_tail_with(r, rt), fs, r),
        fs_labels(fs).no_duplicates(),
    ensures
        derivable(d, g, SExp::Rec(Box::new(fs)), STyp::Record(Box::new(r))),
{
    let pf = choose|p: FDeriv| valid_fields(p, d, g, fs, r);
    let dv = Deriv::V_Obj { rt, pf: Box::new(pf) };
    assert(valid(dv, d, g, SExp::Rec(Box::new(fs)), STyp::Record(Box::new(r))));
}

pub proof fn lemma_fold(d: Denv, g: Ctx, e1: SExp, b: STyp)
    requires
        lct(0, STyp::Mu(Box::new(b))),
        guarded(b),
        derivable(d, g, e1, open_typ(0, STyp::Mu(Box::new(b)), b)),
    ensures
        derivable(d, g, SExp::Fold(Box::new(e1)), STyp::Mu(Box::new(b))),
{
    let p1 = choose|p: Deriv| valid(p, d, g, e1, open_typ(0, STyp::Mu(Box::new(b)), b));
    let dv = Deriv::V_Fold { p1: Box::new(p1) };
    assert(valid(dv, d, g, SExp::Fold(Box::new(e1)), STyp::Mu(Box::new(b))));
}

pub proof fn lemma_unfold(d: Denv, g: Ctx, e1: SExp, b: STyp)
    requires
        lct(0, STyp::Mu(Box::new(b))),
        guarded(b),
        derivable(d, g, e1, STyp::Mu(Box::new(b))),
    ensures
        derivable(d, g, SExp::Unfold(Box::new(e1)), open_typ(0, STyp::Mu(Box::new(b)), b)),
{
    let p1 = choose|p: Deriv| valid(p, d, g, e1, STyp::Mu(Box::new(b)));
    let dv = Deriv::V_Unfold { b, p1: Box::new(p1) };
    assert(valid(
        dv,
        d,
        g,
        SExp::Unfold(Box::new(e1)),
        open_typ(0, STyp::Mu(Box::new(b)), b),
    ));
}

pub proof fn lemma_letrec(
    d: Denv,
    g: Ctx,
    fs: SFields,
    e2: SExp,
    t: STyp,
    r: SRow,
    vt: Set<Atom>,
    vr: Set<Atom>,
    ks: Seq<(Atom, Sort)>,
    rks: Seq<(Atom, (Sort, Seq<Label>))>,
    p: Atom,
    q: Atom,
)
    requires
        fn_group(fs),
        vt == ftv_typ(STyp::Record(Box::new(r))).difference(ftv_ctx(g)),
        vr == frv_typ(STyp::Record(Box::new(r))).difference(frv_ctx(g)),
        fresh(p, g, fv_fields(fs)),
        derivable_fields(
            gen_env(d, vt, vr, ks, rks),
            cons_ctx(p, sch_mono(STyp::Record(Box::new(r))), g),
            open_fields(fs, 0, p),
            r,
        ),
        fresh(q, g, fv_exp(e2)),
        derivable(
            d,
            cons_ctx(q, gen_sch(g, STyp::Record(Box::new(r)), ks, rks), g),
            open_exp(e2, 0, q),
            t,
        ),
    ensures
        derivable(d, g, SExp::Letrec(Box::new(fs), Box::new(e2)), t),
{
    let rec = STyp::Record(Box::new(r));
    let pf = choose|pf: FDeriv|
        valid_fields(
            pf,
            gen_env(d, vt, vr, ks, rks),
            cons_ctx(p, sch_mono(rec), g),
            open_fields(fs, 0, p),
            r,
        );
    let p2 = choose|p2: Deriv|
        valid(p2, d, cons_ctx(q, gen_sch(g, rec, ks, rks), g), open_exp(e2, 0, q), t);
    let dv = Deriv::V_Letrec { r, vt, vr, ks, rks, p, q, pf: Box::new(pf), p2: Box::new(p2) };
    assert(valid(dv, d, g, SExp::Letrec(Box::new(fs), Box::new(e2)), t));
}

/// `varms D G w Ts T ars` has some derivation.
pub open spec fn derivable_arms(
    d: Denv,
    g: Ctx,
    w: SGdecl,
    ts: Seq<STyp>,
    t: STyp,
    ars: SArms,
) -> bool {
    exists|pa: ADeriv| valid_arms(pa, d, g, w, ts, t, ars)
}

pub proof fn lemma_arms_nil(d: Denv, g: Ctx, w: SGdecl, ts: Seq<STyp>, t: STyp)
    ensures
        derivable_arms(d, g, w, ts, t, SArms::Nil),
{
    assert(valid_arms(ADeriv::VA_nil, d, g, w, ts, t, SArms::Nil));
}

pub proof fn lemma_arms_else(d: Denv, g: Ctx, w: SGdecl, ts: Seq<STyp>, t: STyp, e: SExp)
    requires
        derivable(d, g, e, t),
    ensures
        derivable_arms(d, g, w, ts, t, SArms::Else(Box::new(e))),
{
    let p1 = choose|p: Deriv| valid(p, d, g, e, t);
    let pa = ADeriv::VA_else { p1: Box::new(p1) };
    assert(valid_arms(pa, d, g, w, ts, t, SArms::Else(Box::new(e))));
}

pub proof fn lemma_arms_cons(
    d: Denv,
    g: Ctx,
    w: SGdecl,
    ts: Seq<STyp>,
    t: STyp,
    tg: nat,
    e: SExp,
    rest: SArms,
    x: Atom,
)
    requires
        fresh(x, g, fv_exp(e)),
        derivable(d, cons_ctx(x, sch_mono(tag_payload(w, ts, tg)), g), open_exp(e, 0, x), t),
        derivable_arms(d, g, w, ts, t, rest),
    ensures
        derivable_arms(d, g, w, ts, t, SArms::Cons(tg, Box::new(e), Box::new(rest))),
{
    let p1 = choose|p: Deriv|
        valid(p, d, cons_ctx(x, sch_mono(tag_payload(w, ts, tg)), g), open_exp(e, 0, x), t);
    let p2 = choose|p: ADeriv| valid_arms(p, d, g, w, ts, t, rest);
    let pa = ADeriv::VA_cons { x, p1: Box::new(p1), p2: Box::new(p2) };
    assert(valid_arms(pa, d, g, w, ts, t, SArms::Cons(tg, Box::new(e), Box::new(rest))));
}

pub proof fn lemma_con(d: Denv, g: Ctx, w: SGdecl, tg: nat, e1: SExp, ts: Seq<STyp>)
    requires
        tg < w.tags.len(),
        derivable(d, g, e1, tag_payload(w, ts, tg)),
    ensures
        derivable(d, g, SExp::Con(w, tg, Box::new(e1)), STyp::Grp(w, Box::new(spine(ts)))),
{
    let p1 = choose|p: Deriv| valid(p, d, g, e1, tag_payload(w, ts, tg));
    let dv = Deriv::V_Con { ts, p1: Box::new(p1) };
    assert(valid(dv, d, g, SExp::Con(w, tg, Box::new(e1)), STyp::Grp(w, Box::new(spine(ts)))));
}

pub proof fn lemma_match(
    d: Denv,
    g: Ctx,
    w: SGdecl,
    e1: SExp,
    ars: SArms,
    ts: Seq<STyp>,
    t: STyp,
)
    requires
        derivable(d, g, e1, STyp::Grp(w, Box::new(spine(ts)))),
        arms_wf(w, ars),
        derivable_arms(d, g, w, ts, t, ars),
    ensures
        derivable(d, g, SExp::Match(w, Box::new(e1), Box::new(ars)), t),
{
    let p1 = choose|p: Deriv| valid(p, d, g, e1, STyp::Grp(w, Box::new(spine(ts))));
    let pa = choose|p: ADeriv| valid_arms(p, d, g, w, ts, t, ars);
    let dv = Deriv::V_Match { ts, p1: Box::new(p1), pa: Box::new(pa) };
    assert(valid(dv, d, g, SExp::Match(w, Box::new(e1), Box::new(ars)), t));
}

/// Reading arms through the binder stack keeps which tags they name and whether they end in an else.
pub proof fn lemma_op_arms_shape(ars: SArms, k: nat, sc: Seq<Atom>)
    ensures
        arms_idx(op_arms(ars, k, sc)) == arms_idx(ars),
        arms_has_else(op_arms(ars, k, sc)) == arms_has_else(ars),
    decreases ars,
{
    match ars {
        SArms::Cons(_, _, rest) => lemma_op_arms_shape(*rest, k, sc),
        _ => {},
    }
}

/// The context of the first `n` host names, in the order the checker pushes them.
pub open spec fn host_ctx(h: Seq<(u32, STyp)>, n: nat) -> Ctx
    decreases n,
{
    if n == 0 || n > h.len() {
        Seq::empty()
    } else {
        cons_ctx(h[n - 1].0 as nat, sch_mono(h[n - 1].1), host_ctx(h, (n - 1) as nat))
    }
}

/// `vtyping D G e T` has some derivation.
pub open spec fn derivable(d: Denv, g: Ctx, e: SExp, t: STyp) -> bool {
    exists|dv: Deriv| valid(dv, d, g, e, t)
}

} // verus!
