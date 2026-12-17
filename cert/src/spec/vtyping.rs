//! The relation `valid` and the derivations it judges, with two worked examples.

use super::*;
use vstd::prelude::*;
use vstd::seq_lib::*;

verus! {

// ---------------------------------------------------------------------------------------------
// The relation
// ---------------------------------------------------------------------------------------------

/// A derivation of `vtyping`: one variant per constructor, with the variables the conclusion
/// does not fix as fields.
#[allow(non_camel_case_types)]
pub enum Deriv {
    V_Var { s: SScheme, cs: Seq<(Atom, STyp)>, cr: Seq<(Atom, SRow)> },
    V_Num,
    V_Dec,
    V_True,
    V_False,
    V_Abs { x: Atom, p1: Box<Deriv> },
    V_App { t1: STyp, p1: Box<Deriv>, p2: Box<Deriv> },
    V_Let {
        t1: STyp,
        tm: STyp,
        vt: Set<Atom>,
        vr: Set<Atom>,
        ks: Seq<(Atom, Sort)>,
        rks: Seq<(Atom, (Sort, Seq<Label>))>,
        x: Atom,
        p1: Box<Deriv>,
        p2: Box<Deriv>,
    },
    V_LetMono { t1: STyp, x: Atom, p1: Box<Deriv>, p2: Box<Deriv> },
    V_Letrec {
        r: SRow,
        vt: Set<Atom>,
        vr: Set<Atom>,
        ks: Seq<(Atom, Sort)>,
        rks: Seq<(Atom, (Sort, Seq<Label>))>,
        p: Atom,
        q: Atom,
        pf: Box<FDeriv>,
        p2: Box<Deriv>,
    },
    V_Record { pf: Box<FDeriv> },
    V_Obj { rt: SRow, pf: Box<FDeriv> },
    V_Proj { r: SRow, p1: Box<Deriv> },
    V_Conv { t0: STyp, p1: Box<Deriv> },
    V_Unit,
    V_Str,
    V_If { p1: Box<Deriv>, p2: Box<Deriv>, p3: Box<Deriv> },
    V_ToFloat { a: STyp, p1: Box<Deriv> },
    V_Bin { a: STyp, b: STyp, p1: Box<Deriv>, p2: Box<Deriv> },
    V_Spread { pp: STyp, p1: Box<Deriv>, p2: Box<Deriv> },
    V_SpreadL { p1: Box<Deriv>, p2: Box<Deriv> },
    V_Restrict { r0: SRow, t: STyp, p1: Box<Deriv> },
    V_Fold { p1: Box<Deriv> },
    V_Unfold { b: STyp, p1: Box<Deriv> },
    V_Con { ts: Seq<STyp>, p1: Box<Deriv> },
    V_Match { ts: Seq<STyp>, p1: Box<Deriv>, pa: Box<ADeriv> },
}

/// A derivation of `vfield_typing`.
#[allow(non_camel_case_types)]
pub enum FDeriv {
    VF_nil,
    VF_cons { p1: Box<Deriv>, p2: Box<FDeriv> },
    VF_meth { p1: Box<Deriv>, p2: Box<FDeriv> },
}

/// A derivation of `varms`.
#[allow(non_camel_case_types)]
pub enum ADeriv {
    VA_nil,
    VA_else { p1: Box<Deriv> },
    VA_cons { x: Atom, p1: Box<Deriv>, p2: Box<ADeriv> },
}

/// `x notin dom G union fv`.
pub open spec fn fresh(x: Atom, g: Ctx, fv: Set<Atom>) -> bool {
    !dom(g).contains(x) && !fv.contains(x)
}

/// `vtyping D G e T` has the derivation `dv`.
pub open spec fn valid(dv: Deriv, d: Denv, g: Ctx, e: SExp, t: STyp) -> bool
    decreases dv,
{
    match dv {
        Deriv::V_Var { s, cs, cr } => match e {
            SExp::Fvar(x) => uniq(g) && binds(x, s, g) && vinst(d, s, cs, cr) && t == ap_typ(
                cs,
                cr,
                s.body,
            ),
            _ => false,
        },
        Deriv::V_Num => (e is Num) && uniq(g) && sat(d, Sort::Literal, t),
        Deriv::V_Dec => (e is Dec) && uniq(g) && t == STyp::Float,
        Deriv::V_True => e == SExp::True && uniq(g) && t == STyp::Bool,
        Deriv::V_False => e == SExp::False && uniq(g) && t == STyp::Bool,
        Deriv::V_Abs { x, p1 } => match (e, t) {
            (SExp::Abs(b), STyp::Arrow(t1, t2)) => fresh(x, g, fv_exp(*b)) && valid(
                *p1,
                d,
                cons_ctx(x, sch_mono(*t1), g),
                open_exp(*b, 0, x),
                *t2,
            ),
            _ => false,
        },
        Deriv::V_App { t1, p1, p2 } => match e {
            SExp::App(e1, e2) => valid(*p1, d, g, *e1, STyp::Arrow(Box::new(t1), Box::new(t)))
                && valid(*p2, d, g, *e2, t1),
            _ => false,
        },
        Deriv::V_Let { t1, tm, vt, vr, ks, rks, x, p1, p2 } => match e {
            SExp::Let(e1, e2) => is_gen_value(*e1) && vt == ftv_typ(t1).difference(
                ftv_ctx(pin_ctx(tm, g)),
            ) && vr == frv_typ(t1).difference(frv_ctx(pin_ctx(tm, g))) && lit_pinned(*e1, vt, ks)
                && valid(*p1, gen_env(d, vt, vr, ks, rks), g, *e1, t1) && fresh(x, g, fv_exp(*e2))
                && valid(
                *p2,
                d,
                cons_ctx(x, gen_sch(pin_ctx(tm, g), t1, ks, rks), g),
                open_exp(*e2, 0, x),
                t,
            ),
            _ => false,
        },
        Deriv::V_LetMono { t1, x, p1, p2 } => match e {
            SExp::Let(e1, e2) => valid(*p1, d, g, *e1, t1) && fresh(x, g, fv_exp(*e2)) && valid(
                *p2,
                d,
                cons_ctx(x, sch_mono(t1), g),
                open_exp(*e2, 0, x),
                t,
            ),
            _ => false,
        },
        Deriv::V_Letrec { r, vt, vr, ks, rks, p, q, pf, p2 } => match e {
            SExp::Letrec(fs, e2) => {
                let rec = STyp::Record(Box::new(r));
                &&& fn_group(*fs)
                &&& vt == ftv_typ(rec).difference(ftv_ctx(g))
                &&& vr == frv_typ(rec).difference(frv_ctx(g))
                &&& fresh(p, g, fv_fields(*fs))
                &&& valid_fields(
                    *pf,
                    gen_env(d, vt, vr, ks, rks),
                    cons_ctx(p, sch_mono(rec), g),
                    open_fields(*fs, 0, p),
                    r,
                )
                &&& fresh(q, g, fv_exp(*e2))
                &&& valid(*p2, d, cons_ctx(q, gen_sch(g, rec, ks, rks), g), open_exp(*e2, 0, q), t)
            },
            _ => false,
        },
        Deriv::V_Record { pf } => match (e, t) {
            (SExp::Rec(fs), STyp::Record(r)) => valid_fields(*pf, d, g, *fs, *r) && no_meth(*fs)
                && fs_labels(*fs).no_duplicates(),
            _ => false,
        },
        Deriv::V_Obj { rt, pf } => match (e, t) {
            (SExp::Rec(fs), STyp::Record(r)) => valid_fields(*pf, d, g, *fs, *r) && meths_shared(
                row_tail_with(*r, rt),
                *fs,
                *r,
            ) && fs_labels(*fs).no_duplicates(),
            _ => false,
        },
        Deriv::V_Proj { r, p1 } => match e {
            SExp::Proj(e1, l) => valid(
                *p1,
                d,
                g,
                *e1,
                STyp::Record(Box::new(SRow::Ext(l, Box::new(t), Box::new(r)))),
            ),
            _ => false,
        },
        Deriv::V_Conv { t0, p1 } => valid(*p1, d, g, e, t0) && teq_d(d, t0, t),
        Deriv::V_Unit => e == SExp::Unit && uniq(g) && t == STyp::Unit,
        Deriv::V_Str => (e is Str) && uniq(g) && t == STyp::String,
        Deriv::V_If { p1, p2, p3 } => match e {
            SExp::Ite(e1, e2, e3) => valid(*p1, d, g, *e1, STyp::Bool) && valid(*p2, d, g, *e2, t)
                && valid(*p3, d, g, *e3, t),
            _ => false,
        },
        Deriv::V_ToFloat { a, p1 } => match e {
            SExp::ToFloat(e1) => valid(*p1, d, g, *e1, a) && sat(d, Sort::Literal, a) && t
                == STyp::Float,
            _ => false,
        },
        Deriv::V_Bin { a, b, p1, p2 } => match e {
            SExp::Bin(e1, o, e2) => valid(*p1, d, g, *e1, a) && valid(*p2, d, g, *e2, b)
                && bin_sig(d, o, a, b, t),
            _ => false,
        },
        Deriv::V_Spread { pp, p1, p2 } => match (e, t) {
            (SExp::Spread(e1, l, e2), STyp::Record(r)) => match *r {
                SRow::Ext(l2, tt, rr) => l == l2 && valid(
                    *p1,
                    d,
                    g,
                    *e1,
                    STyp::Record(Box::new(SRow::Maybe(l, Box::new(pp), tt, rr))),
                ) && valid(*p2, d, g, *e2, *tt),
                _ => false,
            },
            _ => false,
        },
        Deriv::V_SpreadL { p1, p2 } => match (e, t) {
            (SExp::Spread(e1, l, e2), STyp::Record(r)) => match *r {
                SRow::Ext(l2, tt, rr) => l == l2 && valid(*p1, d, g, *e1, STyp::Record(rr))
                    && rlacks_d(d, l, *rr) && valid(*p2, d, g, *e2, *tt),
                _ => false,
            },
            _ => false,
        },
        Deriv::V_Restrict { r0, t: tt, p1 } => match (e, t) {
            (SExp::Restrict(e1, l), STyp::Record(r)) => valid(
                *p1,
                d,
                g,
                *e1,
                STyp::Record(Box::new(r0)),
            ) && rm(l, r0, tt, *r),
            _ => false,
        },
        Deriv::V_Fold { p1 } => match (e, t) {
            (SExp::Fold(e1), STyp::Mu(b)) => lct(0, t) && guarded(*b) && valid(
                *p1,
                d,
                g,
                *e1,
                open_typ(0, t, *b),
            ),
            _ => false,
        },
        Deriv::V_Unfold { b, p1 } => match e {
            SExp::Unfold(e1) => lct(0, STyp::Mu(Box::new(b))) && guarded(b) && valid(
                *p1,
                d,
                g,
                *e1,
                STyp::Mu(Box::new(b)),
            ) && t == open_typ(0, STyp::Mu(Box::new(b)), b),
            _ => false,
        },
        Deriv::V_Con { ts, p1 } => match e {
            SExp::Con(w, tg, e1) => tg < w.tags.len() && valid(
                *p1,
                d,
                g,
                *e1,
                tag_payload(w, ts, tg),
            ) && t == STyp::Grp(w, Box::new(spine(ts))),
            _ => false,
        },
        Deriv::V_Match { ts, p1, pa } => match e {
            SExp::Match(w, e1, ars) => valid(*p1, d, g, *e1, STyp::Grp(w, Box::new(spine(ts))))
                && arms_wf(w, *ars) && valid_arms(*pa, d, g, w, ts, t, *ars),
            _ => false,
        },
    }
}

/// `vfield_typing D G fs R` has the derivation `dv`.
pub open spec fn valid_fields(dv: FDeriv, d: Denv, g: Ctx, fs: SFields, r: SRow) -> bool
    decreases dv,
{
    match dv {
        FDeriv::VF_nil => uniq(g) && fs == SFields::Nil && r == SRow::Empty,
        FDeriv::VF_cons { p1, p2 } => match (fs, r) {
            (SFields::Cons(l, e, rest), SRow::Ext(l2, t, rr)) => l == l2 && valid(
                *p1,
                d,
                g,
                *e,
                *t,
            ) && valid_fields(*p2, d, g, *rest, *rr),
            _ => false,
        },
        FDeriv::VF_meth { p1, p2 } => match (fs, r) {
            (SFields::Meth(l, e, rest), SRow::Ext(l2, t, rr)) => l == l2 && valid(
                *p1,
                d,
                g,
                *e,
                *t,
            ) && valid_fields(*p2, d, g, *rest, *rr),
            _ => false,
        },
    }
}

/// `varms D G w Ts T ars` has the derivation `dv`: each payload binder opened at its own atom.
pub open spec fn valid_arms(
    dv: ADeriv,
    d: Denv,
    g: Ctx,
    w: SGdecl,
    ts: Seq<STyp>,
    t: STyp,
    ars: SArms,
) -> bool
    decreases dv,
{
    match dv {
        ADeriv::VA_nil => ars == SArms::Nil,
        ADeriv::VA_else { p1 } => match ars {
            SArms::Else(e) => valid(*p1, d, g, *e, t),
            _ => false,
        },
        ADeriv::VA_cons { x, p1, p2 } => match ars {
            SArms::Cons(tg, e, rest) => fresh(x, g, fv_exp(*e)) && valid(
                *p1,
                d,
                cons_ctx(x, sch_mono(tag_payload(w, ts, tg)), g),
                open_exp(*e, 0, x),
                t,
            ) && valid_arms(*p2, d, g, w, ts, t, *rest),
            _ => false,
        },
    }
}

// ---------------------------------------------------------------------------------------------
// Sanity: `valid` accepts what `vtyping` derives and refuses what it does not
// ---------------------------------------------------------------------------------------------

proof fn example_unit() {
    reveal_with_fuel(valid, 2);
    assert(valid(Deriv::V_Unit, d_any(), Seq::empty(), SExp::Unit, STyp::Unit));
    assert(!valid(Deriv::V_Unit, d_any(), Seq::empty(), SExp::True, STyp::Unit));
    assert(!valid(Deriv::V_True, d_any(), Seq::empty(), SExp::True, STyp::Unit));
}

/// `(program(x) do x done)(())`: the binder opens at the atom 0, and the body's `V_Var` reads it.
proof fn example_identity_applied() {
    reveal_with_fuel(valid, 4);
    let g: Ctx = Seq::empty();
    let id = SExp::Abs(Box::new(SExp::Bvar(0)));
    let e = SExp::App(Box::new(id), Box::new(SExp::Unit));
    let var = Deriv::V_Var { s: sch_mono(STyp::Unit), cs: Seq::empty(), cr: Seq::empty() };
    let abs = Deriv::V_Abs { x: 0, p1: Box::new(var) };
    let dv = Deriv::V_App { t1: STyp::Unit, p1: Box::new(abs), p2: Box::new(Deriv::V_Unit) };
    let g1 = cons_ctx(0, sch_mono(STyp::Unit), g);
    assert(g1[0] == (0nat, sch_mono(STyp::Unit)));
    assert(binds(0, sch_mono(STyp::Unit), g1));
    assert(vinst(d_any(), sch_mono(STyp::Unit), Seq::empty(), Seq::empty()));
    assert(valid(dv, d_any(), g, e, STyp::Unit));
}

} // verus!
