//! The specification twins of the calculus's types, rows and terms, and the operations that rewrite them:
//! substitution, opening, local closure, guardedness and free variables.

use super::*;
use vstd::prelude::*;
use vstd::seq_lib::*;

verus! {

pub type Atom = nat;

pub type Label = nat;

/// `gdecl`: a group's name, then the slot codes of each tag.
pub struct SGdecl {
    pub name: nat,
    pub tags: Seq<Seq<nat>>,
}

pub enum STyp {
    Int,
    Float,
    Bool,
    Unit,
    String,
    Arrow(Box<STyp>, Box<STyp>),
    Record(Box<SRow>),
    Var(Atom),
    Bvar(nat),
    Mu(Box<STyp>),
    Grp(SGdecl, Box<STyp>),
}

pub enum SRow {
    Empty,
    Var(Atom),
    Ext(Label, Box<STyp>, Box<SRow>),
    Maybe(Label, Box<STyp>, Box<STyp>, Box<SRow>),
}

pub enum Bop {
    Add,
    Sub,
    Mul,
    Div,
    FDiv,
    Rem,
    Lt,
    Lte,
    Gt,
    Gte,
    Eq,
    Ne,
}

pub enum SExp {
    Bvar(nat),
    Fvar(Atom),
    Num(int),
    Dec(nat),
    True,
    False,
    Unit,
    Str(Seq<nat>),
    Abs(Box<SExp>),
    App(Box<SExp>, Box<SExp>),
    Let(Box<SExp>, Box<SExp>),
    Letrec(Box<SFields>, Box<SExp>),
    Rec(Box<SFields>),
    Proj(Box<SExp>, Label),
    Ite(Box<SExp>, Box<SExp>, Box<SExp>),
    Bin(Box<SExp>, Bop, Box<SExp>),
    ToFloat(Box<SExp>),
    Con(SGdecl, nat, Box<SExp>),
    Match(SGdecl, Box<SExp>, Box<SArms>),
    Spread(Box<SExp>, Label, Box<SExp>),
    Restrict(Box<SExp>, Label),
    Fold(Box<SExp>),
    Unfold(Box<SExp>),
}

/// The record spine: a plain field or a method field.
pub enum SFields {
    Nil,
    Cons(Label, Box<SExp>, Box<SFields>),
    Meth(Label, Box<SExp>, Box<SFields>),
}

/// The arms of a match, ending in nothing or in an else.
pub enum SArms {
    Nil,
    Else(Box<SExp>),
    Cons(nat, Box<SExp>, Box<SArms>),
}

// ---------------------------------------------------------------------------------------------
// Types and rows
// ---------------------------------------------------------------------------------------------

pub open spec fn is_unit(t: STyp) -> bool {
    t == STyp::Unit
}

pub open spec fn is_abs(t: STyp) -> bool {
    t == STyp::Bool
}

pub open spec fn tsub_of(cs: Seq<(Atom, STyp)>, a: Atom) -> STyp {
    match lookup(cs, a) {
        Some(t) => t,
        None => STyp::Var(a),
    }
}

pub open spec fn rsub_of(cr: Seq<(Atom, SRow)>, r: Atom) -> SRow {
    match lookup(cr, r) {
        Some(row) => row,
        None => SRow::Var(r),
    }
}

/// `ap_typ (tsub_of cs) (rsub_of cr)`.
pub open spec fn ap_typ(cs: Seq<(Atom, STyp)>, cr: Seq<(Atom, SRow)>, t: STyp) -> STyp
    decreases t,
{
    match t {
        STyp::Arrow(a, b) => STyp::Arrow(Box::new(ap_typ(cs, cr, *a)), Box::new(ap_typ(cs, cr, *b))),
        STyp::Record(r) => STyp::Record(Box::new(ap_row(cs, cr, *r))),
        STyp::Var(a) => tsub_of(cs, a),
        STyp::Mu(b) => STyp::Mu(Box::new(ap_typ(cs, cr, *b))),
        STyp::Grp(w, a) => STyp::Grp(w, Box::new(ap_typ(cs, cr, *a))),
        _ => t,
    }
}

pub open spec fn ap_row(cs: Seq<(Atom, STyp)>, cr: Seq<(Atom, SRow)>, r: SRow) -> SRow
    decreases r,
{
    match r {
        SRow::Empty => SRow::Empty,
        SRow::Var(s) => rsub_of(cr, s),
        SRow::Ext(l, t, rest) => SRow::Ext(
            l,
            Box::new(ap_typ(cs, cr, *t)),
            Box::new(ap_row(cs, cr, *rest)),
        ),
        SRow::Maybe(l, p, t, rest) => SRow::Maybe(
            l,
            Box::new(ap_typ(cs, cr, *p)),
            Box::new(ap_typ(cs, cr, *t)),
            Box::new(ap_row(cs, cr, *rest)),
        ),
    }
}

/// `open_typ k u t`: puts `u` for the index `k` and lowers the indices above it.
pub open spec fn open_typ(k: nat, u: STyp, t: STyp) -> STyp
    decreases t,
{
    match t {
        STyp::Arrow(a, b) => STyp::Arrow(Box::new(open_typ(k, u, *a)), Box::new(open_typ(k, u, *b))),
        STyp::Record(r) => STyp::Record(Box::new(open_row(k, u, *r))),
        STyp::Bvar(n) => if n < k {
            t
        } else if n == k {
            u
        } else {
            STyp::Bvar((n - 1) as nat)
        },
        STyp::Mu(b) => STyp::Mu(Box::new(open_typ(k + 1, u, *b))),
        STyp::Grp(w, a) => STyp::Grp(w, Box::new(open_typ(k, u, *a))),
        _ => t,
    }
}

pub open spec fn open_row(k: nat, u: STyp, r: SRow) -> SRow
    decreases r,
{
    match r {
        SRow::Ext(l, t, rest) => SRow::Ext(
            l,
            Box::new(open_typ(k, u, *t)),
            Box::new(open_row(k, u, *rest)),
        ),
        SRow::Maybe(l, p, t, rest) => SRow::Maybe(
            l,
            Box::new(open_typ(k, u, *p)),
            Box::new(open_typ(k, u, *t)),
            Box::new(open_row(k, u, *rest)),
        ),
        _ => r,
    }
}

/// `lct`: every index of `t` is bound by one of `k` enclosing mus.
pub open spec fn lct(k: nat, t: STyp) -> bool
    decreases t,
{
    match t {
        STyp::Arrow(a, b) => lct(k, *a) && lct(k, *b),
        STyp::Record(r) => lcr(k, *r),
        STyp::Bvar(n) => n < k,
        STyp::Mu(b) => lct(k + 1, *b),
        STyp::Grp(_, a) => lct(k, *a),
        _ => true,
    }
}

pub open spec fn lcr(k: nat, r: SRow) -> bool
    decreases r,
{
    match r {
        SRow::Ext(_, t, rest) => lct(k, *t) && lcr(k, *rest),
        SRow::Maybe(_, p, t, rest) => lct(k, *p) && lct(k, *t) && lcr(k, *rest),
        _ => true,
    }
}

/// `gd`: every mention of the index `k` sits under a record field and a function type.
pub open spec fn gd(r: bool, f: bool, k: nat, t: STyp) -> bool
    decreases t,
{
    match t {
        STyp::Arrow(a, b) => gd(r, true, k, *a) && gd(r, true, k, *b),
        STyp::Record(row) => gdr(true, f, k, *row),
        STyp::Bvar(n) => n == k ==> (r && f),
        STyp::Mu(b) => gd(r, f, k + 1, *b),
        STyp::Grp(_, a) => gd(true, true, k, *a),
        _ => true,
    }
}

pub open spec fn gdr(r: bool, f: bool, k: nat, row: SRow) -> bool
    decreases row,
{
    match row {
        SRow::Ext(_, t, rest) => gd(r, f, k, *t) && gdr(r, f, k, *rest),
        SRow::Maybe(_, p, t, rest) => gd(r, f, k, *p) && (is_abs(*p) || gd(r, f, k, *t)) && gdr(
            r,
            f,
            k,
            *rest,
        ),
        _ => true,
    }
}

pub open spec fn guarded(b: STyp) -> bool {
    gd(false, false, 0, b)
}

pub open spec fn ftv_typ(t: STyp) -> Set<Atom>
    decreases t,
{
    match t {
        STyp::Arrow(a, b) => ftv_typ(*a).union(ftv_typ(*b)),
        STyp::Record(r) => ftv_row(*r),
        STyp::Var(a) => Set::empty().insert(a),
        STyp::Mu(b) => ftv_typ(*b),
        STyp::Grp(_, a) => ftv_typ(*a),
        _ => Set::empty(),
    }
}

pub open spec fn ftv_row(r: SRow) -> Set<Atom>
    decreases r,
{
    match r {
        SRow::Ext(_, t, rest) => ftv_typ(*t).union(ftv_row(*rest)),
        SRow::Maybe(_, p, t, rest) => ftv_typ(*p).union(ftv_typ(*t)).union(ftv_row(*rest)),
        _ => Set::empty(),
    }
}

pub open spec fn frv_typ(t: STyp) -> Set<Atom>
    decreases t,
{
    match t {
        STyp::Arrow(a, b) => frv_typ(*a).union(frv_typ(*b)),
        STyp::Record(r) => frv_row(*r),
        STyp::Mu(b) => frv_typ(*b),
        STyp::Grp(_, a) => frv_typ(*a),
        _ => Set::empty(),
    }
}

pub open spec fn frv_row(r: SRow) -> Set<Atom>
    decreases r,
{
    match r {
        SRow::Var(s) => Set::empty().insert(s),
        SRow::Ext(_, t, rest) => frv_typ(*t).union(frv_row(*rest)),
        SRow::Maybe(_, p, t, rest) => frv_typ(*p).union(frv_typ(*t)).union(frv_row(*rest)),
        _ => Set::empty(),
    }
}

// ---------------------------------------------------------------------------------------------
// Terms
// ---------------------------------------------------------------------------------------------

/// `open_exp_wrt_exp`: the term with the index `k` replaced by the atom `x`.
pub open spec fn open_exp(e: SExp, k: nat, x: Atom) -> SExp
    decreases e,
{
    match e {
        SExp::Bvar(n) => if n == k {
            SExp::Fvar(x)
        } else {
            e
        },
        SExp::Abs(b) => SExp::Abs(Box::new(open_exp(*b, k + 1, x))),
        SExp::App(a, b) => SExp::App(Box::new(open_exp(*a, k, x)), Box::new(open_exp(*b, k, x))),
        SExp::Let(a, b) => SExp::Let(Box::new(open_exp(*a, k, x)), Box::new(open_exp(*b, k + 1, x))),
        SExp::Letrec(fs, b) => SExp::Letrec(
            Box::new(open_fields(*fs, k + 1, x)),
            Box::new(open_exp(*b, k + 1, x)),
        ),
        SExp::Rec(fs) => SExp::Rec(Box::new(open_fields(*fs, k, x))),
        SExp::Proj(a, l) => SExp::Proj(Box::new(open_exp(*a, k, x)), l),
        SExp::Ite(a, b, c) => SExp::Ite(
            Box::new(open_exp(*a, k, x)),
            Box::new(open_exp(*b, k, x)),
            Box::new(open_exp(*c, k, x)),
        ),
        SExp::Bin(a, o, b) => SExp::Bin(Box::new(open_exp(*a, k, x)), o, Box::new(open_exp(*b, k, x))),
        SExp::ToFloat(a) => SExp::ToFloat(Box::new(open_exp(*a, k, x))),
        SExp::Con(w, tg, a) => SExp::Con(w, tg, Box::new(open_exp(*a, k, x))),
        SExp::Match(w, a, ars) => SExp::Match(
            w,
            Box::new(open_exp(*a, k, x)),
            Box::new(open_arms(*ars, k, x)),
        ),
        SExp::Spread(a, l, b) => SExp::Spread(
            Box::new(open_exp(*a, k, x)),
            l,
            Box::new(open_exp(*b, k, x)),
        ),
        SExp::Restrict(a, l) => SExp::Restrict(Box::new(open_exp(*a, k, x)), l),
        SExp::Fold(a) => SExp::Fold(Box::new(open_exp(*a, k, x))),
        SExp::Unfold(a) => SExp::Unfold(Box::new(open_exp(*a, k, x))),
        _ => e,
    }
}

pub open spec fn open_fields(fs: SFields, k: nat, x: Atom) -> SFields
    decreases fs,
{
    match fs {
        SFields::Nil => SFields::Nil,
        SFields::Cons(l, e, rest) => SFields::Cons(
            l,
            Box::new(open_exp(*e, k, x)),
            Box::new(open_fields(*rest, k, x)),
        ),
        SFields::Meth(l, e, rest) => SFields::Meth(
            l,
            Box::new(open_exp(*e, k, x)),
            Box::new(open_fields(*rest, k, x)),
        ),
    }
}

/// An arm binds its payload as index `k + 1` of its body; the else binds nothing.
pub open spec fn open_arms(ars: SArms, k: nat, x: Atom) -> SArms
    decreases ars,
{
    match ars {
        SArms::Nil => SArms::Nil,
        SArms::Else(e) => SArms::Else(Box::new(open_exp(*e, k, x))),
        SArms::Cons(tg, e, rest) => SArms::Cons(
            tg,
            Box::new(open_exp(*e, k + 1, x)),
            Box::new(open_arms(*rest, k, x)),
        ),
    }
}

pub open spec fn fv_exp(e: SExp) -> Set<Atom>
    decreases e,
{
    match e {
        SExp::Fvar(x) => Set::empty().insert(x),
        SExp::Abs(b) => fv_exp(*b),
        SExp::App(a, b) => fv_exp(*a).union(fv_exp(*b)),
        SExp::Let(a, b) => fv_exp(*a).union(fv_exp(*b)),
        SExp::Letrec(fs, b) => fv_fields(*fs).union(fv_exp(*b)),
        SExp::Rec(fs) => fv_fields(*fs),
        SExp::Proj(a, _) => fv_exp(*a),
        SExp::Ite(a, b, c) => fv_exp(*a).union(fv_exp(*b)).union(fv_exp(*c)),
        SExp::Bin(a, _, b) => fv_exp(*a).union(fv_exp(*b)),
        SExp::ToFloat(a) => fv_exp(*a),
        SExp::Con(_, _, a) => fv_exp(*a),
        SExp::Match(_, a, ars) => fv_exp(*a).union(fv_arms(*ars)),
        SExp::Spread(a, _, b) => fv_exp(*a).union(fv_exp(*b)),
        SExp::Restrict(a, _) => fv_exp(*a),
        SExp::Fold(a) => fv_exp(*a),
        SExp::Unfold(a) => fv_exp(*a),
        _ => Set::empty(),
    }
}

pub open spec fn fv_fields(fs: SFields) -> Set<Atom>
    decreases fs,
{
    match fs {
        SFields::Nil => Set::empty(),
        SFields::Cons(_, e, rest) => fv_exp(*e).union(fv_fields(*rest)),
        SFields::Meth(_, e, rest) => fv_exp(*e).union(fv_fields(*rest)),
    }
}

pub open spec fn fv_arms(ars: SArms) -> Set<Atom>
    decreases ars,
{
    match ars {
        SArms::Nil => Set::empty(),
        SArms::Else(e) => fv_exp(*e),
        SArms::Cons(_, e, rest) => fv_exp(*e).union(fv_arms(*rest)),
    }
}

/// A syntactic value, whose evaluation does no work: the terms a `let` may generalize.
pub open spec fn is_gen_value(e: SExp) -> bool
    decreases e,
{
    match e {
        SExp::Bvar(_) | SExp::Fvar(_) | SExp::Num(_) | SExp::Dec(_) | SExp::True | SExp::False
        | SExp::Unit | SExp::Str(_) | SExp::Abs(_) => true,
        SExp::Rec(fs) => is_gen_fields(*fs),
        SExp::Letrec(fs, e2) => is_gen_fields(*fs) && is_gen_value(*e2),
        SExp::ToFloat(e1) => is_gen_value(*e1),
        SExp::Fold(e1) => is_gen_value(*e1),
        SExp::Unfold(e1) => is_gen_value(*e1),
        SExp::Con(_, _, e1) => is_gen_value(*e1),
        SExp::Spread(e1, _, e2) => is_gen_value(*e1) && is_gen_value(*e2),
        _ => false,
    }
}

pub open spec fn is_gen_fields(fs: SFields) -> bool
    decreases fs,
{
    match fs {
        SFields::Nil => true,
        SFields::Cons(_, e, rest) => is_gen_value(*e) && is_gen_fields(*rest),
        SFields::Meth(_, e, rest) => is_gen_value(*e) && is_gen_fields(*rest),
    }
}

pub open spec fn let_open(e: SExp) -> bool {
    e is Abs || e is Num
}

/// `lit_pinned e V k`: unless the term is a function or a numeral, no variable of `V` has the
/// sort `Literal`.
pub open spec fn lit_pinned(e: SExp, vt: Set<Atom>, ks: Seq<(Atom, Sort)>) -> bool {
    !let_open(e) ==> forall|a: Atom| vt.contains(a) ==> #[trigger] sortfn_of(ks, a) != Sort::Literal
}

pub open spec fn fs_labels(fs: SFields) -> Seq<Label>
    decreases fs,
{
    match fs {
        SFields::Nil => Seq::empty(),
        SFields::Cons(l, _, rest) => seq![l].add(fs_labels(*rest)),
        SFields::Meth(l, _, rest) => seq![l].add(fs_labels(*rest)),
    }
}

pub open spec fn no_meth(fs: SFields) -> bool
    decreases fs,
{
    match fs {
        SFields::Nil => true,
        SFields::Cons(_, _, rest) => no_meth(*rest),
        SFields::Meth(_, _, _) => false,
    }
}

/// `fn_group`: a run of functions under distinct labels.
pub open spec fn fn_group(fs: SFields) -> bool
    decreases fs,
{
    match fs {
        SFields::Nil => true,
        SFields::Cons(l, e, rest) => (*e is Abs) && fn_group(*rest) && !fs_labels(*rest).contains(l),
        SFields::Meth(_, _, _) => false,
    }
}

} // verus!
