//! The calculus's types, rows and terms, in the locally nameless forms of `proofs/goat_ln.ott`:
//! a term binder is a de Bruijn index (`Bvar`) until the checker opens it at an atom, a type
//! binder (`mu`) is an index too, and type and row variables are atoms.
//!
//! The types and the functions the verified checker calls sit inside `verus!`, and `view.rs`
//! gives each type its twin in `spec/`. The rest is plain Rust that only the rules not yet
//! verified call.

use crate::trusted::*;
#[cfg(verus_keep_ghost)]
use crate::{bridge::*, spec, view::*};
use std::collections::BTreeSet;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

pub type Atom = u32;

pub type Label = u32;

/// A declared tag group (`gdecl`): its name, then the slot codes of each tag. Two groups are one
/// type only when both agree.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Gdecl {
    pub name: u32,
    pub tags: Vec<Vec<u32>>,
}

pub type Group = Arc<Gdecl>;

#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum Typ {
    Int,
    Float,
    Bool,
    Unit,
    String,
    Arrow(Arc<Typ>, Arc<Typ>),
    Record(Arc<Row>),
    Var(Atom),
    Bvar(u32),
    Mu(Arc<Typ>),
    Grp(Group, Arc<Typ>),
}

#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum Row {
    Empty,
    Var(Atom),
    Ext(Label, Arc<Typ>, Arc<Row>),
    /// `l ^ P : T ; R`: the field `l` at `T`, present when `P` is `Unit`, absent when `Bool`.
    Maybe(Label, Arc<Typ>, Arc<Typ>, Arc<Row>),
}

impl Clone for Typ {
    fn clone(&self) -> (r: Typ)
        ensures
            r == *self,
    {
        match self {
            Typ::Int => Typ::Int,
            Typ::Float => Typ::Float,
            Typ::Bool => Typ::Bool,
            Typ::Unit => Typ::Unit,
            Typ::String => Typ::String,
            Typ::Arrow(a, b) => Typ::Arrow(Arc::clone(a), Arc::clone(b)),
            Typ::Record(r) => Typ::Record(Arc::clone(r)),
            Typ::Var(a) => Typ::Var(*a),
            Typ::Bvar(n) => Typ::Bvar(*n),
            Typ::Mu(b) => Typ::Mu(Arc::clone(b)),
            Typ::Grp(w, a) => Typ::Grp(Arc::clone(w), Arc::clone(a)),
        }
    }
}

impl Clone for Row {
    fn clone(&self) -> (r: Row)
        ensures
            r == *self,
    {
        match self {
            Row::Empty => Row::Empty,
            Row::Var(a) => Row::Var(*a),
            Row::Ext(l, t, rest) => Row::Ext(*l, Arc::clone(t), Arc::clone(rest)),
            Row::Maybe(l, p, t, rest) => Row::Maybe(
                *l,
                Arc::clone(p),
                Arc::clone(t),
                Arc::clone(rest),
            ),
        }
    }
}

impl Typ {
    pub fn arrow(a: Typ, b: Typ) -> (r: Typ)
        ensures
            r@ == spec::STyp::Arrow(Box::new(a@), Box::new(b@)),
    {
        Typ::Arrow(Arc::new(a), Arc::new(b))
    }

    pub fn record(r: Row) -> (t: Typ)
        ensures
            t@ == spec::STyp::Record(Box::new(r@)),
    {
        Typ::Record(Arc::new(r))
    }

    pub fn mu(b: Typ) -> (t: Typ)
        ensures
            t@ == spec::STyp::Mu(Box::new(b@)),
    {
        Typ::Mu(Arc::new(b))
    }

    pub fn grp(w: &Group, a: Typ) -> (t: Typ)
        ensures
            t@ == spec::STyp::Grp((**w)@, Box::new(a@)),
    {
        Typ::Grp(Arc::clone(w), Arc::new(a))
    }
}

impl Row {
    pub fn ext(l: Label, t: Typ, r: Row) -> (x: Row)
        ensures
            x@ == spec::SRow::Ext(l as nat, Box::new(t@), Box::new(r@)),
    {
        Row::Ext(l, Arc::new(t), Arc::new(r))
    }

    pub fn maybe(l: Label, p: Typ, t: Typ, r: Row) -> (x: Row)
        ensures
            x@ == spec::SRow::Maybe(l as nat, Box::new(p@), Box::new(t@), Box::new(r@)),
    {
        Row::Maybe(l, Arc::new(p), Arc::new(t), Arc::new(r))
    }
}

fn u32s_eq(a: &Vec<u32>, b: &Vec<u32>) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            a.len() == b.len(),
            i <= a.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

impl Gdecl {
    pub fn same(&self, other: &Gdecl) -> (r: bool)
        ensures
            r == (self@ == other@),
    {
        if self.name != other.name || self.tags.len() != other.tags.len() {
            proof {
                if self@ == other@ {
                    assert(self@.tags.len() == other@.tags.len());
                }
            }
            return false;
        }
        let mut i = 0;
        while i < self.tags.len()
            invariant
                self.tags.len() == other.tags.len(),
                i <= self.tags.len(),
                forall|j: int| 0 <= j < i ==> self.tags@[j]@ == other.tags@[j]@,
            decreases self.tags.len() - i,
        {
            if !u32s_eq(&self.tags[i], &other.tags[i]) {
                proof {
                    if self@ == other@ {
                        assert(self@.tags[i as int] == other@.tags[i as int]);
                        lemma_slots_inj(self.tags@[i as int]@, other.tags@[i as int]@);
                    }
                }
                return false;
            }
            i += 1;
        }
        assert(self@.tags =~= other@.tags);
        true
    }
}

impl Typ {
    /// Structural equality, the derived `==`.
    pub fn same(&self, other: &Typ) -> (r: bool)
        ensures
            r == (self@ == other@),
        decreases self,
    {
        match (self, other) {
            (Typ::Int, Typ::Int) | (Typ::Float, Typ::Float) | (Typ::Bool, Typ::Bool) | (
                Typ::Unit,
                Typ::Unit,
            ) | (Typ::String, Typ::String) => true,
            (Typ::Arrow(a, b), Typ::Arrow(c, d)) => a.same(c) && b.same(d),
            (Typ::Record(r), Typ::Record(s)) => r.same(s),
            (Typ::Var(a), Typ::Var(b)) => *a == *b,
            (Typ::Bvar(a), Typ::Bvar(b)) => *a == *b,
            (Typ::Mu(a), Typ::Mu(b)) => a.same(b),
            (Typ::Grp(w, a), Typ::Grp(v, b)) => w.same(v) && a.same(b),
            _ => false,
        }
    }
}

impl Row {
    pub fn same(&self, other: &Row) -> (r: bool)
        ensures
            r == (self@ == other@),
        decreases self,
    {
        match (self, other) {
            (Row::Empty, Row::Empty) => true,
            (Row::Var(a), Row::Var(b)) => *a == *b,
            (Row::Ext(l, t, rest), Row::Ext(m, u, more)) => *l == *m && t.same(u) && rest.same(
                more,
            ),
            (Row::Maybe(l, p, t, rest), Row::Maybe(m, q, u, more)) => *l == *m && p.same(q)
                && t.same(u) && rest.same(more),
            _ => false,
        }
    }
}

pub fn ftv_typ(t: &Typ, out: &mut BTreeSet<Atom>)
    ensures
        nat_set(final(out)@) == nat_set(old(out)@).union(spec::ftv_typ(t@)),
    decreases t,
{
    match t {
        Typ::Var(a) => {
            set_insert(out, *a);
            proof {
                lemma_nat_set_insert(old(out)@, *a);
                assert(nat_set(out@) =~= nat_set(old(out)@).union(spec::ftv_typ(t@)));
            }
        },
        Typ::Arrow(a, b) => {
            let ghost start = out@;
            ftv_typ(a, out);
            ftv_typ(b, out);
            proof {
                assert(nat_set(out@) =~= nat_set(start).union(spec::ftv_typ(t@)));
            }
        },
        Typ::Record(r) => ftv_row(r, out),
        Typ::Mu(b) | Typ::Grp(_, b) => ftv_typ(b, out),
        Typ::Int | Typ::Float | Typ::Bool | Typ::Unit | Typ::String | Typ::Bvar(_) => {
            proof {
                assert(nat_set(out@) =~= nat_set(old(out)@).union(spec::ftv_typ(t@)));
            }
        },
    }
}

pub fn ftv_row(r: &Row, out: &mut BTreeSet<Atom>)
    ensures
        nat_set(final(out)@) == nat_set(old(out)@).union(spec::ftv_row(r@)),
    decreases r,
{
    match r {
        Row::Empty | Row::Var(_) => {
            proof {
                assert(nat_set(out@) =~= nat_set(old(out)@).union(spec::ftv_row(r@)));
            }
        },
        Row::Ext(_, t, rest) => {
            let ghost start = out@;
            ftv_typ(t, out);
            ftv_row(rest, out);
            proof {
                assert(nat_set(out@) =~= nat_set(start).union(spec::ftv_row(r@)));
            }
        },
        Row::Maybe(_, p, t, rest) => {
            let ghost start = out@;
            ftv_typ(p, out);
            ftv_typ(t, out);
            ftv_row(rest, out);
            proof {
                assert(nat_set(out@) =~= nat_set(start).union(spec::ftv_row(r@)));
            }
        },
    }
}

pub fn frv_typ(t: &Typ, out: &mut BTreeSet<Atom>)
    ensures
        nat_set(final(out)@) == nat_set(old(out)@).union(spec::frv_typ(t@)),
    decreases t,
{
    match t {
        Typ::Arrow(a, b) => {
            let ghost start = out@;
            frv_typ(a, out);
            frv_typ(b, out);
            proof {
                assert(nat_set(out@) =~= nat_set(start).union(spec::frv_typ(t@)));
            }
        },
        Typ::Record(r) => frv_row(r, out),
        Typ::Mu(b) | Typ::Grp(_, b) => frv_typ(b, out),
        Typ::Int | Typ::Float | Typ::Bool | Typ::Unit | Typ::String | Typ::Var(_) | Typ::Bvar(_) => {
            proof {
                assert(nat_set(out@) =~= nat_set(old(out)@).union(spec::frv_typ(t@)));
            }
        },
    }
}

pub fn frv_row(r: &Row, out: &mut BTreeSet<Atom>)
    ensures
        nat_set(final(out)@) == nat_set(old(out)@).union(spec::frv_row(r@)),
    decreases r,
{
    match r {
        Row::Empty => {
            proof {
                assert(nat_set(out@) =~= nat_set(old(out)@).union(spec::frv_row(r@)));
            }
        },
        Row::Var(s) => {
            set_insert(out, *s);
            proof {
                lemma_nat_set_insert(old(out)@, *s);
                assert(nat_set(out@) =~= nat_set(old(out)@).union(spec::frv_row(r@)));
            }
        },
        Row::Ext(_, t, rest) => {
            let ghost start = out@;
            frv_typ(t, out);
            frv_row(rest, out);
            proof {
                assert(nat_set(out@) =~= nat_set(start).union(spec::frv_row(r@)));
            }
        },
        Row::Maybe(_, p, t, rest) => {
            let ghost start = out@;
            frv_typ(p, out);
            frv_typ(t, out);
            frv_row(rest, out);
            proof {
                assert(nat_set(out@) =~= nat_set(start).union(spec::frv_row(r@)));
            }
        },
    }
}

/// Every index of `t` is bound by one of `k` enclosing mus.
pub fn lct(k: u32, t: &Typ) -> (r: bool)
    ensures
        r ==> spec::lct(k as nat, t@),
    decreases t,
{
    match t {
        Typ::Arrow(a, b) => lct(k, a) && lct(k, b),
        Typ::Record(r) => lcr(k, r),
        Typ::Bvar(n) => *n < k,
        Typ::Mu(b) => k < u32::MAX && lct(k + 1, b),
        Typ::Grp(_, a) => lct(k, a),
        Typ::Int | Typ::Float | Typ::Bool | Typ::Unit | Typ::String | Typ::Var(_) => true,
    }
}

pub fn lcr(k: u32, r: &Row) -> (x: bool)
    ensures
        x ==> spec::lcr(k as nat, r@),
    decreases r,
{
    match r {
        Row::Empty | Row::Var(_) => true,
        Row::Ext(_, t, rest) => lct(k, t) && lcr(k, rest),
        Row::Maybe(_, p, t, rest) => lct(k, p) && lct(k, t) && lcr(k, rest),
    }
}

/// The binary operators, in the order of `proofs/goat_ln.ott`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

/// A record field; a method field is typed as a plain one, its receiver shared by the literal's
/// methods (`T_Obj`).
#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct Field {
    pub label: Label,
    pub value: Exp,
    pub method: bool,
}

/// The arms of a match: each binds the payload of its tag as index 0 of its body, and the else
/// binds nothing.
#[derive(PartialEq, Eq, Default)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct Arms {
    pub cases: Vec<(u32, Exp)>,
    pub default: Option<Box<Exp>>,
}

/// A term. The `Letrec` binder names the record of its group and scopes over the fields and the
/// body; `Abs`, `Let` (over its second term) and each arm bind one variable.
#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub enum Exp {
    Bvar(u32),
    Fvar(Atom),
    Num(i64),
    Dec,
    True,
    False,
    Unit,
    Str(Vec<u8>),
    Abs(Box<Exp>),
    App(Box<Exp>, Box<Exp>),
    Let(Box<Exp>, Box<Exp>),
    Letrec(Vec<Field>, Box<Exp>),
    Rec(Vec<Field>),
    Proj(Box<Exp>, Label),
    Ite(Box<Exp>, Box<Exp>, Box<Exp>),
    Bin(Box<Exp>, Bop, Box<Exp>),
    ToFloat(Box<Exp>),
    Con(Group, u32, Box<Exp>),
    Match(Group, Box<Exp>, Arms),
    Spread(Box<Exp>, Label, Box<Exp>),
    Restrict(Box<Exp>, Label),
    Fold(Box<Exp>),
    Unfold(Box<Exp>),
}

pub fn is_unit(t: &Typ) -> (r: bool)
    ensures
        r == spec::is_unit(t@),
{
    matches!(t, Typ::Unit)
}

pub fn is_abs(t: &Typ) -> (r: bool)
    ensures
        r == spec::is_abs(t@),
{
    matches!(t, Typ::Bool)
}

pub fn let_open(e: &Exp) -> (r: bool)
    ensures
        r == spec::let_open(e@),
{
    matches!(e, Exp::Abs(_) | Exp::Num(_))
}

/// A syntactic value, whose evaluation does no work (`is_gen_value`): the terms a `let` may
/// generalize.
pub fn is_gen_value(e: &Exp) -> (r: bool)
    ensures
        r == spec::is_gen_value(e@),
    decreases e, 1nat, 0nat,
{
    match e {
        Exp::Bvar(_) | Exp::Fvar(_) | Exp::Num(_) | Exp::Dec | Exp::True | Exp::False | Exp::Unit
        | Exp::Str(_) | Exp::Abs(_) => true,
        Exp::Rec(fs) => gen_fields(e, fs, 0),
        Exp::Letrec(fs, e2) => gen_fields(e, fs, 0) && is_gen_value(e2),
        Exp::ToFloat(e1) | Exp::Fold(e1) | Exp::Unfold(e1) | Exp::Con(_, _, e1) => is_gen_value(e1),
        Exp::Spread(e1, _, e2) => is_gen_value(e1) && is_gen_value(e2),
        _ => false,
    }
}

fn gen_fields(owner: &Exp, fs: &Vec<Field>, i: usize) -> (r: bool)
    requires
        decreases_to!(*owner => *fs),
        i <= fs.len(),
    ensures
        r == spec::is_gen_fields(fields_view(*owner, *fs, i as nat)),
    decreases *owner, 0nat, fs.len() - i,
{
    if i == fs.len() {
        return true;
    }
    assert(decreases_to!(*owner => fs[i as int].value));
    is_gen_value(&fs[i].value) && gen_fields(owner, fs, i + 1)
}

impl Exp {
    /// Does every free variable of `self` sit in `names`, and is no index loose? `depth` counts
    /// the binders above.
    pub fn closed_over(&self, depth: u32, names: &Vec<Atom>) -> (r: bool)
        ensures
            r ==> closed(self@, depth as nat, atoms(names@)),
        decreases self, 1nat, 0nat,
    {
        match self {
            Exp::Bvar(i) => *i < depth,
            Exp::Fvar(a) => atom_in(names, *a),
            Exp::Num(_) | Exp::Dec | Exp::True | Exp::False | Exp::Unit | Exp::Str(_) => true,
            Exp::Abs(b) => depth < u32::MAX && b.closed_over(depth + 1, names),
            Exp::App(a, b) | Exp::Bin(a, _, b) | Exp::Spread(a, _, b) => a.closed_over(depth, names)
                && b.closed_over(depth, names),
            Exp::Let(a, b) => a.closed_over(depth, names) && depth < u32::MAX && b.closed_over(
                depth + 1,
                names,
            ),
            Exp::Letrec(fs, b) => depth < u32::MAX && closed_fields_from(self, fs, 0, depth + 1, names)
                && b.closed_over(depth + 1, names),
            Exp::Rec(fs) => closed_fields_from(self, fs, 0, depth, names),
            Exp::Proj(e, _) | Exp::Restrict(e, _) | Exp::ToFloat(e) | Exp::Con(_, _, e) | Exp::Fold(
                e,
            ) | Exp::Unfold(e) => e.closed_over(depth, names),
            Exp::Ite(a, b, c) => a.closed_over(depth, names) && b.closed_over(depth, names)
                && c.closed_over(depth, names),
            Exp::Match(_, e, arms) => e.closed_over(depth, names) && closed_arms_from(
                self,
                arms,
                0,
                depth,
                names,
            ),
        }
    }
}

fn atom_in(names: &Vec<Atom>, a: Atom) -> (r: bool)
    ensures
        r ==> atoms(names@).contains(a as nat),
{
    let mut i = 0;
    while i < names.len()
        invariant
            i <= names.len(),
        decreases names.len() - i,
    {
        if names[i] == a {
            proof {
                broadcast use Seq::to_set_ensures;

                let m = Seq::new(names@.len(), |k: int| names@[k] as nat);
                assert(m[i as int] == a as nat);
                assert(m.contains(a as nat));
            }
            return true;
        }
        i += 1;
    }
    false
}

fn closed_fields_from(owner: &Exp, fs: &Vec<Field>, i: usize, depth: u32, names: &Vec<Atom>) -> (r: bool)
    requires
        decreases_to!(*owner => *fs),
        i <= fs.len(),
    ensures
        r ==> closed_fields(fields_view(*owner, *fs, i as nat), depth as nat, atoms(names@)),
    decreases *owner, 0nat, fs.len() - i,
{
    if i == fs.len() {
        return true;
    }
    assert(decreases_to!(*owner => fs[i as int].value));
    fs[i].value.closed_over(depth, names) && closed_fields_from(owner, fs, i + 1, depth, names)
}

fn closed_arms_from(owner: &Exp, ars: &Arms, i: usize, depth: u32, names: &Vec<Atom>) -> (r: bool)
    requires
        decreases_to!(*owner => *ars),
        i <= ars.cases.len(),
    ensures
        r ==> closed_arms(arms_view(*owner, *ars, i as nat), depth as nat, atoms(names@)),
    decreases *owner, 0nat, ars.cases.len() - i,
{
    if i < ars.cases.len() {
        assert(decreases_to!(*owner => ars.cases[i as int].1));
        depth < u32::MAX && ars.cases[i].1.closed_over(depth + 1, names) && closed_arms_from(
            owner,
            ars,
            i + 1,
            depth,
            names,
        )
    } else {
        match &ars.default {
            Some(d) => {
                assert(decreases_to!(*owner => **d));
                d.closed_over(depth, names)
            },
            None => true,
        }
    }
}

/// `spine Ts` is `(T0) -> (T1) -> ... -> Unit`, how a group's implicit parameters sit in its type.
pub fn spine(ts: &[Typ]) -> (r: Typ)
    ensures
        r@ == spec::spine(typs_view(ts@)),
{
    let mut r = Typ::Unit;
    let mut i = ts.len();
    proof {
        assert(typs_view(ts@).skip(i as int) =~= Seq::<spec::STyp>::empty());
    }
    while i > 0
        invariant
            i <= ts.len(),
            r@ == spec::spine(typs_view(ts@).skip(i as int)),
        decreases i,
    {
        i -= 1;
        proof {
            let s = typs_view(ts@).skip(i as int);
            assert(s.drop_first() =~= typs_view(ts@).skip(i as int + 1));
            assert(s[0] == ts@[i as int]@);
        }
        r = Typ::arrow(ts[i].clone(), r);
    }
    proof {
        assert(typs_view(ts@).skip(0) =~= typs_view(ts@));
    }
    r
}

/// `open_typ k u t`: puts `u` for the index `k` of `t` and lowers the indices above it, so
/// `open_typ(0, Mu(b), b)` is the unrolling of `Mu(b)`. `None` only when a nested `mu` would take
/// the index past `u32::MAX`.
pub fn open_typ(k: u32, u: &Typ, t: &Typ) -> (r: Option<Typ>)
    ensures
        r is Some ==> r->Some_0@ == spec::open_typ(k as nat, u@, t@),
    decreases t,
{
    match t {
        Typ::Arrow(a, b) => {
            let Some(x) = open_typ(k, u, a) else {
                return None;
            };
            let Some(y) = open_typ(k, u, b) else {
                return None;
            };
            Some(Typ::arrow(x, y))
        },
        Typ::Record(r) => match open_row(k, u, r) {
            Some(x) => Some(Typ::record(x)),
            None => None,
        },
        Typ::Bvar(n) => if *n < k {
            Some(t.clone())
        } else if *n == k {
            Some(u.clone())
        } else {
            Some(Typ::Bvar(*n - 1))
        },
        Typ::Mu(b) => {
            if k == u32::MAX {
                return None;
            }
            match open_typ(k + 1, u, b) {
                Some(x) => Some(Typ::mu(x)),
                None => None,
            }
        },
        Typ::Grp(w, a) => match open_typ(k, u, a) {
            Some(x) => Some(Typ::grp(w, x)),
            None => None,
        },
        Typ::Int | Typ::Float | Typ::Bool | Typ::Unit | Typ::String | Typ::Var(_) => Some(
            t.clone(),
        ),
    }
}

pub fn open_row(k: u32, u: &Typ, r: &Row) -> (x: Option<Row>)
    ensures
        x is Some ==> x->Some_0@ == spec::open_row(k as nat, u@, r@),
    decreases r,
{
    match r {
        Row::Empty | Row::Var(_) => Some(r.clone()),
        Row::Ext(l, t, rest) => {
            let Some(t2) = open_typ(k, u, t) else {
                return None;
            };
            let Some(rest2) = open_row(k, u, rest) else {
                return None;
            };
            Some(Row::ext(*l, t2, rest2))
        },
        Row::Maybe(l, p, t, rest) => {
            let Some(p2) = open_typ(k, u, p) else {
                return None;
            };
            let Some(t2) = open_typ(k, u, t) else {
                return None;
            };
            let Some(rest2) = open_row(k, u, rest) else {
                return None;
            };
            Some(Row::maybe(*l, p2, t2, rest2))
        },
    }
}

/// Every mention of the index `k` sits under a record field and under a function type (ADR 0032);
/// `r` and `f` record whether the traversal has passed one of each.
fn gd(r: bool, f: bool, k: u32, t: &Typ) -> (out: bool)
    ensures
        out ==> spec::gd(r, f, k as nat, t@),
    decreases t,
{
    match t {
        Typ::Arrow(a, b) => gd(r, true, k, a) && gd(r, true, k, b),
        Typ::Record(row) => gdr(true, f, k, row),
        Typ::Bvar(n) => *n != k || (r && f),
        Typ::Mu(b) => k < u32::MAX && gd(r, f, k + 1, b),
        Typ::Grp(_, a) => gd(true, true, k, a),
        Typ::Int | Typ::Float | Typ::Bool | Typ::Unit | Typ::String | Typ::Var(_) => true,
    }
}

fn gdr(r: bool, f: bool, k: u32, row: &Row) -> (out: bool)
    ensures
        out ==> spec::gdr(r, f, k as nat, row@),
    decreases row,
{
    match row {
        Row::Empty | Row::Var(_) => true,
        Row::Ext(_, t, rest) => gd(r, f, k, t) && gdr(r, f, k, rest),
        Row::Maybe(_, p, t, rest) => {
            gd(r, f, k, p) && (is_abs(p) || gd(r, f, k, t)) && gdr(r, f, k, rest)
        },
    }
}

pub fn guarded(b: &Typ) -> (r: bool)
    ensures
        r ==> spec::guarded(b@),
{
    gd(false, false, 0, b)
}

} // verus!

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BopKind {
    Ring,
    Quot,
    Whole,
    Cmp,
}

impl Bop {
    pub fn kind(self) -> BopKind {
        match self {
            Bop::Add | Bop::Sub | Bop::Mul => BopKind::Ring,
            Bop::Div => BopKind::Quot,
            Bop::FDiv | Bop::Rem => BopKind::Whole,
            Bop::Lt | Bop::Lte | Bop::Gt | Bop::Gte | Bop::Eq | Bop::Ne => BopKind::Cmp,
        }
    }
}
