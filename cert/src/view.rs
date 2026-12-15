//! The specification twin of each executable type, as `View`s into `spec.rs`: the atoms, labels
//! and indices become `nat`, the finite sets and lists become `Set` and `Seq`. A view reads the
//! value, never the sharing: two `Arc`s with equal contents have equal views.

use crate::env::*;
use crate::model::nat_set;
use crate::spec;
use crate::syntax::*;
use vstd::prelude::*;

verus! {

pub open spec fn slots_view(v: Seq<u32>) -> Seq<nat> {
    Seq::new(v.len(), |i: int| v[i] as nat)
}

pub proof fn lemma_slots_inj(u: Seq<u32>, v: Seq<u32>)
    requires
        slots_view(u) == slots_view(v),
    ensures
        u == v,
{
    broadcast use vstd::seq::group_seq_axioms;

    assert(slots_view(u).len() == u.len());
    assert(slots_view(v).len() == v.len());
    assert(u.len() == v.len());
    assert forall|k: int| 0 <= k < u.len() implies u[k] == v[k] by {
        assert(slots_view(u)[k] == slots_view(v)[k]);
        assert(slots_view(u)[k] == u[k] as nat);
        assert(slots_view(v)[k] == v[k] as nat);
    }
    assert(u =~= v);
}

impl View for Gdecl {
    type V = spec::SGdecl;

    open spec fn view(&self) -> spec::SGdecl {
        spec::SGdecl {
            name: self.name as nat,
            tags: Seq::new(self.tags@.len(), |i: int| slots_view(self.tags@[i]@)),
        }
    }
}

pub open spec fn typ_view(t: Typ) -> spec::STyp
    decreases t,
{
    match t {
        Typ::Int => spec::STyp::Int,
        Typ::Float => spec::STyp::Float,
        Typ::Bool => spec::STyp::Bool,
        Typ::Unit => spec::STyp::Unit,
        Typ::String => spec::STyp::String,
        Typ::Arrow(a, b) => spec::STyp::Arrow(Box::new(typ_view(*a)), Box::new(typ_view(*b))),
        Typ::Record(r) => spec::STyp::Record(Box::new(row_view(*r))),
        Typ::Var(a) => spec::STyp::Var(a as nat),
        Typ::Bvar(n) => spec::STyp::Bvar(n as nat),
        Typ::Mu(b) => spec::STyp::Mu(Box::new(typ_view(*b))),
        Typ::Grp(w, a) => spec::STyp::Grp((*w)@, Box::new(typ_view(*a))),
    }
}

pub open spec fn row_view(r: Row) -> spec::SRow
    decreases r,
{
    match r {
        Row::Empty => spec::SRow::Empty,
        Row::Var(a) => spec::SRow::Var(a as nat),
        Row::Ext(l, t, rest) => spec::SRow::Ext(
            l as nat,
            Box::new(typ_view(*t)),
            Box::new(row_view(*rest)),
        ),
        Row::Maybe(l, p, t, rest) => spec::SRow::Maybe(
            l as nat,
            Box::new(typ_view(*p)),
            Box::new(typ_view(*t)),
            Box::new(row_view(*rest)),
        ),
    }
}

impl View for Typ {
    type V = spec::STyp;

    open spec fn view(&self) -> spec::STyp {
        typ_view(*self)
    }
}

impl View for Row {
    type V = spec::SRow;

    open spec fn view(&self) -> spec::SRow {
        row_view(*self)
    }
}

impl View for Bop {
    type V = spec::Bop;

    open spec fn view(&self) -> spec::Bop {
        match self {
            Bop::Add => spec::Bop::Add,
            Bop::Sub => spec::Bop::Sub,
            Bop::Mul => spec::Bop::Mul,
            Bop::Div => spec::Bop::Div,
            Bop::FDiv => spec::Bop::FDiv,
            Bop::Rem => spec::Bop::Rem,
            Bop::Lt => spec::Bop::Lt,
            Bop::Lte => spec::Bop::Lte,
            Bop::Gt => spec::Bop::Gt,
            Bop::Gte => spec::Bop::Gte,
            Bop::Eq => spec::Bop::Eq,
            Bop::Ne => spec::Bop::Ne,
        }
    }
}

/// The term as the specification's `SExp`. A record's fields and a match's arms are read from
/// the vector by index; `owner` is the term that holds them, which is what makes the recursion
/// terminate.
pub open spec fn exp_view(e: Exp) -> spec::SExp
    decreases e, 1nat, 0nat,
{
    match e {
        Exp::Bvar(n) => spec::SExp::Bvar(n as nat),
        Exp::Fvar(a) => spec::SExp::Fvar(a as nat),
        Exp::Num(n) => spec::SExp::Num(n as int),
        Exp::Dec => spec::SExp::Dec(0),
        Exp::True => spec::SExp::True,
        Exp::False => spec::SExp::False,
        Exp::Unit => spec::SExp::Unit,
        Exp::Str(s) => spec::SExp::Str(s@.map_values(|b: u8| b as nat)),
        Exp::Abs(b) => spec::SExp::Abs(Box::new(exp_view(*b))),
        Exp::App(a, b) => spec::SExp::App(Box::new(exp_view(*a)), Box::new(exp_view(*b))),
        Exp::Let(a, b) => spec::SExp::Let(Box::new(exp_view(*a)), Box::new(exp_view(*b))),
        Exp::Letrec(fs, b) => spec::SExp::Letrec(
            Box::new(fields_view(e, fs, 0)),
            Box::new(exp_view(*b)),
        ),
        Exp::Rec(fs) => spec::SExp::Rec(Box::new(fields_view(e, fs, 0))),
        Exp::Proj(a, l) => spec::SExp::Proj(Box::new(exp_view(*a)), l as nat),
        Exp::Ite(a, b, c) => spec::SExp::Ite(
            Box::new(exp_view(*a)),
            Box::new(exp_view(*b)),
            Box::new(exp_view(*c)),
        ),
        Exp::Bin(a, o, b) => spec::SExp::Bin(Box::new(exp_view(*a)), o@, Box::new(exp_view(*b))),
        Exp::ToFloat(a) => spec::SExp::ToFloat(Box::new(exp_view(*a))),
        Exp::Con(w, tg, a) => spec::SExp::Con((*w)@, tg as nat, Box::new(exp_view(*a))),
        Exp::Match(w, a, ars) => spec::SExp::Match(
            (*w)@,
            Box::new(exp_view(*a)),
            Box::new(arms_view(e, ars, 0)),
        ),
        Exp::Spread(a, l, b) => spec::SExp::Spread(
            Box::new(exp_view(*a)),
            l as nat,
            Box::new(exp_view(*b)),
        ),
        Exp::Restrict(a, l) => spec::SExp::Restrict(Box::new(exp_view(*a)), l as nat),
        Exp::Fold(a) => spec::SExp::Fold(Box::new(exp_view(*a))),
        Exp::Unfold(a) => spec::SExp::Unfold(Box::new(exp_view(*a))),
    }
}

/// The fields of `owner` from the `i`th on.
pub open spec fn fields_view(owner: Exp, fs: Vec<Field>, i: nat) -> spec::SFields
    decreases owner, 0nat, (fs.len() - i) as nat,
{
    if i < fs.len() && decreases_to!(owner => fs) {
        let f = fs[i as int];
        let rest = Box::new(fields_view(owner, fs, i + 1));
        if f.method {
            spec::SFields::Meth(f.label as nat, Box::new(exp_view(f.value)), rest)
        } else {
            spec::SFields::Cons(f.label as nat, Box::new(exp_view(f.value)), rest)
        }
    } else {
        spec::SFields::Nil
    }
}

/// The arms of `owner` from the `i`th on, then its else.
pub open spec fn arms_view(owner: Exp, ars: Arms, i: nat) -> spec::SArms
    decreases owner, 0nat, (ars.cases.len() - i) as nat,
{
    if i < ars.cases.len() && decreases_to!(owner => ars) {
        let c = ars.cases[i as int];
        spec::SArms::Cons(
            c.0 as nat,
            Box::new(exp_view(c.1)),
            Box::new(arms_view(owner, ars, i + 1)),
        )
    } else if decreases_to!(owner => ars) {
        match ars.default {
            Some(d) => spec::SArms::Else(Box::new(exp_view(*d))),
            None => spec::SArms::Nil,
        }
    } else {
        spec::SArms::Nil
    }
}

impl View for Exp {
    type V = spec::SExp;

    open spec fn view(&self) -> spec::SExp {
        exp_view(*self)
    }
}

impl View for Entry {
    type V = spec::Entry;

    open spec fn view(&self) -> spec::Entry {
        match *self {
            Entry::Ext(l, t) => spec::Entry::Ext(l as nat, t@),
            Entry::Maybe(l, p, t) => spec::Entry::Maybe(l as nat, p@, t@),
        }
    }
}

impl View for Sort {
    type V = spec::Sort;

    open spec fn view(&self) -> spec::Sort {
        match self {
            Sort::Any => spec::Sort::Any,
            Sort::Eq => spec::Sort::Eq,
            Sort::Numeric => spec::Sort::Numeric,
            Sort::Literal => spec::Sort::Literal,
            Sort::Quot => spec::Sort::Quot,
        }
    }
}

impl View for RKind {
    type V = spec::RKind;

    open spec fn view(&self) -> spec::RKind {
        spec::RKind { sort: self.sort@, lacks: slots_view(self.lacks@) }
    }
}

/// The sort the last entry for `a` gives, `Any` if none does.
pub open spec fn last_sort(l: Seq<(u32, Sort)>, a: nat) -> spec::Sort
    decreases l.len(),
{
    if l.len() == 0 {
        spec::Sort::Any
    } else if l.last().0 as nat == a {
        l.last().1@
    } else {
        last_sort(l.drop_last(), a)
    }
}

pub open spec fn last_rk(l: Seq<(u32, RKind)>, r: nat) -> spec::RKind
    decreases l.len(),
{
    if l.len() == 0 {
        spec::rk_any()
    } else if l.last().0 as nat == r {
        l.last().1@
    } else {
        last_rk(l.drop_last(), r)
    }
}

pub proof fn lemma_last_sort_push(l: Seq<(u32, Sort)>, p: (u32, Sort), a: nat)
    ensures
        last_sort(l.push(p), a) == if p.0 as nat == a {
            p.1@
        } else {
            last_sort(l, a)
        },
{
    assert(l.push(p).drop_last() =~= l);
}

pub proof fn lemma_last_rk_push(l: Seq<(u32, RKind)>, p: (u32, RKind), r: nat)
    ensures
        last_rk(l.push(p), r) == if p.0 as nat == r {
            p.1@
        } else {
            last_rk(l, r)
        },
{
    assert(l.push(p).drop_last() =~= l);
}

/// Lists that agree entry by entry, by atom and by the view of the kind, read alike.
pub proof fn lemma_last_rk_ext(l: Seq<(u32, RKind)>, m: Seq<(u32, RKind)>, r: nat)
    requires
        l.len() == m.len(),
        forall|k: int| 0 <= k < l.len() ==> l[k].0 == m[k].0 && l[k].1@ == m[k].1@,
    ensures
        last_rk(l, r) == last_rk(m, r),
    decreases l.len(),
{
    if l.len() > 0 {
        lemma_last_rk_ext(l.drop_last(), m.drop_last(), r);
    }
}

impl View for Denv {
    type V = spec::Denv;

    open spec fn view(&self) -> spec::Denv {
        spec::Denv {
            sorts: IMap::total(|a: nat| last_sort(self.sorts@, a)),
            rks: IMap::total(|r: nat| last_rk(self.rks@, r)),
        }
    }
}

pub open spec fn csort_view(v: Seq<(u32, Sort)>) -> Seq<(nat, spec::Sort)> {
    Seq::new(v.len(), |i: int| (v[i].0 as nat, v[i].1@))
}

pub open spec fn crkind_view(v: Seq<(u32, (Sort, Vec<u32>))>) -> Seq<(nat, (spec::Sort, Seq<nat>))> {
    Seq::new(v.len(), |i: int| (v[i].0 as nat, (v[i].1.0@, slots_view(v[i].1.1@))))
}

impl View for Scheme {
    type V = spec::SScheme;

    open spec fn view(&self) -> spec::SScheme {
        spec::SScheme {
            tq: nat_set(self.tq@),
            rq: nat_set(self.rq@),
            body: self.body@,
            sk: csort_view(self.sk@),
            rk: crkind_view(self.rk@),
        }
    }
}

pub open spec fn typs_view(v: Seq<Typ>) -> Seq<spec::STyp> {
    Seq::new(v.len(), |i: int| v[i]@)
}

pub open spec fn inst_view(v: Seq<(u32, Typ)>) -> Seq<(nat, spec::STyp)> {
    Seq::new(v.len(), |i: int| (v[i].0 as nat, v[i].1@))
}

pub open spec fn rinst_view(v: Seq<(u32, Row)>) -> Seq<(nat, spec::SRow)> {
    Seq::new(v.len(), |i: int| (v[i].0 as nat, v[i].1@))
}

pub open spec fn host_view(h: Seq<(u32, Typ)>) -> Seq<(u32, spec::STyp)> {
    Seq::new(h.len(), |j: int| (h[j].0, h[j].1@))
}

impl View for crate::check::Ctx {
    type V = spec::Ctx;

    open spec fn view(&self) -> spec::Ctx {
        Seq::new(
            self.entries.len() as nat,
            |i: int|
                (
                    self.entries@[self.entries.len() - 1 - i].0 as nat,
                    (*self.entries@[self.entries.len() - 1 - i].1)@,
                ),
        )
    }
}

/// The first entry decides a lookup when it matches.
pub proof fn lemma_lookup_step<A>(l: Seq<(nat, A)>, a: nat)
    ensures
        l.len() > 0 && l[0].0 != a ==> spec::lookup(l, a) == spec::lookup(l.drop_first(), a),
{
}

} // verus!
