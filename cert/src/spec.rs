//! `vtyping` of `proofs/GoatVTyping.v` as a Verus specification. The types and terms mirror
//! `syntax.rs` and `env.rs` one constructor each, with atoms, labels and indices as `nat` and
//! finite maps and sets as `Seq`, `Set` and `Map`. `Deriv`, `FDeriv` and `ADeriv` have one
//! variant per constructor of `vtyping`, `vfield_typing` and `varms`, under the same names; a
//! variant's fields are the constructor's variables that its conclusion does not fix, and `valid`
//! states its premises against a judgement passed down. The audit table in
//! `docs/design/vtyping-audit.md` sets each variant beside its Coq constructor.

use vstd::prelude::*;
use vstd::seq_lib::*;

verus! {

pub type Atom = nat;

pub type Label = nat;

pub enum Sort {
    Any,
    Eq,
    Numeric,
    Literal,
    Quot,
}

/// A row variable's kind: the sort its fields satisfy and the labels it lacks (`rkind`).
pub struct RKind {
    pub sort: Sort,
    pub lacks: Seq<Label>,
}

pub open spec fn rk_any() -> RKind {
    RKind { sort: Sort::Any, lacks: Seq::empty() }
}

/// `denv`: a pair of total maps; the certificate represents each by a finite map that defaults to
/// `Any`.
pub struct Denv {
    pub sorts: IMap<Atom, Sort>,
    pub rks: IMap<Atom, RKind>,
}

impl Denv {
    pub open spec fn sort(self, a: Atom) -> Sort {
        self.sorts[a]
    }

    pub open spec fn rk(self, r: Atom) -> RKind {
        self.rks[r]
    }
}

pub open spec fn d_any() -> Denv {
    Denv { sorts: IMap::total(|a: Atom| Sort::Any), rks: IMap::total(|r: Atom| rk_any()) }
}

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

/// `scheme`, with the sort and row kind of each quantified variable as the lists
/// (`csort`, `crkind`) that `sortfn_of` and `rkfn_of` read.
pub struct SScheme {
    pub tq: Set<Atom>,
    pub rq: Set<Atom>,
    pub body: STyp,
    pub sk: Seq<(Atom, Sort)>,
    pub rk: Seq<(Atom, (Sort, Seq<Label>))>,
}

pub type Ctx = Seq<(Atom, SScheme)>;

pub open spec fn sch_mono(t: STyp) -> SScheme {
    SScheme { tq: Set::empty(), rq: Set::empty(), body: t, sk: Seq::empty(), rk: Seq::empty() }
}

// ---------------------------------------------------------------------------------------------
// Finite maps the certificate carries
// ---------------------------------------------------------------------------------------------

/// `lookup_c`: the first entry for `a`.
pub open spec fn lookup<A>(l: Seq<(Atom, A)>, a: Atom) -> Option<A>
    decreases l.len(),
{
    if l.len() == 0 {
        None
    } else if l[0].0 == a {
        Some(l[0].1)
    } else {
        lookup(l.drop_first(), a)
    }
}

pub open spec fn sortfn_of(c: Seq<(Atom, Sort)>, a: Atom) -> Sort {
    match lookup(c, a) {
        Some(s) => s,
        None => Sort::Any,
    }
}

pub open spec fn rkfn_of(c: Seq<(Atom, (Sort, Seq<Label>))>, r: Atom) -> RKind {
    match lookup(c, r) {
        Some((s, ls)) => RKind { sort: s, lacks: ls },
        None => rk_any(),
    }
}

pub open spec fn rk_lacks(k: RKind, l: Label) -> bool {
    k.lacks.contains(l)
}

/// `gen_env`: `D` with the quantified variables at the chosen sorts and kinds.
pub open spec fn gen_env(
    d: Denv,
    vt: Set<Atom>,
    vr: Set<Atom>,
    ks: Seq<(Atom, Sort)>,
    rks: Seq<(Atom, (Sort, Seq<Label>))>,
) -> Denv {
    Denv {
        sorts: IMap::total(
            |a: Atom|
                if vt.contains(a) {
                    sortfn_of(ks, a)
                } else {
                    d.sort(a)
                },
        ),
        rks: IMap::total(
            |r: Atom|
                if vr.contains(r) {
                    rkfn_of(rks, r)
                } else {
                    d.rk(r)
                },
        ),
    }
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
// Sorts, kinds and conversion
// ---------------------------------------------------------------------------------------------

pub open spec fn finer(a: Sort, b: Sort) -> bool {
    a == b || b == Sort::Any || (a == Sort::Literal && b != Sort::Quot) || (a == Sort::Numeric && b
        == Sort::Eq) || (a == Sort::Quot && (b == Sort::Numeric || b == Sort::Eq))
}

/// `sat D k T`: `T` may stand where a variable of sort `k` stands.
pub open spec fn sat(d: Denv, k: Sort, t: STyp) -> bool
    decreases t,
{
    match t {
        STyp::Int => k != Sort::Quot,
        STyp::Float => true,
        STyp::Var(a) => finer(d.sort(a), k),
        STyp::Record(r) => match k {
            Sort::Any => true,
            Sort::Eq | Sort::Numeric | Sort::Quot => rsat(d, k, *r),
            Sort::Literal => false,
        },
        STyp::String | STyp::Bool | STyp::Unit | STyp::Bvar(_) => k == Sort::Any || k == Sort::Eq,
        STyp::Mu(b) => match k {
            Sort::Any => true,
            Sort::Eq => sat(d, Sort::Eq, *b),
            _ => false,
        },
        STyp::Grp(w, a) => match k {
            Sort::Any => true,
            Sort::Eq => spine_sat(d, w, 0, *a),
            _ => false,
        },
        STyp::Arrow(_, _) => k == Sort::Any,
    }
}

pub open spec fn rsat(d: Denv, k: Sort, r: SRow) -> bool
    decreases r,
{
    match r {
        SRow::Empty => true,
        SRow::Ext(_, t, rest) => sat(d, k, *t) && rsat(d, k, *rest),
        SRow::Var(v) => finer(d.rk(v).sort, k),
        SRow::Maybe(_, p, t, rest) => (*p == STyp::Bool || sat(d, k, *t)) && rsat(d, k, *rest),
    }
}

/// A group is `Eq` when every parameter its declaration uses is.
pub open spec fn spine_sat(d: Denv, w: SGdecl, j: nat, a: STyp) -> bool
    decreases a,
{
    match a {
        STyp::Arrow(t, rest) => ((exists|i: int|
            0 <= i < w.tags.len() && #[trigger] w.tags[i].contains(6 + j)) ==> sat(
            d,
            Sort::Eq,
            *t,
        )) && spine_sat(d, w, j + 1, *rest),
        STyp::Unit => true,
        _ => false,
    }
}

/// `rlacksD D l R`: the row has no field labeled `l`.
pub open spec fn rlacks_d(d: Denv, l: Label, r: SRow) -> bool
    decreases r,
{
    match r {
        SRow::Empty => true,
        SRow::Var(v) => rk_lacks(d.rk(v), l),
        SRow::Ext(l2, _, rest) => l != l2 && rlacks_d(d, l, *rest),
        SRow::Maybe(l2, p, _, rest) => if l == l2 {
            is_abs(*p) && rlacks_d(d, l, *rest)
        } else {
            rlacks_d(d, l, *rest)
        },
    }
}

/// `rkok D K R`: the row satisfies the sort and lacks the labels.
pub open spec fn rkok(d: Denv, k: RKind, r: SRow) -> bool {
    rsat(d, k.sort, r) && (forall|l: Label| #[trigger] rk_lacks(k, l) ==> rlacks_d(d, l, r))
}

/// `nfT D T`: drops each absent entry whose rest `D` says lacks its label.
pub open spec fn nf_typ(d: Denv, t: STyp) -> STyp
    decreases t,
{
    match t {
        STyp::Arrow(a, b) => STyp::Arrow(Box::new(nf_typ(d, *a)), Box::new(nf_typ(d, *b))),
        STyp::Record(r) => STyp::Record(Box::new(nf_row(d, *r))),
        STyp::Grp(w, a) => STyp::Grp(w, Box::new(nf_typ(d, *a))),
        _ => t,
    }
}

pub open spec fn nf_row(d: Denv, r: SRow) -> SRow
    decreases r,
{
    match r {
        SRow::Ext(l, t, rest) => SRow::Ext(l, Box::new(nf_typ(d, *t)), Box::new(nf_row(d, *rest))),
        SRow::Maybe(l, p, t, rest) => {
            let rest2 = nf_row(d, *rest);
            if is_abs(*p) && rlacks_d(d, l, rest2) {
                rest2
            } else {
                SRow::Maybe(l, Box::new(nf_typ(d, *p)), Box::new(nf_typ(d, *t)), Box::new(rest2))
            }
        },
        _ => r,
    }
}

/// A row entry as the canonical form reads it.
pub enum Entry {
    Ext(Label, STyp),
    Maybe(Label, STyp, STyp),
}

pub open spec fn entry_label(e: Entry) -> Label {
    match e {
        Entry::Ext(l, _) => l,
        Entry::Maybe(l, _, _) => l,
    }
}

pub open spec fn entry_row(e: Entry, rest: SRow) -> SRow {
    match e {
        Entry::Ext(l, t) => SRow::Ext(l, Box::new(t), Box::new(rest)),
        Entry::Maybe(l, p, t) => SRow::Maybe(l, Box::new(p), Box::new(t), Box::new(rest)),
    }
}

/// Puts `e` ahead of the first entry of `r` whose label is not smaller, so equal labels keep
/// their order.
pub open spec fn ins(e: Entry, r: SRow) -> SRow
    decreases r,
{
    match r {
        SRow::Ext(l2, t, rest) => if l2 < entry_label(e) {
            SRow::Ext(l2, t, Box::new(ins(e, *rest)))
        } else {
            entry_row(e, r)
        },
        SRow::Maybe(l2, p, t, rest) => if l2 < entry_label(e) {
            SRow::Maybe(l2, p, t, Box::new(ins(e, *rest)))
        } else {
            entry_row(e, r)
        },
        _ => entry_row(e, r),
    }
}

/// A canonical form under `teq`: each row's entries in label order (adjacent entries of distinct
/// labels swap, `req_swap`, `req_swap_em`, `req_swap_mm`) and a present `Maybe` entry written as
/// the field it is (`req_pre`).
pub open spec fn canon_typ(t: STyp) -> STyp
    decreases t,
{
    match t {
        STyp::Arrow(a, b) => STyp::Arrow(Box::new(canon_typ(*a)), Box::new(canon_typ(*b))),
        STyp::Record(r) => STyp::Record(Box::new(canon_row(*r))),
        STyp::Mu(b) => STyp::Mu(Box::new(canon_typ(*b))),
        STyp::Grp(w, a) => STyp::Grp(w, Box::new(canon_typ(*a))),
        _ => t,
    }
}

pub open spec fn canon_row(r: SRow) -> SRow
    decreases r,
{
    match r {
        SRow::Ext(l, t, rest) => ins(Entry::Ext(l, canon_typ(*t)), canon_row(*rest)),
        SRow::Maybe(l, p, t, rest) => {
            let p2 = canon_typ(*p);
            let t2 = canon_typ(*t);
            ins(
                if is_unit(p2) {
                    Entry::Ext(l, t2)
                } else {
                    Entry::Maybe(l, p2, t2)
                },
                canon_row(*rest),
            )
        },
        _ => r,
    }
}

/// `teq` decided soundly, not completely: equal canonical forms. Every pair it accepts is a
/// pair `teq` relates by reordering rows, presence rewrites and congruence.
pub open spec fn teq(t: STyp, t2: STyp) -> bool {
    t == t2 || canon_typ(t) == canon_typ(t2)
}

/// `teqD D T T'`: `teq` of the two normal forms.
pub open spec fn teq_d(d: Denv, t: STyp, t2: STyp) -> bool {
    teq(nf_typ(d, t), nf_typ(d, t2))
}

// ---------------------------------------------------------------------------------------------
// Schemes and contexts
// ---------------------------------------------------------------------------------------------

pub open spec fn ftv_sch(s: SScheme) -> Set<Atom> {
    ftv_typ(s.body).difference(s.tq)
}

pub open spec fn frv_sch(s: SScheme) -> Set<Atom> {
    frv_typ(s.body).difference(s.rq)
}

pub open spec fn dom(g: Ctx) -> Set<Atom>
    decreases g.len(),
{
    if g.len() == 0 {
        Set::empty()
    } else {
        Set::empty().insert(g[0].0).union(dom(g.drop_first()))
    }
}

pub open spec fn ftv_ctx(g: Ctx) -> Set<Atom>
    decreases g.len(),
{
    if g.len() == 0 {
        Set::empty()
    } else {
        ftv_sch(g[0].1).union(ftv_ctx(g.drop_first()))
    }
}

pub open spec fn frv_ctx(g: Ctx) -> Set<Atom>
    decreases g.len(),
{
    if g.len() == 0 {
        Set::empty()
    } else {
        frv_sch(g[0].1).union(frv_ctx(g.drop_first()))
    }
}

pub open spec fn uniq(g: Ctx) -> bool {
    forall|i: int, j: int| 0 <= i < j < g.len() ==> #[trigger] g[i].0 != #[trigger] g[j].0
}

pub open spec fn binds(x: Atom, s: SScheme, g: Ctx) -> bool {
    exists|i: int| 0 <= i < g.len() && #[trigger] g[i] == (x, s)
}

/// `(x ~ s) ++ G`.
pub open spec fn cons_ctx(x: Atom, s: SScheme, g: Ctx) -> Ctx {
    seq![(x, s)].add(g)
}

/// `gen G T k rk`: quantifies the variables free in `T` and not in `G`.
pub open spec fn gen_sch(
    g: Ctx,
    t: STyp,
    ks: Seq<(Atom, Sort)>,
    rks: Seq<(Atom, (Sort, Seq<Label>))>,
) -> SScheme {
    SScheme {
        tq: ftv_typ(t).difference(ftv_ctx(g)),
        rq: frv_typ(t).difference(frv_ctx(g)),
        body: t,
        sk: ks,
        rk: rks,
    }
}

/// `pin_ctx Tm G`: `G` with a binding that mentions what a `let` keeps monomorphic. Only the
/// variables of the extended context matter to `gen`, never its names.
pub open spec fn pin_ctx(tm: STyp, g: Ctx) -> Ctx {
    cons_ctx(0, sch_mono(tm), g)
}

/// `vinst D s cs cr`: the maps move only quantified variables, each image has its variable's sort
/// or row kind and is locally closed.
pub open spec fn vinst(
    d: Denv,
    s: SScheme,
    cs: Seq<(Atom, STyp)>,
    cr: Seq<(Atom, SRow)>,
) -> bool {
    &&& forall|i: int| 0 <= i < cs.len() ==> s.tq.contains(#[trigger] cs[i].0)
    &&& forall|i: int| 0 <= i < cr.len() ==> s.rq.contains(#[trigger] cr[i].0)
    &&& forall|a: Atom| s.tq.contains(a) ==> #[trigger] sat(d, sortfn_of(s.sk, a), tsub_of(cs, a))
    &&& forall|r: Atom| s.rq.contains(r) ==> #[trigger] rkok(d, rkfn_of(s.rk, r), rsub_of(cr, r))
    &&& forall|i: int| 0 <= i < cs.len() ==> lct(0, #[trigger] cs[i].1)
    &&& forall|i: int| 0 <= i < cr.len() ==> lcr(0, #[trigger] cr[i].1)
}

// ---------------------------------------------------------------------------------------------
// Terms
// ---------------------------------------------------------------------------------------------

pub open spec fn kind_ring(o: Bop) -> bool {
    o == Bop::Add || o == Bop::Sub || o == Bop::Mul
}

pub open spec fn kind_whole(o: Bop) -> bool {
    o == Bop::FDiv || o == Bop::Rem
}

pub open spec fn kind_cmp(o: Bop) -> bool {
    o == Bop::Lt || o == Bop::Lte || o == Bop::Gt || o == Bop::Gte || o == Bop::Eq || o == Bop::Ne
}

/// `bin_sig D o A B R`.
pub open spec fn bin_sig(d: Denv, o: Bop, a: STyp, b: STyp, r: STyp) -> bool {
    ((kind_ring(o) || kind_whole(o)) && a == b && r == a && sat(d, Sort::Numeric, a)) || (o
        == Bop::Div && a == b && r == a && sat(d, Sort::Quot, a)) || (kind_cmp(o) && a == b && r
        == STyp::Bool && sat(d, Sort::Eq, a))
}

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

// ---------------------------------------------------------------------------------------------
// Rows
// ---------------------------------------------------------------------------------------------

/// `rmf`: the first `l` of a row, its type and the row without it.
pub open spec fn rmf(l: Label, r: SRow) -> Option<(STyp, SRow)>
    decreases r,
{
    match r {
        SRow::Ext(l2, t, rest) => if l == l2 {
            Some((*t, *rest))
        } else {
            match rmf(l, *rest) {
                Some((t0, r0)) => Some((t0, SRow::Ext(l2, t, Box::new(r0)))),
                None => None,
            }
        },
        SRow::Maybe(l2, p, t, rest) => if l == l2 {
            if is_unit(*p) {
                Some((*t, *rest))
            } else {
                None
            }
        } else {
            match rmf(l, *rest) {
                Some((t0, r0)) => Some((t0, SRow::Maybe(l2, p, t, Box::new(r0)))),
                None => None,
            }
        },
        _ => None,
    }
}

pub open spec fn rm(l: Label, r: SRow, t: STyp, r2: SRow) -> bool {
    rmf(l, r) == Some((t, r2))
}

/// The row with `rt` for its empty tail.
pub open spec fn row_tail_with(r: SRow, rt: SRow) -> SRow
    decreases r,
{
    match r {
        SRow::Empty => rt,
        SRow::Var(_) => r,
        SRow::Ext(l, t, rest) => SRow::Ext(l, t, Box::new(row_tail_with(*rest, rt))),
        SRow::Maybe(l, p, t, rest) => SRow::Maybe(l, p, t, Box::new(row_tail_with(*rest, rt))),
    }
}

/// `exists Rr, unroll_eq n T (Arrow (Record Rs) Rr)`, read as `T` after at most `n` unrollings of
/// a leading `mu`, a function from the receiver up to `teq`. It implies the relation.
pub open spec fn unroll_receiver(n: nat, t: STyp, rs: SRow) -> bool
    decreases n,
{
    match t {
        STyp::Arrow(a, _) => teq(*a, STyp::Record(Box::new(rs))),
        STyp::Mu(b) => n > 0 && unroll_receiver((n - 1) as nat, open_typ(0, t, *b), rs),
        _ => false,
    }
}

/// `meths_shared Rs fs R`: each method field of `fs` is a function of the receiver `Rs`.
pub open spec fn meths_shared(rs: SRow, fs: SFields, r: SRow) -> bool
    decreases fs,
{
    match fs {
        SFields::Nil => r == SRow::Empty,
        SFields::Cons(l, _, rest) => match r {
            SRow::Ext(l2, _, r2) => l == l2 && meths_shared(rs, *rest, *r2),
            _ => false,
        },
        SFields::Meth(l, _, rest) => match r {
            SRow::Ext(l2, t, r2) => l == l2 && (exists|n: nat| unroll_receiver(n, *t, rs))
                && meths_shared(rs, *rest, *r2),
            _ => false,
        },
    }
}

// ---------------------------------------------------------------------------------------------
// Tag groups
// ---------------------------------------------------------------------------------------------

/// `spine Ts`: `(T0) -> (T1) -> ... -> Unit`.
pub open spec fn spine(ts: Seq<STyp>) -> STyp
    decreases ts.len(),
{
    if ts.len() == 0 {
        STyp::Unit
    } else {
        STyp::Arrow(Box::new(ts[0]), Box::new(spine(ts.drop_first())))
    }
}

pub open spec fn slot_ty(w: SGdecl, ts: Seq<STyp>, c: nat) -> STyp {
    if c == 0 {
        STyp::Grp(w, Box::new(spine(ts)))
    } else if c == 1 {
        STyp::Int
    } else if c == 2 {
        STyp::Float
    } else if c == 3 {
        STyp::Bool
    } else if c == 4 {
        STyp::Unit
    } else if c == 5 {
        STyp::String
    } else if c - 6 < ts.len() {
        ts[c - 6]
    } else {
        STyp::Unit
    }
}

pub open spec fn slots_row(w: SGdecl, ts: Seq<STyp>, i: Label, cs: Seq<nat>) -> SRow
    decreases cs.len(),
{
    if cs.len() == 0 {
        SRow::Empty
    } else {
        SRow::Ext(
            i,
            Box::new(slot_ty(w, ts, cs[0])),
            Box::new(slots_row(w, ts, i + 1, cs.drop_first())),
        )
    }
}

pub open spec fn payload_ty(w: SGdecl, ts: Seq<STyp>, cs: Seq<nat>) -> STyp {
    if cs.len() == 0 {
        STyp::Unit
    } else {
        STyp::Record(Box::new(slots_row(w, ts, 0, cs)))
    }
}

/// The payload type of tag `tg` of `w` at the parameters `ts`.
pub open spec fn tag_payload(w: SGdecl, ts: Seq<STyp>, tg: nat) -> STyp {
    if tg < w.tags.len() {
        payload_ty(w, ts, w.tags[tg as int])
    } else {
        STyp::Unit
    }
}

pub open spec fn arms_idx(ars: SArms) -> Seq<nat>
    decreases ars,
{
    match ars {
        SArms::Cons(tg, _, rest) => seq![tg].add(arms_idx(*rest)),
        _ => Seq::empty(),
    }
}

pub open spec fn arms_has_else(ars: SArms) -> bool
    decreases ars,
{
    match ars {
        SArms::Nil => false,
        SArms::Else(_) => true,
        SArms::Cons(_, _, rest) => arms_has_else(*rest),
    }
}

/// A well-formed match names each tag at most once, only tags of its group, and either has an
/// else or names them all.
pub open spec fn arms_wf(w: SGdecl, ars: SArms) -> bool {
    &&& arms_idx(ars).no_duplicates()
    &&& forall|i: int| 0 <= i < arms_idx(ars).len() ==> #[trigger] arms_idx(ars)[i] < w.tags.len()
    &&& (arms_has_else(ars) || forall|tg: nat|
        tg < w.tags.len() ==> #[trigger] arms_idx(ars).contains(tg))
}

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
