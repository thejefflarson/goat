//! Sorts, kinds, schemes and contexts, and the decidable side conditions of `vtyping`: sorting,
//! conversion, row removal, method receivers and tag groups.

use super::*;
use vstd::prelude::*;
use vstd::seq_lib::*;

verus! {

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

/// `scheme`, with the sort and row kind of each quantified variable as the lists
/// (`csort`, `crkind`) that `sortfn_of` and `rkfn_of` read.
pub struct SScheme {
    pub tq: Set<Atom>,
    pub rq: Set<Atom>,
    pub body: STyp,
    pub sk: Seq<(Atom, Sort)>,
    pub rk: Seq<(Atom, RKind)>,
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

pub open spec fn rkfn_of(c: Seq<(Atom, RKind)>, r: Atom) -> RKind {
    match lookup(c, r) {
        Some(k) => k,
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
    rks: Seq<(Atom, RKind)>,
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
// Equality with recursive types unrolled (`proofs/Calculus/ConvEqCheck.v`)
// ---------------------------------------------------------------------------------------------

/// `hnf T H`, at `n` unrollings: `T` unrolls through its leading `mu`s to `H`, which is not one.
pub open spec fn hnf_in(n: nat, t: STyp, h: STyp) -> bool
    decreases n,
{
    match t {
        STyp::Mu(b) => n > 0 && hnf_in((n - 1) as nat, open_typ(0, t, *b), h),
        _ => t == h,
    }
}

pub open spec fn hnf(t: STyp, h: STyp) -> bool {
    exists|n: nat| hnf_in(n, t, h)
}

/// The heads of the two sides of a pair.
pub open spec fn heads(p: (STyp, STyp), h: STyp, k: STyp) -> bool {
    hnf(p.0, h) && hnf(p.1, k)
}

/// `agree D V a b`.
pub open spec fn agree(d: Denv, v: Seq<(STyp, STyp)>, a: STyp, b: STyp) -> bool {
    teq_d(d, a, b) || v.contains((a, b))
}

/// `row_pw (agree D V)`: two rows entry for entry.
pub open spec fn row_pw(d: Denv, v: Seq<(STyp, STyp)>, r: SRow, s: SRow) -> bool
    decreases r,
{
    match (r, s) {
        (SRow::Empty, SRow::Empty) => true,
        (SRow::Var(a), SRow::Var(b)) => a == b,
        (SRow::Ext(l, t, more), SRow::Ext(m, u, other)) => l == m && agree(d, v, *t, *u) && row_pw(
            d,
            v,
            *more,
            *other,
        ),
        (SRow::Maybe(l, p, t, more), SRow::Maybe(m, q, u, other)) => l == m && agree(d, v, *p, *q)
            && agree(d, v, *t, *u) && row_pw(d, v, *more, *other),
        _ => false,
    }
}

/// `hmatch (agree D V)`: one head against another.
pub open spec fn hmatch(d: Denv, v: Seq<(STyp, STyp)>, x: STyp, y: STyp) -> bool {
    match (x, y) {
        (STyp::Int, STyp::Int) => true,
        (STyp::Float, STyp::Float) => true,
        (STyp::Bool, STyp::Bool) => true,
        (STyp::Unit, STyp::Unit) => true,
        (STyp::String, STyp::String) => true,
        (STyp::Var(a), STyp::Var(b)) => a == b,
        (STyp::Bvar(i), STyp::Bvar(j)) => i == j,
        (STyp::Arrow(a, b), STyp::Arrow(c, e)) => agree(d, v, *a, *c) && agree(d, v, *b, *e),
        (STyp::Grp(w, a), STyp::Grp(u, b)) => w == u && agree(d, v, *a, *b),
        (STyp::Record(r), STyp::Record(s)) => row_pw(d, v, *r, *s),
        _ => false,
    }
}

/// `canon_head D H`: a head as it is compared.
pub open spec fn canon_head(d: Denv, h: STyp) -> STyp {
    canon_typ(nf_typ(d, h))
}

pub open spec fn heads_match(d: Denv, v: Seq<(STyp, STyp)>, p: (STyp, STyp)) -> bool {
    exists|h: STyp, k: STyp| #[trigger]
        heads(p, h, k) && hmatch(d, v, canon_head(d, h), canon_head(d, k))
}

/// `checked D V`.
pub open spec fn checked(d: Denv, v: Seq<(STyp, STyp)>) -> bool {
    forall|i: int| 0 <= i < v.len() ==> heads_match(d, v, #[trigger] v[i])
}

/// The premises of `V_Conv`, at some pairs.
pub open spec fn converts(d: Denv, a: STyp, b: STyp) -> bool {
    exists|v: Seq<(STyp, STyp)>| checked(d, v) && #[trigger] agree(d, v, a, b)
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
    rks: Seq<(Atom, RKind)>,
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
// Sorts, kinds and conversion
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

/// A method's parameter is the receiver `rs` up to `teq`, as written or unrolled once from a `mu`.
pub open spec fn receives(a: STyp, rs: SRow) -> bool {
    match a {
        STyp::Mu(b) => teq(open_typ(0, a, *b), STyp::Record(Box::new(rs))),
        _ => teq(a, STyp::Record(Box::new(rs))),
    }
}

/// `exists m Rr, unroll_eq m T (Arrow (Record Rs) Rr)`, read as `T` after at most `n` unrollings of
/// a leading `mu`, a function whose parameter `receives` the row. It implies the relation.
pub open spec fn unroll_receiver(n: nat, t: STyp, rs: SRow) -> bool
    decreases n,
{
    match t {
        STyp::Arrow(a, _) => receives(*a, rs),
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

} // verus!
