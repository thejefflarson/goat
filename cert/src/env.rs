//! Sorts, kinding environments, schemes, and the decidable side conditions of `vtyping`
//! (`proofs/GoatDefs.v`): `sat`, `rlacksD`, `rkok`, `bin_sig`, `rm`, conversion, tag payloads.
//!
//! The types sit inside `verus!` so the verified checker can name them; `view.rs` gives each its
//! twin in `spec.rs`. The decision procedures are plain Rust until their rules are verified.

use crate::model::*;
use crate::syntax::*;
#[cfg(verus_keep_ghost)]
use crate::{spec, view::*};
use std::collections::BTreeSet;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sort {
    Any,
    Eq,
    Numeric,
    Literal,
    Quot,
}

/// A row variable's kind: the sort its fields must satisfy, and the labels it lacks.
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub struct RKind {
    pub sort: Sort,
    pub lacks: Vec<Label>,
}

/// A kinding environment: a total map that is `Any` outside a finite support. A later entry for
/// an atom overrides an earlier one.
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Default))]
pub struct Denv {
    pub sorts: Vec<(Atom, Sort)>,
    pub rks: Vec<(Atom, RKind)>,
}

impl Denv {
    pub fn new() -> (r: Denv)
        ensures
            r@ == spec::d_any(),
    {
        let r = Denv { sorts: Vec::new(), rks: Vec::new() };
        proof {
            assert(r@.sorts =~= spec::d_any().sorts);
            assert(r@.rks =~= spec::d_any().rks);
        }
        r
    }
}

/// `csort`, `crkind`: the sorts and row kinds a generalization chooses, as lists whose first
/// entry for a variable wins and whose other variables are `Any`.
pub type CSort = Vec<(Atom, Sort)>;

pub type CRKind = Vec<(Atom, (Sort, Vec<Label>))>;

/// A type scheme: quantified type and row variables over a body, with the sort and row kind of
/// each quantified variable (`Any` where absent).
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Scheme {
    pub tq: BTreeSet<Atom>,
    pub rq: BTreeSet<Atom>,
    pub body: Typ,
    pub sk: CSort,
    pub rk: CRKind,
}

impl Scheme {
    pub fn mono(t: Typ) -> (s: Scheme)
        ensures
            s@ == spec::sch_mono(t@),
    {
        let s = Scheme {
            tq: set_new(),
            rq: set_new(),
            body: t,
            sk: Vec::new(),
            rk: Vec::new(),
        };
        proof {
            lemma_nat_set_empty();
            assert(s@.sk =~= spec::sch_mono(t@).sk);
            assert(s@.rk =~= spec::sch_mono(t@).rk);
        }
        s
    }
}

impl RKind {
    pub fn any() -> (r: RKind)
        ensures
            r@ == spec::rk_any(),
    {
        let r = RKind { sort: Sort::Any, lacks: Vec::new() };
        proof {
            assert(r@.lacks =~= spec::rk_any().lacks);
        }
        r
    }
}

impl Sort {
    /// The derived `==`.
    pub fn is(self, other: Sort) -> (r: bool)
        ensures
            r == (self == other),
    {
        matches!(
            (self, other),
            (Sort::Any, Sort::Any) | (Sort::Eq, Sort::Eq) | (Sort::Numeric, Sort::Numeric) | (
                Sort::Literal,
                Sort::Literal,
            ) | (Sort::Quot, Sort::Quot)
        )
    }
}

/// A variable of sort `k'` may stand wherever one of sort `k` is asked.
pub fn finer(k1: Sort, k: Sort) -> (r: bool)
    ensures
        r == spec::finer(k1@, k@),
{
    k1.is(k) || k.is(Sort::Any) || (k1.is(Sort::Literal) && !k.is(Sort::Quot)) || (k1.is(
        Sort::Numeric,
    ) && k.is(Sort::Eq)) || (k1.is(Sort::Quot) && (k.is(Sort::Numeric) || k.is(Sort::Eq)))
}

/// The first entry for `a`, as `Sort::Any` if none.
pub fn sortfn(ks: &CSort, a: Atom) -> (r: Sort)
    ensures
        r@ == spec::sortfn_of(csort_view(ks@), a as nat),
{
    proof {
        assert(ks@.skip(0) =~= ks@);
    }
    let mut i = 0;
    while i < ks.len()
        invariant
            i <= ks.len(),
            forall|j: int| 0 <= j < i ==> ks@[j].0 != a,
            spec::sortfn_of(csort_view(ks@), a as nat) == spec::sortfn_of(
                csort_view(ks@.skip(i as int)),
                a as nat,
            ),
        decreases ks.len() - i,
    {
        proof {
            lemma_lookup_step(csort_view(ks@.skip(i as int)), a as nat);
            assert(csort_view(ks@.skip(i as int)).drop_first() =~= csort_view(ks@.skip(i as int + 1)));
        }
        if ks[i].0 == a {
            return ks[i].1;
        }
        i += 1;
    }
    Sort::Any
}

pub fn rkfn(rks: &CRKind, r: Atom) -> (k: RKind)
    ensures
        k@ == spec::rkfn_of(crkind_view(rks@), r as nat),
{
    proof {
        assert(rks@.skip(0) =~= rks@);
    }
    let mut i = 0;
    while i < rks.len()
        invariant
            i <= rks.len(),
            forall|j: int| 0 <= j < i ==> rks@[j].0 != r,
            spec::rkfn_of(crkind_view(rks@), r as nat) == spec::rkfn_of(
                crkind_view(rks@.skip(i as int)),
                r as nat,
            ),
        decreases rks.len() - i,
    {
        proof {
            lemma_lookup_step(crkind_view(rks@.skip(i as int)), r as nat);
            assert(crkind_view(rks@.skip(i as int)).drop_first() =~= crkind_view(rks@.skip(i as int + 1)));
        }
        if rks[i].0 == r {
            let ghost lk = rks@[i as int].1.1@;
            return RKind { sort: rks[i].1.0, lacks: rks[i].1.1.clone() };
        }
        i += 1;
    }
    RKind::any()
}

impl Denv {
    /// The index of the last sort entry for `a`.
    fn find_sort(&self, a: Atom) -> (r: Option<usize>)
        ensures
            match r {
                Some(i) => i < self.sorts.len() && last_sort(self.sorts@, a as nat) == self.sorts@[i as int].1@,
                None => last_sort(self.sorts@, a as nat) == spec::Sort::Any,
            },
    {
        proof {
            assert(self.sorts@.take(self.sorts@.len() as int) =~= self.sorts@);
        }
        let mut i = self.sorts.len();
        while i > 0
            invariant
                i <= self.sorts.len(),
                last_sort(self.sorts@, a as nat) == last_sort(self.sorts@.take(i as int), a as nat),
            decreases i,
        {
            i -= 1;
            proof {
                assert(self.sorts@.take(i as int + 1).last() == self.sorts@[i as int]);
                assert(self.sorts@.take(i as int + 1).drop_last() =~= self.sorts@.take(i as int));
            }
            if self.sorts[i].0 == a {
                return Some(i);
            }
        }
        None
    }

    pub fn sort(&self, a: Atom) -> (r: Sort)
        ensures
            r@ == self@.sort(a as nat),
    {
        match self.find_sort(a) {
            Some(i) => self.sorts[i].1,
            None => Sort::Any,
        }
    }

    fn find_rk(&self, r: Atom) -> (o: Option<usize>)
        ensures
            match o {
                Some(i) => i < self.rks.len() && last_rk(self.rks@, r as nat) == self.rks@[i as int].1@,
                None => last_rk(self.rks@, r as nat) == spec::rk_any(),
            },
    {
        proof {
            assert(self.rks@.take(self.rks@.len() as int) =~= self.rks@);
        }
        let mut i = self.rks.len();
        while i > 0
            invariant
                i <= self.rks.len(),
                last_rk(self.rks@, r as nat) == last_rk(self.rks@.take(i as int), r as nat),
            decreases i,
        {
            i -= 1;
            proof {
                assert(self.rks@.take(i as int + 1).last() == self.rks@[i as int]);
                assert(self.rks@.take(i as int + 1).drop_last() =~= self.rks@.take(i as int));
            }
            if self.rks[i].0 == r {
                return Some(i);
            }
        }
        None
    }

    pub fn rk_sort(&self, r: Atom) -> (s: Sort)
        ensures
            s@ == self@.rk(r as nat).sort,
    {
        match self.find_rk(r) {
            Some(i) => self.rks[i].1.sort,
            None => Sort::Any,
        }
    }

    pub fn rk_lacks(&self, r: Atom, l: Label) -> (b: bool)
        ensures
            b == spec::rk_lacks(self@.rk(r as nat), l as nat),
    {
        match self.find_rk(r) {
            Some(i) => {
                let k = &self.rks[i].1;
                proof {
                    assert(self@.rk(r as nat) == k@);
                }
                let mut j = 0;
                while j < k.lacks.len()
                    invariant
                        j <= k.lacks.len(),
                        self@.rk(r as nat) == k@,
                        forall|m: int| 0 <= m < j ==> k.lacks@[m] != l,
                    decreases k.lacks.len() - j,
                {
                    if k.lacks[j] == l {
                        proof {
                            let sv = slots_view(k.lacks@);
                            assert(sv[j as int] == l as nat);
                            assert(sv.contains(l as nat));
                        }
                        return true;
                    }
                    j += 1;
                }
                proof {
                    assert(!slots_view(k.lacks@).contains(l as nat)) by {
                        if slots_view(k.lacks@).contains(l as nat) {
                            let m = choose|m: int| 0 <= m < slots_view(k.lacks@).len() && slots_view(k.lacks@)[m] == l as nat;
                            assert(k.lacks@[m] == l);
                        }
                    }
                }
                false
            },
            None => false,
        }
    }
}

/// `sat D k T`: `T` may stand where a variable of sort `k` stands.
pub fn sat(d: &Denv, k: Sort, t: &Typ) -> (r: bool)
    ensures
        r ==> spec::sat(d@, k@, t@),
    decreases t,
{
    match t {
        Typ::Int => !k.is(Sort::Quot),
        Typ::Float => true,
        Typ::Var(a) => finer(d.sort(*a), k),
        Typ::Record(r) => match k {
            Sort::Any => true,
            Sort::Eq | Sort::Numeric | Sort::Quot => rsat(d, k, r),
            Sort::Literal => false,
        },
        Typ::String | Typ::Bool | Typ::Unit | Typ::Bvar(_) => k.is(Sort::Any) || k.is(Sort::Eq),
        Typ::Mu(b) => match k {
            Sort::Any => true,
            Sort::Eq => sat(d, Sort::Eq, b),
            _ => false,
        },
        Typ::Grp(w, a) => match k {
            Sort::Any => true,
            Sort::Eq => spine_sat(d, w, 0, a),
            _ => false,
        },
        Typ::Arrow(..) => k.is(Sort::Any),
    }
}

pub fn rsat(d: &Denv, k: Sort, r: &Row) -> (x: bool)
    ensures
        x ==> spec::rsat(d@, k@, r@),
    decreases r,
{
    match r {
        Row::Empty => true,
        Row::Ext(_, t, rest) => sat(d, k, t) && rsat(d, k, rest),
        Row::Var(v) => finer(d.rk_sort(*v), k),
        Row::Maybe(_, p, t, rest) => (is_abs(p) || sat(d, k, t)) && rsat(d, k, rest),
    }
}

/// Does some tag of the group use the slot code `code`?
fn tags_use(tags: &Vec<Vec<u32>>, code: u32) -> (r: bool)
    ensures
        r == exists|i: int| 0 <= i < tags@.len() && #[trigger] slots_view(tags@[i]@).contains(code as nat),
{
    let mut i = 0;
    while i < tags.len()
        invariant
            i <= tags.len(),
            forall|j: int| 0 <= j < i ==> !slots_view(#[trigger] tags@[j]@).contains(code as nat),
        decreases tags.len() - i,
    {
        let mut m = 0;
        while m < tags[i].len()
            invariant
                i < tags.len(),
                m <= tags@[i as int]@.len(),
                forall|n: int| 0 <= n < m ==> tags@[i as int]@[n] != code,
            decreases tags@[i as int]@.len() - m,
        {
            if tags[i][m] == code {
                proof {
                    let sv = slots_view(tags@[i as int]@);
                    assert(sv[m as int] == code as nat);
                    assert(sv.contains(code as nat));
                    assert(0 <= i < tags@.len() && slots_view(tags@[i as int]@).contains(code as nat));
                }
                return true;
            }
            m += 1;
        }
        proof {
            assert(!slots_view(tags@[i as int]@).contains(code as nat)) by {
                if slots_view(tags@[i as int]@).contains(code as nat) {
                    let n = choose|n: int| 0 <= n < slots_view(tags@[i as int]@).len() && slots_view(tags@[i as int]@)[n] == code as nat;
                    assert(tags@[i as int]@[n] == code);
                }
            }
        }
        i += 1;
    }
    false
}

fn spine_sat(d: &Denv, w: &Gdecl, j: u32, a: &Typ) -> (r: bool)
    ensures
        r ==> spec::spine_sat(d@, w@, j as nat, a@),
    decreases a,
{
    match a {
        Typ::Arrow(t, rest) => {
            if j > u32::MAX - 7 {
                return false;
            }
            let used = tags_use(&w.tags, 6 + j);
            (!used || sat(d, Sort::Eq, t)) && spine_sat(d, w, j + 1, rest)
        },
        Typ::Unit => true,
        _ => false,
    }
}

/// `rlacksD D l R`: the row has no field labeled `l`; a row variable lacks what `D` says, and an
/// absent entry is no field.
pub fn rlacks_d(d: &Denv, l: Label, r: &Row) -> (x: bool)
    ensures
        x == spec::rlacks_d(d@, l as nat, r@),
    decreases r,
{
    match r {
        Row::Empty => true,
        Row::Var(v) => d.rk_lacks(*v, l),
        Row::Ext(l2, _, rest) => l != *l2 && rlacks_d(d, l, rest),
        Row::Maybe(l2, p, _, rest) => {
            if l == *l2 {
                is_abs(p) && rlacks_d(d, l, rest)
            } else {
                rlacks_d(d, l, rest)
            }
        },
    }
}

/// A row has a kind in `D`: it satisfies the sort and lacks the labels.
pub fn rkok(d: &Denv, k: &RKind, r: &Row) -> (x: bool)
    ensures
        x ==> spec::rkok(d@, k@, r@),
{
    if !rsat(d, k.sort, r) {
        return false;
    }
    let mut i = 0;
    while i < k.lacks.len()
        invariant
            i <= k.lacks.len(),
            forall|m: int| 0 <= m < i ==> spec::rlacks_d(d@, k.lacks@[m] as nat, r@),
        decreases k.lacks.len() - i,
    {
        if !rlacks_d(d, k.lacks[i], r) {
            return false;
        }
        i += 1;
    }
    proof {
        assert forall|l: nat| #[trigger] spec::rk_lacks(k@, l) implies spec::rlacks_d(d@, l, r@) by {
            let m = choose|m: int| 0 <= m < slots_view(k.lacks@).len() && slots_view(k.lacks@)[m] == l;
            assert(k.lacks@[m] as nat == l);
        }
    }
    true
}

/// `bin_sig D o A B R`: the operator's signature at these operand types.
pub fn bin_sig(d: &Denv, o: Bop, a: &Typ, b: &Typ) -> (r: Option<Typ>)
    ensures
        match r {
            Some(t) => spec::bin_sig(d@, o@, a@, b@, t@),
            None => true,
        },
{
    match o {
        Bop::Add | Bop::Sub | Bop::Mul | Bop::FDiv | Bop::Rem => if a.same(b) && sat(
            d,
            Sort::Numeric,
            a,
        ) {
            Some(a.clone())
        } else {
            None
        },
        Bop::Div => if a.same(b) && sat(d, Sort::Quot, a) {
            Some(a.clone())
        } else {
            None
        },
        Bop::Lt | Bop::Lte | Bop::Gt | Bop::Gte | Bop::Eq | Bop::Ne => if a.same(b) && sat(
            d,
            Sort::Eq,
            b,
        ) {
            Some(Typ::Bool)
        } else {
            None
        },
    }
}

pub fn rkok_list(d: &Denv, rk: &CRKind, r: Atom, row: &Row) -> (x: bool)
    ensures
        x ==> spec::rkok(d@, spec::rkfn_of(crkind_view(rk@), r as nat), row@),
{
    let k = rkfn(rk, r);
    rkok(d, &k, row)
}

pub fn clone_csort(ks: &CSort) -> (r: CSort)
    ensures
        csort_view(r@) == csort_view(ks@),
{
    let mut r = Vec::new();
    let mut i = 0;
    while i < ks.len()
        invariant
            i <= ks.len(),
            r@ == ks@.subrange(0, i as int),
        decreases ks.len() - i,
    {
        r.push(ks[i]);
        proof {
            assert(ks@.subrange(0, i as int + 1) =~= ks@.subrange(0, i as int).push(ks@[i as int]));
        }
        i += 1;
    }
    proof {
        assert(r@ =~= ks@);
    }
    r
}

pub fn clone_crkind(rks: &CRKind) -> (r: CRKind)
    ensures
        crkind_view(r@) == crkind_view(rks@),
{
    let mut r: CRKind = Vec::new();
    let mut i = 0;
    while i < rks.len()
        invariant
            i <= rks.len(),
            r@.len() == i,
            forall|j: int|
                0 <= j < i ==> r@[j].0 == rks@[j].0 && r@[j].1.0 == rks@[j].1.0 && r@[j].1.1@
                    == rks@[j].1.1@,
        decreases rks.len() - i,
    {
        r.push((rks[i].0, (rks[i].1.0, rks[i].1.1.clone())));
        i += 1;
    }
    proof {
        assert(crkind_view(r@) =~= crkind_view(rks@));
    }
    r
}

/// `gen_env D Vt Vr ks rks`: `D` with the quantified variables at the chosen sorts and kinds.
pub fn gen_env(
    d: &Denv,
    vt: &BTreeSet<Atom>,
    vr: &BTreeSet<Atom>,
    ks: &CSort,
    rks: &CRKind,
) -> (r: Denv)
    ensures
        r@ == spec::gen_env(
            d@,
            nat_set(vt@),
            nat_set(vr@),
            csort_view(ks@),
            crkind_view(rks@),
        ),
{
    broadcast use Set::lemma_map_contains;

    let mut sorts = Vec::new();
    let mut j = 0;
    while j < d.sorts.len()
        invariant
            j <= d.sorts.len(),
            sorts@ == d.sorts@.subrange(0, j as int),
        decreases d.sorts.len() - j,
    {
        sorts.push(d.sorts[j]);
        proof {
            assert(d.sorts@.subrange(0, j as int + 1) =~= d.sorts@.subrange(0, j as int).push(d.sorts@[j as int]));
        }
        j += 1;
    }
    let mut rk_list: Vec<(Atom, RKind)> = Vec::new();
    let mut j = 0;
    while j < d.rks.len()
        invariant
            j <= d.rks.len(),
            rk_list@.len() == j,
            forall|k: int|
                0 <= k < j ==> rk_list@[k].0 == d.rks@[k].0 && rk_list@[k].1@ == d.rks@[k].1@,
        decreases d.rks.len() - j,
    {
        let k = RKind { sort: d.rks[j].1.sort, lacks: d.rks[j].1.lacks.clone() };
        rk_list.push((d.rks[j].0, k));
        j += 1;
    }
    proof {
        assert(sorts@ =~= d.sorts@);
        assert forall|a: nat| last_rk(rk_list@, a) == last_rk(d.rks@, a) by {
            lemma_last_rk_ext(rk_list@, d.rks@, a);
        }
    }
    let ts = set_items(vt);
    let mut i = 0;
    while i < ts.len()
        invariant
            i <= ts.len(),
            forall|a: nat|
                #[trigger] last_sort(sorts@, a) == if exists|j: int|
                    0 <= j < i && #[trigger] ts@[j] as nat == a {
                    spec::sortfn_of(csort_view(ks@), a)
                } else {
                    last_sort(d.sorts@, a)
                },
        decreases ts.len() - i,
    {
        let a = ts[i];
        let k = sortfn(ks, a);
        let ghost before = sorts@;
        sorts.push((a, k));
        proof {
            assert forall|b: nat| #[trigger] last_sort(sorts@, b) == if exists|j: int|
                0 <= j < i + 1 && #[trigger] ts@[j] as nat == b {
                spec::sortfn_of(csort_view(ks@), b)
            } else {
                last_sort(d.sorts@, b)
            } by {
                lemma_last_sort_push(before, (a, k), b);
                if b == a as nat {
                    assert(ts@[i as int] as nat == b);
                } else {
                    if exists|j: int| 0 <= j < i + 1 && #[trigger] ts@[j] as nat == b {
                        let j = choose|j: int| 0 <= j < i + 1 && #[trigger] ts@[j] as nat == b;
                        assert(j < i);
                    }
                }
            }
        }
        i += 1;
    }
    let rs = set_items(vr);
    let mut i = 0;
    while i < rs.len()
        invariant
            i <= rs.len(),
            forall|a: nat|
                #[trigger] last_rk(rk_list@, a) == if exists|j: int|
                    0 <= j < i && #[trigger] rs@[j] as nat == a {
                    spec::rkfn_of(crkind_view(rks@), a)
                } else {
                    last_rk(d.rks@, a)
                },
        decreases rs.len() - i,
    {
        let a = rs[i];
        let k = rkfn(rks, a);
        let ghost before = rk_list@;
        rk_list.push((a, k));
        proof {
            assert forall|b: nat| #[trigger] last_rk(rk_list@, b) == if exists|j: int|
                0 <= j < i + 1 && #[trigger] rs@[j] as nat == b {
                spec::rkfn_of(crkind_view(rks@), b)
            } else {
                last_rk(d.rks@, b)
            } by {
                lemma_last_rk_push(before, (a, k), b);
                if b == a as nat {
                    assert(rs@[i as int] as nat == b);
                } else {
                    if exists|j: int| 0 <= j < i + 1 && #[trigger] rs@[j] as nat == b {
                        let j = choose|j: int| 0 <= j < i + 1 && #[trigger] rs@[j] as nat == b;
                        assert(j < i);
                    }
                }
            }
        }
        i += 1;
    }
    let out = Denv { sorts, rks: rk_list };
    proof {
        let g = spec::gen_env(d@, nat_set(vt@), nat_set(vr@), csort_view(ks@), crkind_view(rks@));
        assert forall|a: nat| out@.sorts[a] == g.sorts[a] by {
            if nat_set(vt@).contains(a) {
                let x = choose|x: u32| vt@.contains(x) && x as nat == a;
                assert(ts@.contains(x));
                let j = choose|j: int| 0 <= j < ts@.len() && ts@[j] == x;
                assert(exists|j: int| 0 <= j < ts@.len() && #[trigger] ts@[j] as nat == a);
            } else {
                if exists|j: int| 0 <= j < ts@.len() && #[trigger] ts@[j] as nat == a {
                    let j = choose|j: int| 0 <= j < ts@.len() && #[trigger] ts@[j] as nat == a;
                    assert(ts@.contains(ts@[j]));
                    assert(vt@.contains(ts@[j]));
                    assert(nat_set(vt@).contains(ts@[j] as nat));
                }
            }
        }
        assert forall|a: nat| out@.rks[a] == g.rks[a] by {
            if nat_set(vr@).contains(a) {
                let x = choose|x: u32| vr@.contains(x) && x as nat == a;
                assert(rs@.contains(x));
                let j = choose|j: int| 0 <= j < rs@.len() && rs@[j] == x;
                assert(exists|j: int| 0 <= j < rs@.len() && #[trigger] rs@[j] as nat == a);
            } else {
                if exists|j: int| 0 <= j < rs@.len() && #[trigger] rs@[j] as nat == a {
                    let j = choose|j: int| 0 <= j < rs@.len() && #[trigger] rs@[j] as nat == a;
                    assert(rs@.contains(rs@[j]));
                    assert(vr@.contains(rs@[j]));
                    assert(nat_set(vr@).contains(rs@[j] as nat));
                }
            }
        }
        assert(out@.sorts =~= g.sorts);
        assert(out@.rks =~= g.rks);
    }
    out
}

impl Scheme {
    pub fn ftv(&self, out: &mut BTreeSet<Atom>)
        ensures
            nat_set(final(out)@) == nat_set(old(out)@).union(spec::ftv_sch(self@)),
    {
        let mut vars = set_new();
        ftv_typ(&self.body, &mut vars);
        set_add_minus(out, &vars, &self.tq);
        proof {
            lemma_nat_set_empty();
            lemma_nat_set_union(old(out)@, vars@.difference(self.tq@));
            lemma_nat_set_difference(vars@, self.tq@);
            assert(nat_set(vars@) =~= spec::ftv_typ(self.body@));
            assert(nat_set(final(out)@) =~= nat_set(old(out)@).union(spec::ftv_sch(self@)));
        }
    }

    pub fn frv(&self, out: &mut BTreeSet<Atom>)
        ensures
            nat_set(final(out)@) == nat_set(old(out)@).union(spec::frv_sch(self@)),
    {
        let mut vars = set_new();
        frv_typ(&self.body, &mut vars);
        set_add_minus(out, &vars, &self.rq);
        proof {
            lemma_nat_set_empty();
            lemma_nat_set_union(old(out)@, vars@.difference(self.rq@));
            lemma_nat_set_difference(vars@, self.rq@);
            assert(nat_set(vars@) =~= spec::frv_typ(self.body@));
            assert(nat_set(final(out)@) =~= nat_set(old(out)@).union(spec::frv_sch(self@)));
        }
    }
}


// ---------------------------------------------------------------------------------------------
// Conversion
// ---------------------------------------------------------------------------------------------

/// `nfT D T`: drops, from every row of `T` outside a `mu`, each absent entry whose rest `D` says
/// lacks its label (such an entry is no field).
pub fn nf_typ(d: &Denv, t: &Typ) -> (r: Typ)
    ensures
        r@ == spec::nf_typ(d@, t@),
    decreases t,
{
    match t {
        Typ::Arrow(a, b) => Typ::arrow(nf_typ(d, a), nf_typ(d, b)),
        Typ::Record(r) => Typ::record(nf_row(d, r)),
        Typ::Grp(w, a) => Typ::grp(w, nf_typ(d, a)),
        _ => t.clone(),
    }
}

pub fn nf_row(d: &Denv, r: &Row) -> (x: Row)
    ensures
        x@ == spec::nf_row(d@, r@),
    decreases r,
{
    match r {
        Row::Empty | Row::Var(_) => r.clone(),
        Row::Ext(l, t, rest) => Row::ext(*l, nf_typ(d, t), nf_row(d, rest)),
        Row::Maybe(l, p, t, rest) => {
            let rest = nf_row(d, rest);
            if is_abs(p) && rlacks_d(d, *l, &rest) {
                rest
            } else {
                Row::maybe(*l, nf_typ(d, p), nf_typ(d, t), rest)
            }
        },
    }
}

/// A row entry as the canonical form reads it.
pub enum Entry {
    Ext(Label, Typ),
    Maybe(Label, Typ, Typ),
}

fn entry_row(e: Entry, rest: Row) -> (x: Row)
    ensures
        x@ == spec::entry_row(e@, rest@),
{
    match e {
        Entry::Ext(l, t) => Row::ext(l, t, rest),
        Entry::Maybe(l, p, t) => Row::maybe(l, p, t, rest),
    }
}

/// Puts `e` ahead of the first entry of `r` whose label is not smaller, so equal labels keep
/// their order.
fn ins(e: Entry, r: &Row) -> (x: Row)
    ensures
        x@ == spec::ins(e@, r@),
    decreases r,
{
    let label = match &e {
        Entry::Ext(l, _) | Entry::Maybe(l, ..) => *l,
    };
    match r {
        Row::Ext(l2, t, rest) => if *l2 < label {
            Row::ext(*l2, (**t).clone(), ins(e, rest))
        } else {
            entry_row(e, r.clone())
        },
        Row::Maybe(l2, p, t, rest) => if *l2 < label {
            Row::maybe(*l2, (**p).clone(), (**t).clone(), ins(e, rest))
        } else {
            entry_row(e, r.clone())
        },
        _ => entry_row(e, r.clone()),
    }
}

/// A canonical form under `teq`: each row's entries in label order (adjacent entries of distinct
/// labels swap, `req_swap`, `req_swap_em`, `req_swap_mm`; equal labels keep their order), and a
/// present `Maybe` entry written as the field it is (`req_pre`).
fn canon_typ(t: &Typ) -> (x: Typ)
    ensures
        x@ == spec::canon_typ(t@),
    decreases t,
{
    match t {
        Typ::Arrow(a, b) => Typ::arrow(canon_typ(a), canon_typ(b)),
        Typ::Record(r) => Typ::record(canon_row(r)),
        Typ::Mu(b) => Typ::mu(canon_typ(b)),
        Typ::Grp(w, a) => Typ::grp(w, canon_typ(a)),
        _ => t.clone(),
    }
}

fn canon_row(r: &Row) -> (x: Row)
    ensures
        x@ == spec::canon_row(r@),
    decreases r,
{
    match r {
        Row::Ext(l, t, rest) => {
            let t2 = canon_typ(t);
            ins(Entry::Ext(*l, t2), &canon_row(rest))
        },
        Row::Maybe(l, p, t, rest) => {
            let p2 = canon_typ(p);
            let t2 = canon_typ(t);
            let rest2 = canon_row(rest);
            if is_unit(&p2) {
                ins(Entry::Ext(*l, t2), &rest2)
            } else {
                ins(Entry::Maybe(*l, p2, t2), &rest2)
            }
        },
        _ => r.clone(),
    }
}

/// `teq`, decided soundly and not completely: equal canonical forms, which accepts every pair
/// `teq` relates by reordering rows, presence rewrites and congruence.
pub fn teq(t: &Typ, t2: &Typ) -> (r: bool)
    ensures
        r == spec::teq(t@, t2@),
{
    t.same(t2) || canon_typ(t).same(&canon_typ(t2))
}

/// `teqD D T T'`: `teq` of the two normal forms.
pub fn teq_d(d: &Denv, t: &Typ, t2: &Typ) -> (r: bool)
    ensures
        r == spec::teq_d(d@, t@, t2@),
{
    teq(&nf_typ(d, t), &nf_typ(d, t2))
}

/// `rm l R T R'`: the first field `l` of `R` is `T`, and `R'` is `R` without it. A `Maybe` entry
/// is a present `l` only when its presence is `Unit`.
#[allow(clippy::manual_map)]
pub fn rm(l: Label, r: &Row) -> (x: Option<(Typ, Row)>)
    ensures
        match x {
            Some((t, rest)) => spec::rmf(l as nat, r@) == Some((t@, rest@)),
            None => spec::rmf(l as nat, r@) == None::<(spec::STyp, spec::SRow)>,
        },
    decreases r,
{
    match r {
        Row::Empty | Row::Var(_) => None,
        Row::Ext(l2, t, rest) => {
            if l == *l2 {
                Some(((**t).clone(), (**rest).clone()))
            } else {
                match rm(l, rest) {
                    Some((t0, r0)) => Some((t0, Row::ext(*l2, (**t).clone(), r0))),
                    None => None,
                }
            }
        },
        Row::Maybe(l2, p, t, rest) => {
            if l == *l2 {
                if is_unit(p) {
                    Some(((**t).clone(), (**rest).clone()))
                } else {
                    None
                }
            } else {
                match rm(l, rest) {
                    Some((t0, r0)) => Some((t0, Row::maybe(*l2, (**p).clone(), (**t).clone(), r0))),
                    None => None,
                }
            }
        },
    }
}

/// The slot labels of a tag fit a `Label`.
pub open spec fn tag_fits(w: Gdecl, tg: u32) -> bool {
    (tg as usize) >= w.tags@.len() || w.tags@[tg as int]@.len() <= u32::MAX
}

pub fn tag_fits_chk(w: &Gdecl, tg: u32) -> (r: bool)
    ensures
        r == tag_fits(*w, tg),
{
    (tg as usize) >= w.tags.len() || w.tags[tg as usize].len() <= u32::MAX as usize
}

fn slot_ty(w: &Group, ts: &[Typ], c: u32) -> (r: Typ)
    ensures
        r@ == spec::slot_ty((**w)@, typs_view(ts@), c as nat),
{
    match c {
        0 => Typ::grp(w, spine(ts)),
        1 => Typ::Int,
        2 => Typ::Float,
        3 => Typ::Bool,
        4 => Typ::Unit,
        5 => Typ::String,
        _ => {
            let k = (c - 6) as usize;
            if k < ts.len() {
                ts[k].clone()
            } else {
                Typ::Unit
            }
        },
    }
}

/// The slots `cs[j..]` as a closed row labelled by position.
fn slots_from(w: &Group, ts: &[Typ], cs: &Vec<u32>, j: usize) -> (r: Row)
    requires
        j <= cs.len() <= u32::MAX,
    ensures
        r@ == spec::slots_row(
            (**w)@,
            typs_view(ts@),
            j as nat,
            slots_view(cs@).skip(j as int),
        ),
    decreases cs.len() - j,
{
    if j == cs.len() {
        proof {
            assert(slots_view(cs@).skip(j as int) =~= Seq::<nat>::empty());
        }
        return Row::Empty;
    }
    let rest = slots_from(w, ts, cs, j + 1);
    proof {
        let s = slots_view(cs@).skip(j as int);
        assert(s.drop_first() =~= slots_view(cs@).skip(j as int + 1));
        assert(s[0] == cs@[j as int] as nat);
    }
    Row::ext(j as u32, slot_ty(w, ts, cs[j]), rest)
}

/// The payload type of tag `tg` of `w` at the parameters `ts`: `Unit` for a bare tag, otherwise
/// the closed record of its slots labelled by position; a tag outside the group has `Unit`.
pub fn tag_payload(w: &Group, ts: &[Typ], tg: u32) -> (r: Typ)
    requires
        tag_fits(**w, tg),
    ensures
        r@ == spec::tag_payload((**w)@, typs_view(ts@), tg as nat),
{
    if (tg as usize) < w.tags.len() {
        let cs = &w.tags[tg as usize];
        if cs.is_empty() {
            Typ::Unit
        } else {
            proof {
                assert(slots_view(cs@).skip(0) =~= slots_view(cs@));
            }
            Typ::record(slots_from(w, ts, cs, 0))
        }
    } else {
        Typ::Unit
    }
}

/// The row with `rt` for its empty tail (`row_tail_with`).
pub fn row_tail_with(r: &Row, rt: &Row) -> (x: Row)
    ensures
        x@ == spec::row_tail_with(r@, rt@),
    decreases r,
{
    match r {
        Row::Empty => rt.clone(),
        Row::Var(_) => r.clone(),
        Row::Ext(l, t, rest) => Row::ext(*l, (**t).clone(), row_tail_with(rest, rt)),
        Row::Maybe(l, p, t, rest) => {
            Row::maybe(*l, (**p).clone(), (**t).clone(), row_tail_with(rest, rt))
        },
    }
}

/// `unroll_receiver`: `t` is a function from the receiver after at most `fuel` unrollings of a
/// leading `mu`. `unroll_eq` relates its argument by `teq`, not `teqD`.
pub fn meth_receiver(fuel: u32, t: &Typ, rs: &Row) -> (r: bool)
    ensures
        r ==> spec::unroll_receiver(fuel as nat, t@, rs@),
{
    let mut cur = t.clone();
    let mut n = fuel;
    loop
        invariant
            spec::unroll_receiver(n as nat, cur@, rs@) ==> spec::unroll_receiver(
                fuel as nat,
                t@,
                rs@,
            ),
        decreases n,
    {
        match &cur {
            Typ::Arrow(a, _) => return teq(a, &Typ::record(rs.clone())),
            Typ::Mu(b) => {
                if n == 0 {
                    return false;
                }
                match open_typ(0, &cur, b) {
                    Some(next) => {
                        cur = next;
                        n -= 1;
                    },
                    None => return false,
                }
            },
            _ => return false,
        }
    }
}

} // verus!

impl Denv {
    pub fn rkind(&self, r: Atom) -> RKind {
        self.rks
            .iter()
            .rev()
            .find(|(b, _)| *b == r)
            .map_or_else(RKind::any, |(_, k)| k.clone())
    }
}

// ---------------------------------------------------------------------------------------------
// Tag groups
// ---------------------------------------------------------------------------------------------

/// A foreign type is a group of one tag with no slots.
fn foreign_group(w: &Gdecl) -> bool {
    w.tags.len() == 1 && w.tags[0].is_empty()
}

fn boundary(t: &Typ) -> bool {
    match t {
        Typ::Int | Typ::Float | Typ::Bool | Typ::Unit | Typ::String => true,
        Typ::Grp(w, a) => **a == Typ::Unit && foreign_group(w),
        _ => false,
    }
}

/// `host_ty`: a curried arrow over the boundary types.
pub fn host_ty(t: &Typ) -> bool {
    match t {
        Typ::Arrow(p, r) => boundary(p) && (boundary(r) || host_ty(r)),
        _ => false,
    }
}
