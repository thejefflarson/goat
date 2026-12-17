//! Well-formedness of rows under the store: what a row lacks, closed rows, and the invariants a
//! rebinding preserves.

use super::*;
use vstd::prelude::*;

verus! {

/// Every type variable bound between `old` and `new` had sort `Any` in `old`, and so did every
/// row variable. A row variable may have had a lacks set: the row it was bound to has none of
/// those labels (checked in `lack_tail`), which `respects` carries to substitutions.
pub open spec fn binds_only_any(old: &Store, new: &Store) -> bool {
    &&& forall|v: u32| #![trigger bound(new, v)]
        bound(old, v) is None && bound(new, v) is Some ==> old.sort_at(v, u32::MAX) == Sort::Any
    &&& forall|v: u32| #![trigger rbound(new, v)]
        rbound(old, v) is None && rbound(new, v) is Some ==> old.row_sort_at(v, u32::MAX)
            == Sort::Any
}

/// Every label a row variable lacks in `old` it still lacks in `new`.
pub open spec fn lacks_grow(old: &Store, new: &Store) -> bool {
    forall|v: u32, l: Seq<char>| #![trigger new.lacks_at(v, u32::MAX, l)]
        old.lacks_at(v, u32::MAX, l) ==> new.lacks_at(v, u32::MAX, l)
}

/// The row has no entry labeled `l` and ends in `Empty` (`rlacks` of `Goat_ott.v` under `d_any`,
/// where a row variable lacks nothing, as `KR D d_any` reads the image of a substitution). A row
/// variable's lacks set in the store is not consulted: a substitution's image that ends in a row
/// variable keeps the entries `kr_all` keeps. `s` is unused.
pub open spec fn rl(s: &Store, r: Rw, l: Seq<char>) -> bool
    decreases r,
{
    match r {
        Rw::Empty => true,
        Rw::Var(_) => false,
        Rw::Ext(l2, _, _, rest) => l != l2 && rl(s, *rest, l),
        Rw::Maybe(l2, p, _, _, rest) => if l != l2 {
            rl(s, *rest, l)
        } else {
            *p == Typ::Bool && rlacks_t(*rest, l)
        },
    }
}

pub(super) proof fn lemma_rl_mono(s: &Store, s2: &Store, r: Rw, l: Seq<char>)
    requires
        lacks_grow(s, s2),
        rl(s, r, l),
    ensures
        rl(s2, r, l),
    decreases r,
{
    match r {
        Rw::Ext(_, _, _, rest) => lemma_rl_mono(s, s2, *rest, l),
        Rw::Maybe(l2, _, _, _, rest) => if l != l2 {
            lemma_rl_mono(s, s2, *rest, l)
        },
        _ => {},
    }
}

pub(super) proof fn lemma_rl_cols(s: &Store, r: Rw, l: Seq<char>)
    ensures
        rl(s, r, l) <==> (rcols(r, l).len() == 0 && rl(s, rtail(r), l)),
    decreases r,
{
    match r {
        Rw::Ext(l2, t, m, rest) => {
            lemma_rl_cols(s, *rest, l);
            if l2 == l {
                assert(rcols(r, l) == seq![(Typ::Unit, *t, *m)].add(rcols(*rest, l)));
            }
        },
        Rw::Maybe(_, _, _, _, rest) => lemma_rl_cols(s, *rest, l),
        _ => {},
    }
}

/// Rows related up to reordering lack the same labels.
pub(super) proof fn lemma_rl_kr(s: &Store, ra: Rw, rb: Rw, l: Seq<char>)
    requires
        kr_all(ra, rb),
    ensures
        rl(s, ra, l) == rl(s, rb, l),
{
    assert(rperm(kt_eq(0), ra, rb));
    assert(cols_rel(kt_eq(0), rcols(ra, l), rcols(rb, l)));
    lemma_rl_cols(s, ra, l);
    lemma_rl_cols(s, rb, l);
}

/// `r`, read through the row bindings and with its absent entries dropped, has no entry labeled
/// `l` and ends in `Empty` or in an unbound row variable that lacks `l`. `n` bounds the bindings
/// followed.
pub open spec fn rl_rd(s: &Store, r: Rw, l: Seq<char>, n: nat) -> bool
    decreases n, r,
{
    match r {
        Rw::Empty => true,
        Rw::Var(w) => match rbound(s, w) {
            Some(b) => n > 0 && rl_rd(s, b, l, (n - 1) as nat),
            None => s.lacks_at(w, u32::MAX, l),
        },
        Rw::Ext(l2, _, _, rest) => l != l2 && rl_rd(s, *rest, l, n),
        Rw::Maybe(l2, _, _, _, rest) => (l != l2 || gone(s, r)) && rl_rd(s, *rest, l, n),
    }
}

pub open spec fn rl_ex(s: &Store, r: Rw, l: Seq<char>) -> bool {
    exists|n: nat| rl_rd(s, r, l, n)
}

/// `r`, read through the row bindings and with its absent entries dropped, is `Empty`.
pub open spec fn closed_rd(s: &Store, r: Rw, n: nat) -> bool
    decreases n, r,
{
    match r {
        Rw::Empty => true,
        Rw::Var(w) => match rbound(s, w) {
            Some(b) => n > 0 && closed_rd(s, b, (n - 1) as nat),
            None => false,
        },
        Rw::Ext(..) => false,
        Rw::Maybe(_, _, _, _, rest) => gone(s, r) && closed_rd(s, *rest, n),
    }
}

pub open spec fn closed_ex(s: &Store, r: Rw) -> bool {
    exists|n: nat| closed_rd(s, r, n)
}

/// A row variable's binding lacks every label the variable lacks (`absent_lacks` of the README):
/// `lack_tail` checks it when a row variable is bound, and passes the labels on to the variable
/// the row ends in.
pub open spec fn lacks_kept(s: &Store) -> bool {
    forall|v: u32, l: Seq<char>|
        #![trigger s.lacks_at(v, u32::MAX, l)]
        s.lacks_at(v, u32::MAX, l) && rbound(s, v) is Some ==> rl_ex(s, rbound(s, v)->Some_0, l)
}

/// Every row variable bound between `s` and `s2` that lacked `l` in `s` is bound to a row that
/// lacks `l` in `s2`.
pub open spec fn rebind_keeps(s: &Store, s2: &Store) -> bool {
    forall|w: u32, l: Seq<char>|
        #![trigger s.lacks_at(w, u32::MAX, l)]
        s.lacks_at(w, u32::MAX, l) && rbound(s, w) is None && rbound(s2, w) is Some ==> rl_ex(
            s2,
            rbound(s2, w)->Some_0,
            l,
        )
}

pub(super) proof fn lemma_closed_rl(s: &Store, r: Rw, l: Seq<char>, n: nat)
    requires
        closed_rd(s, r, n),
    ensures
        rl_rd(s, r, l, n),
    decreases n, r,
{
    match r {
        Rw::Var(w) => {
            if let Some(b) = rbound(s, w) {
                lemma_closed_rl(s, b, l, (n - 1) as nat);
            }
        },
        Rw::Maybe(_, _, _, _, rest) => lemma_closed_rl(s, *rest, l, n),
        _ => {},
    }
}

pub(super) proof fn lemma_closed_rres_k(s: &Store, s2: &Store, r: Rw, k: nat, n: nat)
    requires
        extends(s, s2),
        rsettles(s, r, k),
        closed_rd(s2, rres_k(s, r, k), n),
    ensures
        closed_ex(s2, r),
    decreases k,
{
    if k > 0 {
        if let Rw::Var(v) = r {
            if let Some(u) = rbound(s, v) {
                lemma_closed_rres_k(s, s2, u, (k - 1) as nat, n);
                let m = choose|m: nat| closed_rd(s2, u, m);
                assert(rbound(s2, v) == Some(u));
                assert(closed_rd(s2, r, m + 1));
            }
        }
    }
}

/// A row that reads as `t` in `s` reads as closed in a store that extends `s` and reads `t` as
/// closed.
pub(super) proof fn lemma_closed_of_rres(s: &Store, s2: &Store, r: Rw, t: Rw, n: nat)
    requires
        extends(s, s2),
        rres(s, r) == Some(t),
        closed_rd(s2, t, n),
    ensures
        closed_ex(s2, r),
{
    assert(exists|k: nat| rsettles(s, r, k));
    let k = choose|k: nat| rsettles(s, r, k);
    lemma_closed_rres_k(s, s2, r, k, n);
}

/// A row that lacks `l` in `s` lacks it in a store that binds more row variables, as long as each
/// newly bound variable that lacked `l` is bound to a row that lacks it (`rebind_keeps`).
pub(super) proof fn lemma_rl_persist(s: &Store, s2: &Store, r: Rw, l: Seq<char>, n: nat)
    requires
        extends(s, s2),
        lacks_grow(s, s2),
        rebind_keeps(s, s2),
        rl_rd(s, r, l, n),
    ensures
        rl_ex(s2, r, l),
    decreases n, r,
{
    match r {
        Rw::Empty => {
            assert(rl_rd(s2, r, l, 0));
        },
        Rw::Var(w) => match rbound(s, w) {
            Some(b) => {
                lemma_rl_persist(s, s2, b, l, (n - 1) as nat);
                let m = choose|m: nat| rl_rd(s2, b, l, m);
                assert(rbound(s2, w) == Some(b));
                assert(rl_rd(s2, r, l, m + 1));
            },
            None => {
                assert(s2.lacks_at(w, u32::MAX, l));
                match rbound(s2, w) {
                    Some(b2) => {
                        let m = choose|m: nat| rl_rd(s2, b2, l, m);
                        assert(rl_rd(s2, r, l, m + 1));
                    },
                    None => {
                        assert(rl_rd(s2, r, l, 0));
                    },
                }
            },
        },
        Rw::Ext(_, _, _, rest) => {
            lemma_rl_persist(s, s2, *rest, l, n);
            let m = choose|m: nat| rl_rd(s2, *rest, l, m);
            assert(rl_rd(s2, r, l, m));
        },
        Rw::Maybe(_, _, _, _, rest) => {
            lemma_rl_persist(s, s2, *rest, l, n);
            let m = choose|m: nat| rl_rd(s2, *rest, l, m);
            if gone(s, r) {
                lemma_gone_ext(s, s2, r);
            }
            assert(rl_rd(s2, r, l, m));
        },
    }
}

/// A step that binds no row variable and gives no bound row variable a label keeps `lacks_kept`.
/// A store that lacks at least what `s` did and keeps `lacks_kept` binds each variable that lacked
/// `l` to a row that lacks it.
pub(super) proof fn lemma_rebind_keeps_of_kept(s: &Store, s2: &Store)
    requires
        lacks_grow(s, s2),
        lacks_kept(s2),
    ensures
        rebind_keeps(s, s2),
{
    assert forall|w: u32, l: Seq<char>| #![trigger s.lacks_at(w, u32::MAX, l)]
        s.lacks_at(w, u32::MAX, l) && rbound(s, w) is None && rbound(s2, w) is Some implies rl_ex(
        s2,
        rbound(s2, w)->Some_0,
        l,
    ) by {
        assert(s2.lacks_at(w, u32::MAX, l));
    }
}

/// A row that lacks `l` still does after any step that keeps what the variables lacked.
pub(super) proof fn lemma_rl_stays(s: &Store, s2: &Store, r: Rw, l: Seq<char>)
    requires
        extends(s, s2),
        lacks_grow(s, s2),
        lacks_kept(s2),
        rl_ex(s, r, l),
    ensures
        rl_ex(s2, r, l),
{
    lemma_rebind_keeps_of_kept(s, s2);
    let n = choose|n: nat| rl_rd(s, r, l, n);
    lemma_rl_persist(s, s2, r, l, n);
}

/// The bindings stay well formed through a step that binds well formed rows.
pub(super) proof fn lemma_binds_wf_step(s: &Store, s2: &Store)
    requires
        binds_wf(s),
        extends(s, s2),
        lacks_grow(s, s2),
        rebind_keeps(s, s2),
        rebind_wf(s, s2),
    ensures
        binds_wf(s2),
{
    assert forall|v: u32| #![trigger rbound(s2, v)]
        rbound(s2, v) is Some implies rows_wf(s2, rbound(s2, v)->Some_0) by {
        if rbound(s, v) is Some {
            assert(rbound(s2, v) == rbound(s, v));
            let n = choose|n: nat| rwf_rd(s, rbound(s, v)->Some_0, n);
            lemma_rwf_persist(s, s2, rbound(s, v)->Some_0, n);
        }
    }
}

pub(super) proof fn lemma_rl_rres_down(s: &Store, r: Rw, l: Seq<char>, k: nat, n: nat)
    requires
        rsettles(s, r, k),
        rl_rd(s, r, l, n),
    ensures
        rl_ex(s, rres_k(s, r, k), l),
    decreases k,
{
    if k > 0 {
        if let Rw::Var(v) = r {
            if let Some(u) = rbound(s, v) {
                lemma_rl_rres_down(s, u, l, (k - 1) as nat, (n - 1) as nat);
            } else {
                assert(rl_rd(s, rres_k(s, r, k), l, n));
            }
        } else {
            assert(rl_rd(s, rres_k(s, r, k), l, n));
        }
    } else {
        assert(rl_rd(s, rres_k(s, r, k), l, n));
    }
}

/// What a row reads as lacks `l` when the row does.
pub(super) proof fn lemma_rl_to_rres(s: &Store, r: Rw, t: Rw, l: Seq<char>)
    requires
        rres(s, r) == Some(t),
        rl_ex(s, r, l),
    ensures
        rl_ex(s, t, l),
{
    assert(exists|k: nat| rsettles(s, r, k));
    let k = choose|k: nat| rsettles(s, r, k);
    let n = choose|n: nat| rl_rd(s, r, l, n);
    lemma_rl_rres_down(s, r, l, k, n);
}

pub(super) proof fn lemma_rwf_rres_down(s: &Store, r: Rw, k: nat, n: nat)
    requires
        rsettles(s, r, k),
        rwf_rd(s, r, n),
    ensures
        rows_wf(s, rres_k(s, r, k)),
    decreases k,
{
    if k > 0 {
        if let Rw::Var(v) = r {
            if let Some(u) = rbound(s, v) {
                lemma_rwf_rres_down(s, u, (k - 1) as nat, (n - 1) as nat);
            } else {
                assert(rwf_rd(s, rres_k(s, r, k), n));
            }
        } else {
            assert(rwf_rd(s, rres_k(s, r, k), n));
        }
    } else {
        assert(rwf_rd(s, rres_k(s, r, k), n));
    }
}

/// What a row reads as is well formed when the row is.
pub(super) proof fn lemma_rwf_to_rres(s: &Store, r: Rw, t: Rw)
    requires
        rres(s, r) == Some(t),
        rows_wf(s, r),
    ensures
        rows_wf(s, t),
{
    assert(exists|k: nat| rsettles(s, r, k));
    let k = choose|k: nat| rsettles(s, r, k);
    let n = choose|n: nat| rwf_rd(s, r, n);
    lemma_rwf_rres_down(s, r, k, n);
}

/// A row that is well formed stays so through a step that keeps the invariants.
pub(super) proof fn lemma_rows_wf_good(s: &Store, s2: &Store, r: Rw)
    requires
        rows_wf(s, r),
        good(s, s2),
        lacks_kept(s2),
        rebind_wf(s, s2),
    ensures
        rows_wf(s2, r),
{
    lemma_rebind_keeps_of_kept(s, s2);
    let n = choose|n: nat| rwf_rd(s, r, n);
    lemma_rwf_persist(s, s2, r, n);
}

/// In a row that is well formed, the entry at the head that reads as absent has a row behind it that
/// lacks its label, in any store a step later that keeps the invariants. This is `req_abs` for
/// every entry that reads a presence variable `unify_absent` or `settle_absent` bound.
pub(super) proof fn lemma_wf_gone_lacks(s: &Store, s2: &Store, r: Rw, h: Rw)
    requires
        rows_wf(s, r),
        good(s, s2),
        lacks_kept(s2),
        rebind_wf(s, s2),
        rres(s, r) == Some(h),
        h is Maybe,
        gone(s2, h),
    ensures
        rl_ex(s2, rest_of(h), h->Maybe_0),
{
    lemma_rwf_to_rres(s, r, h);
    reveal_with_fuel(rwf_rd, 2);
    let n = choose|n: nat| rwf_rd(s, h, n);
    assert(rl_ex(s, rest_of(h), h->Maybe_0));
    lemma_rl_stays(s, s2, rest_of(h), h->Maybe_0);
}

pub(super) proof fn lemma_rl_rres_k(s: &Store, r: Rw, l: Seq<char>, k: nat, n: nat)
    requires
        rsettles(s, r, k),
        rl_rd(s, rres_k(s, r, k), l, n),
    ensures
        rl_ex(s, r, l),
    decreases k,
{
    if k > 0 {
        if let Rw::Var(v) = r {
            if let Some(u) = rbound(s, v) {
                lemma_rl_rres_k(s, u, l, (k - 1) as nat, n);
                let m = choose|m: nat| rl_rd(s, u, l, m);
                assert(rl_rd(s, r, l, m + 1));
            }
        }
    }
}

/// A row that reads as `t` lacks `l` when `t` does.
pub(super) proof fn lemma_rl_of_rres(s: &Store, r: Rw, t: Rw, l: Seq<char>, n: nat)
    requires
        rres(s, r) == Some(t),
        rl_rd(s, t, l, n),
    ensures
        rl_ex(s, r, l),
{
    assert(exists|k: nat| rsettles(s, r, k));
    let k = choose|k: nat| rsettles(s, r, k);
    lemma_rl_rres_k(s, r, l, k, n);
}

pub(super) proof fn lemma_kept_nobind(s0: &Store, s1: &Store)
    requires
        lacks_kept(s0),
        extends(s0, s1),
        lacks_grow(s0, s1),
        forall|v: u32| #[trigger] rbound(s1, v) == rbound(s0, v),
        forall|v: u32, l: Seq<char>|
            #[trigger] s1.lacks_at(v, u32::MAX, l) && !s0.lacks_at(v, u32::MAX, l) ==> rbound(
                s0,
                v,
            ) is None,
    ensures
        lacks_kept(s1),
{
    assert forall|v: u32, l: Seq<char>| #![trigger s1.lacks_at(v, u32::MAX, l)]
        s1.lacks_at(v, u32::MAX, l) && rbound(s1, v) is Some implies rl_ex(
        s1,
        rbound(s1, v)->Some_0,
        l,
    ) by {
        assert(s0.lacks_at(v, u32::MAX, l));
        let n = choose|n: nat| rl_rd(s0, rbound(s0, v)->Some_0, l, n);
        lemma_rl_persist(s0, s1, rbound(s0, v)->Some_0, l, n);
    }
}

/// Every entry of the row `r`, read through the row bindings, has a row behind it that lacks its
/// label (`rlacks` in the calculus's well-formed rows; an entry that reads absent is dropped by
/// `eqv_rw`, and this is what makes that drop `req_abs`). It is a claim about the spine of `r`: a
/// record in a field is a row of its own.
pub open spec fn rwf_rd(s: &Store, r: Rw, n: nat) -> bool
    decreases n, r,
{
    match r {
        Rw::Empty => true,
        Rw::Var(w) => match rbound(s, w) {
            Some(b) => n > 0 && rwf_rd(s, b, (n - 1) as nat),
            None => true,
        },
        Rw::Ext(l, _, _, rest) => rl_ex(s, *rest, l) && rwf_rd(s, *rest, n),
        Rw::Maybe(l, _, _, _, rest) => rl_ex(s, *rest, l) && rwf_rd(s, *rest, n),
    }
}

pub open spec fn rows_wf(s: &Store, r: Rw) -> bool {
    exists|n: nat| rwf_rd(s, r, n)
}

/// Every row variable that is bound is bound to a row that is well formed.
pub open spec fn binds_wf(s: &Store) -> bool {
    forall|v: u32| #![trigger rbound(s, v)] rbound(s, v) is Some ==> rows_wf(s, rbound(s, v)->Some_0)
}

/// Every row variable bound between `s` and `s2` is bound to a well formed row.
pub open spec fn rebind_wf(s: &Store, s2: &Store) -> bool {
    forall|w: u32|
        #![trigger rbound(s2, w)]
        rbound(s, w) is None && rbound(s2, w) is Some ==> rows_wf(s2, rbound(s2, w)->Some_0)
}

/// A row that is well formed stays so in a store that binds more row variables, when each one it
/// binds is bound to a well formed row (`rebind_wf`) and lacks what it lacked (`rebind_keeps`).
pub(super) proof fn lemma_rwf_persist(s: &Store, s2: &Store, r: Rw, n: nat)
    requires
        extends(s, s2),
        lacks_grow(s, s2),
        rebind_keeps(s, s2),
        rebind_wf(s, s2),
        rwf_rd(s, r, n),
    ensures
        rows_wf(s2, r),
    decreases n, r,
{
    match r {
        Rw::Empty => {
            assert(rwf_rd(s2, r, 0));
        },
        Rw::Var(w) => match rbound(s, w) {
            Some(b) => {
                lemma_rwf_persist(s, s2, b, (n - 1) as nat);
                let m = choose|m: nat| rwf_rd(s2, b, m);
                assert(rbound(s2, w) == Some(b));
                assert(rwf_rd(s2, r, m + 1));
            },
            None => match rbound(s2, w) {
                Some(b2) => {
                    let m = choose|m: nat| rwf_rd(s2, b2, m);
                    assert(rwf_rd(s2, r, m + 1));
                },
                None => {
                    assert(rwf_rd(s2, r, 0));
                },
            },
        },
        Rw::Ext(l, _, _, rest) => {
            let k = choose|k: nat| rl_rd(s, *rest, l, k);
            lemma_rl_persist(s, s2, *rest, l, k);
            lemma_rwf_persist(s, s2, *rest, n);
            let m = choose|m: nat| rwf_rd(s2, *rest, m);
            assert(rwf_rd(s2, r, m));
        },
        Rw::Maybe(l, _, _, _, rest) => {
            let k = choose|k: nat| rl_rd(s, *rest, l, k);
            lemma_rl_persist(s, s2, *rest, l, k);
            lemma_rwf_persist(s, s2, *rest, n);
            let m = choose|m: nat| rwf_rd(s2, *rest, m);
            assert(rwf_rd(s2, r, m));
        },
    }
}

/// A step that writes neither the row bindings nor the lacks sets keeps `lacks_kept`.
pub(super) proof fn lemma_kept_same_rows(s0: &Store, s1: &Store)
    requires
        lacks_kept(s0),
        extends(s0, s1),
        s0.row_subst == s1.row_subst,
        s0.lacks == s1.lacks,
    ensures
        lacks_kept(s1),
{
    s0.lemma_row_at_follows_row_subst(s1);
    lemma_lacks_same_grow(s0, s1);
    s0.lemma_lacks_at_follows_lacks(s1);
    lemma_kept_nobind(s0, s1);
}

/// A step that binds the row variable `x`, and gives labels only to variables unbound before,
/// keeps `lacks_kept` when the row `x` is bound to lacks every label `x` lacks afterwards.
pub(super) proof fn lemma_kept_bind(s0: &Store, s1: &Store, x: u32)
    requires
        lacks_kept(s0),
        rbound(s0, x) is None,
        rbound(s1, x) is Some,
        forall|v: u32| v != x ==> #[trigger] rbound(s1, v) == rbound(s0, v),
        extends(s0, s1),
        lacks_grow(s0, s1),
        forall|v: u32, l: Seq<char>|
            #[trigger] s1.lacks_at(v, u32::MAX, l) && !s0.lacks_at(v, u32::MAX, l) ==> rbound(
                s0,
                v,
            ) is None,
        forall|l: Seq<char>|
            #[trigger] s1.lacks_at(x, u32::MAX, l) ==> rl_ex(s1, rbound(s1, x)->Some_0, l),
    ensures
        lacks_kept(s1),
{
    assert forall|w: u32, l: Seq<char>| #![trigger s0.lacks_at(w, u32::MAX, l)]
        s0.lacks_at(w, u32::MAX, l) && rbound(s0, w) is None && rbound(s1, w) is Some implies rl_ex(
        s1,
        rbound(s1, w)->Some_0,
        l,
    ) by {
        if w != x {
            assert(rbound(s1, w) == rbound(s0, w));
        }
        assert(s1.lacks_at(w, u32::MAX, l));
    }
    assert(rebind_keeps(s0, s1));
    assert forall|v: u32, l: Seq<char>| #![trigger s1.lacks_at(v, u32::MAX, l)]
        s1.lacks_at(v, u32::MAX, l) && rbound(s1, v) is Some implies rl_ex(
        s1,
        rbound(s1, v)->Some_0,
        l,
    ) by {
        if v != x {
            assert(s0.lacks_at(v, u32::MAX, l));
            let n = choose|n: nat| rl_rd(s0, rbound(s0, v)->Some_0, l, n);
            lemma_rl_persist(s0, s1, rbound(s0, v)->Some_0, l, n);
        }
    }
}

/// A row that has a label has it exactly where `rfind_t` says, up to `req`: whether a row has an
/// entry with the label is the same for rows related up to `req`.
pub(super) proof fn lemma_rfind_some_kr(x: Rw, y: Rw, l: Seq<char>)
    requires
        kr_all(x, y),
    ensures
        rfind_t(x, l) is Some <==> rfind_t(y, l) is Some,
{
    lemma_rfind_cols(x, l);
    lemma_rfind_cols(y, l);
    assert(rperm(kt_eq(0), x, y));
    assert(cols_rel(kt_eq(0), rcols(x, l), rcols(y, l)));
}

/// A row that lacks a label has a rest that lacks it.
pub(super) proof fn lemma_rl_maybe_rest(s: &Store, r: Rw, l: Seq<char>)
    requires
        r is Maybe,
        rl(s, r, l),
    ensures
        rl(s, *r->Maybe_4, l),
{
    if let Rw::Maybe(l2, p, _, _, rest) = r {
        if l == l2 {
            lemma_rl_cols(s, *rest, l);
        }
    }
}

/// Taking an entry out of a row keeps what the row lacks.
pub(super) proof fn lemma_rl_remove(s: &Store, r: Rw, l: Seq<char>, l2: Seq<char>)
    requires
        rl(s, r, l2),
        rfind_t(r, l) is Some,
    ensures
        rl(s, rfind_t(r, l)->Some_0.2, l2),
    decreases r,
{
    match r {
        Rw::Ext(l3, _, _, rest) => if l3 != l {
            lemma_rl_remove(s, *rest, l, l2);
        },
        Rw::Maybe(l3, p, _, _, rest) => if l3 == l {
            if l2 == l {
                assert(false);
            } else {
                assert(rl(s, *rest, l2));
            }
        } else {
            lemma_rfind_cols(*rest, l);
            if l3 != l2 {
                lemma_rl_remove(s, *rest, l, l2);
            } else {
                lemma_rfind_cols(*rest, l);
            }
        },
        _ => {},
    }
}

/// Taking the first entry with a label out of a well-kinded row leaves a well-kinded row that
/// lacks the label.
pub(super) proof fn lemma_rwf_find(s: &Store, r: Rw, l: Seq<char>)
    requires
        rwf(s, r),
        rfind_t(r, l) is Some,
    ensures
        rl(s, rfind_t(r, l)->Some_0.2, l),
        rwf(s, rfind_t(r, l)->Some_0.2),
    decreases r,
{
    match r {
        Rw::Ext(l2, t, m, rest) => if l2 != l {
            lemma_rwf_find(s, *rest, l);
            lemma_rl_remove(s, *rest, l, l2);
        },
        Rw::Maybe(l2, p, t, m, rest) => if l2 != l {
            lemma_rwf_find(s, *rest, l);
            lemma_rl_remove(s, *rest, l, l2);
        },
        _ => {},
    }
}

} // verus!
