//! Sort satisfaction: what a type or row of a given sort may contain, and the proof that a
//! binding step keeps the store sorted.

use super::*;
use vstd::prelude::*;

verus! {

/// `sat` of `proofs/Calculus/Defs.v`: `t` may stand where a variable of sort `k` stands, a variable of `t`
/// having the sort `sg` gives it (`kres`'s target environment). `bv` holds the binders of
/// recursive types around `t`, which count as `Eq`.
pub open spec fn sat_b(sg: Subst, k: Sort, t: Typ, bv: Seq<u32>) -> bool
    decreases t,
{
    match t {
        Typ::Var(v) => if bv.contains(v) {
            k == Sort::Any || k == Sort::Eq
        } else {
            finer((sg.tsort)(v), k)
        },
        Typ::Int => leaf_sat(k, Leaf::Int),
        Typ::Float => leaf_sat(k, Leaf::Float),
        Typ::Str => leaf_sat(k, Leaf::Str),
        Typ::Bool => leaf_sat(k, Leaf::Bool),
        Typ::Unit => leaf_sat(k, Leaf::Unit),
        Typ::Foreign(_) => k == Sort::Any || k == Sort::Eq,
        Typ::Func(_, _) => k == Sort::Any,
        Typ::Record(r) => match k {
            Sort::Any => true,
            Sort::Eq | Sort::Numeric | Sort::Quot => rsat_b(sg, k, r, bv),
            Sort::Literal => false,
        },
        Typ::Variant(r) => match k {
            Sort::Any => true,
            Sort::Eq => rsat_b(sg, k, r, bv),
            _ => false,
        },
        Typ::Rec(v, b) => match k {
            Sort::Any => true,
            Sort::Eq => sat_b(sg, k, *b, bv.push(v)),
            _ => false,
        },
    }
}

/// `rsat` of `proofs/Calculus/Defs.v`: every field of the row satisfies `k`, and so does its row variable.
pub open spec fn rsat_b(sg: Subst, k: Sort, r: Rw, bv: Seq<u32>) -> bool
    decreases r,
{
    match r {
        Rw::Empty => true,
        Rw::Var(v) => finer((sg.rsort)(v), k),
        Rw::Ext(_, t, _, rest) => sat_b(sg, k, *t, bv) && rsat_b(sg, k, *rest, bv),
        Rw::Maybe(_, p, t, _, rest) => (*p == Typ::Bool || sat_b(sg, k, *t, bv)) && rsat_b(
            sg,
            k,
            *rest,
            bv,
        ),
    }
}

/// Each variable's image is, up to `req`, a type that satisfies the sort the store gives the
/// variable.
pub open spec fn sorted_by(sg: Subst, s: &Store) -> bool {
    &&& forall|v: u32| #![trigger s.sort_at(v, u32::MAX)]
        exists|t: Typ| kall((sg.ty)(v), t) && sat_b(sg, s.sort_at(v, u32::MAX), t, Seq::empty())
    &&& forall|v: u32| #![trigger s.row_sort_at(v, u32::MAX)]
        exists|r: Rw| kr_all((sg.row)(v), r) && rsat_b(sg, s.row_sort_at(v, u32::MAX), r, Seq::empty())
}

pub(super) proof fn lemma_sat_any(sg: Subst, t: Typ, bv: Seq<u32>)
    ensures
        sat_b(sg, Sort::Any, t, bv),
    decreases t,
{
}

pub(super) proof fn lemma_rsat_any(sg: Subst, r: Rw, bv: Seq<u32>)
    ensures
        rsat_b(sg, Sort::Any, r, bv),
    decreases r,
{
    match r {
        Rw::Ext(_, t, _, rest) => {
            lemma_sat_any(sg, *t, bv);
            lemma_rsat_any(sg, *rest, bv);
        },
        Rw::Maybe(_, p, t, _, rest) => {
            lemma_sat_any(sg, *t, bv);
            lemma_rsat_any(sg, *rest, bv);
        },
        _ => {},
    }
}

pub(super) proof fn lemma_sat_agree(sg: Subst, sg2: Subst, k: Sort, t: Typ, bv: Seq<u32>)
    requires
        sg2.tsort == sg.tsort,
        sg2.rsort == sg.rsort,
    ensures
        sat_b(sg2, k, t, bv) == sat_b(sg, k, t, bv),
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Record(r) => lemma_rsat_agree(sg, sg2, k, r, bv),
        Typ::Variant(r) => lemma_rsat_agree(sg, sg2, k, r, bv),
        Typ::Rec(v, b) => lemma_sat_agree(sg, sg2, k, *b, bv.push(v)),
        _ => {},
    }
}

pub(super) proof fn lemma_rsat_agree(sg: Subst, sg2: Subst, k: Sort, r: Rw, bv: Seq<u32>)
    requires
        sg2.tsort == sg.tsort,
        sg2.rsort == sg.rsort,
    ensures
        rsat_b(sg2, k, r, bv) == rsat_b(sg, k, r, bv),
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => {
            lemma_sat_agree(sg, sg2, k, *t, bv);
            lemma_rsat_agree(sg, sg2, k, *rest, bv);
        },
        Rw::Maybe(_, _, t, _, rest) => {
            lemma_sat_agree(sg, sg2, k, *t, bv);
            lemma_rsat_agree(sg, sg2, k, *rest, bv);
        },
        _ => {},
    }
}

pub(super) proof fn lemma_sorted_by_kinds(sg: Subst, s0: &Store, s: &Store)
    requires
        sorted_by(sg, s0),
        s.kinds == s0.kinds,
        s.row_kinds == s0.row_kinds,
    ensures
        sorted_by(sg, s),
{
    assert forall|v: u32| #![trigger s.sort_at(v, u32::MAX)]
        exists|t: Typ| kall((sg.ty)(v), t) && sat_b(sg, s.sort_at(v, u32::MAX), t, Seq::empty()) by {
        s0.lemma_sorts_follow_kinds(s, v, u32::MAX);
    }
    assert forall|v: u32| #![trigger s.row_sort_at(v, u32::MAX)]
        exists|r: Rw| kr_all((sg.row)(v), r) && rsat_b(
            sg,
            s.row_sort_at(v, u32::MAX),
            r,
            Seq::empty(),
        ) by {
        s0.lemma_row_sorts_follow_row_kinds(s, v, u32::MAX);
    }
}

/// What the kinds step of binding `x` leaves: `x` has sort `Any`, every other variable keeps its
/// sort except `y`, the variable `x` is bound to, if any, which takes on the kinds of both and so
/// gets a sort that is one of the two and finer than both.
pub open spec fn kind_step(s0: &Store, s: &Store, x: u32, y: Option<u32>) -> bool {
    &&& s.row_kinds == s0.row_kinds
    &&& s.sort_at(x, u32::MAX) == Sort::Any
    &&& forall|v: u32| #![trigger s.sort_at(v, u32::MAX)]
        v != x && y != Some(v) ==> s.sort_at(v, u32::MAX) == s0.sort_at(v, u32::MAX)
    &&& match y {
        Some(w) => {
            &&& w != x
            &&& finer(s.sort_at(w, u32::MAX), s0.sort_at(w, u32::MAX))
            &&& finer(s.sort_at(w, u32::MAX), s0.sort_at(x, u32::MAX))
            &&& (s.sort_at(w, u32::MAX) == s0.sort_at(w, u32::MAX) || s.sort_at(w, u32::MAX)
                == s0.sort_at(x, u32::MAX))
        },
        None => true,
    }
}

pub open spec fn leaf_typ(l: Leaf) -> Typ {
    match l {
        Leaf::Int => Typ::Int,
        Leaf::Float => Typ::Float,
        Leaf::Str => Typ::Str,
        Leaf::Bool => Typ::Bool,
        Leaf::Unit => Typ::Unit,
    }
}

pub(super) proof fn lemma_leaf_ok_of(k: Sort, l: Leaf)
    requires
        leaf_sat(k, l),
    ensures
        leaf_ok(k, leaf_typ(l)),
{
}

/// A constructor with no parts, or a foreign type, that satisfies `k`.
pub open spec fn leaf_ok(k: Sort, t: Typ) -> bool {
    match t {
        Typ::Int => leaf_sat(k, Leaf::Int),
        Typ::Float => leaf_sat(k, Leaf::Float),
        Typ::Str => leaf_sat(k, Leaf::Str),
        Typ::Bool => leaf_sat(k, Leaf::Bool),
        Typ::Unit => leaf_sat(k, Leaf::Unit),
        Typ::Foreign(_) => k == Sort::Any || k == Sort::Eq,
        _ => false,
    }
}

pub(super) fn leaf_of(t: &Ty) -> (r: Option<Leaf>)
    ensures
        match r {
            Some(l) => typ_of(*t) == leaf_typ(l),
            None => !(typ_of(*t) is Int || typ_of(*t) is Float || typ_of(*t) is Str
                || typ_of(*t) is Bool || typ_of(*t) is Unit),
        },
        *t == Ty::Float ==> r == Some(Leaf::Float),
{
    match t {
        Ty::Int => Some(Leaf::Int),
        Ty::Float => Some(Leaf::Float),
        Ty::Str => Some(Leaf::Str),
        Ty::Bool => Some(Leaf::Bool),
        Ty::Unit => Some(Leaf::Unit),
        _ => None,
    }
}

/// Whether the kinds `k` accept `t`, a constructor with no parts or a foreign type, as
/// `Unifier::constrain` decides it, or `None` for any other type.
pub(super) fn allows_head(k: Kinds, t: &Ty) -> (r: Option<bool>)
    ensures
        r == Some(true) ==> leaf_ok(k.sort(), typ_of(*t)),
        *t == Ty::Float && !k.is_app() ==> r == Some(true),
        r is None ==> typ_of(*t) is Var || typ_of(*t) is Func || typ_of(*t) is Record
            || typ_of(*t) is Variant || typ_of(*t) is Rec,
        r == Some(false) && k.fragment() ==> kind_blocks(Some(k), typ_of(*t))
            || ordered_refuses_ty(k, typ_of(*t)),
{
    match t {
        Ty::Foreign(_) => Some(k.asks_only_eq()),
        _ => match leaf_of(t) {
            Some(l) => {
                let ok = k.allows(l);
                proof {
                    if ok {
                        lemma_leaf_ok_of(k.sort(), l);
                    }
                }
                Some(ok)
            },
            None => None,
        },
    }
}

pub(super) proof fn lemma_kind_step_keeps(s0: &Store, sk: &Store, s: &Store, x: u32, y: Option<u32>)
    requires
        kind_step(s0, sk, x, y),
        s.kinds == sk.kinds,
        s.row_kinds == sk.row_kinds,
    ensures
        kind_step(s0, s, x, y),
{
    sk.lemma_sorts_follow_kinds(s, x, u32::MAX);
    if let Some(w) = y {
        sk.lemma_sorts_follow_kinds(s, w, u32::MAX);
    }
    assert forall|v: u32| #![trigger s.sort_at(v, u32::MAX)]
        v != x && y != Some(v) implies s.sort_at(v, u32::MAX) == s0.sort_at(v, u32::MAX) by {
        sk.lemma_sorts_follow_kinds(s, v, u32::MAX);
    }
}

/// The type `x` is bound to reads as satisfying the sort `x` had.
pub(super) proof fn lemma_ssat_step(s0: &Store, s: &Store, x: u32, y: Option<u32>, tt: Typ)
    requires
        kind_step(s0, s, x, y),
        is_stuck(s0, tt),
        forall|v: u32| v != x ==> #[trigger] bound(s, v) == bound(s0, v),
        match y {
            Some(w) => tt == Typ::Var(w),
            None => s0.sort_at(x, u32::MAX) == Sort::Any || leaf_ok(s0.sort_at(x, u32::MAX), tt),
        },
    ensures
        ssat(s, s0.sort_at(x, u32::MAX), tt),
{
    reveal(ssat);
    if let Some(w) = y {
        assert(bound(s, w) == bound(s0, w));
        lemma_res_of_stuck(s, tt);
        assert(ssat_n(s, s0.sort_at(x, u32::MAX), tt, 0nat));
    } else if s0.sort_at(x, u32::MAX) == Sort::Any {
        lemma_ssat_any(s, tt);
        reveal(ssat);
    } else {
        lemma_res_of_stuck(s, tt);
        assert(ssat_n(s, s0.sort_at(x, u32::MAX), tt, 0nat));
    }
}

/// Binding `x` after the kinds step leaves a `good` store.
pub(super) proof fn lemma_good_of_step(s0: &Store, s: &Store, x: u32, y: Option<u32>, tt: Typ)
    requires
        extends(s0, s),
        lacks_grow(s0, s),
        s.limit() == s0.limit(),
        kind_step(s0, s, x, y),
        bound(s0, x) is None,
        forall|v: u32| v != x ==> #[trigger] bound(s, v) == bound(s0, v),
        forall|v: u32| #[trigger] rbound(s, v) == rbound(s0, v),
        bound(s, x) == Some(tt),
        ssat(s, s0.sort_at(x, u32::MAX), tt),
    ensures
        good(s0, s),
{
    assert forall|v: u32| #![trigger bound(s, v)]
        bound(s, v) is None implies finer(s.sort_at(v, u32::MAX), s0.sort_at(v, u32::MAX)) by {
        assert(v != x);
    }
    assert forall|v: u32| #![trigger bound(s, v)]
        bound(s0, v) is None && bound(s, v) is Some implies ssat(
        s,
        s0.sort_at(v, u32::MAX),
        bound(s, v)->Some_0,
    ) by {
        if v != x {
            assert(bound(s, v) == bound(s0, v));
        }
    }
    assert forall|v: u32| #![trigger rbound(s, v)]
        rbound(s0, v) is None && rbound(s, v) is Some implies rssat(
        s,
        s0.row_sort_at(v, u32::MAX),
        rbound(s, v)->Some_0,
    ) by {
        assert(rbound(s, v) == rbound(s0, v));
    }
    assert forall|v: u32| #![trigger rbound(s, v)]
        rbound(s, v) is None implies finer(
        s.row_sort_at(v, u32::MAX),
        s0.row_sort_at(v, u32::MAX),
    ) by {
        s0.lemma_row_sorts_follow_row_kinds(s, v, u32::MAX);
    }
}

/// A substitution that satisfies the old sorts and gives `x` and `y` the same image satisfies
/// the sorts after the kinds step.
pub(super) proof fn lemma_sorted_step(sg: Subst, s0: &Store, s: &Store, x: u32, y: Option<u32>)
    requires
        sorted_by(sg, s0),
        kind_step(s0, s, x, y),
        match y {
            Some(w) => kall((sg.ty)(w), (sg.ty)(x)),
            None => true,
        },
    ensures
        sorted_by(sg, s),
{
    assert forall|v: u32| #![trigger s.sort_at(v, u32::MAX)]
        exists|t: Typ| kall((sg.ty)(v), t) && sat_b(sg, s.sort_at(v, u32::MAX), t, Seq::empty()) by {
        let tv = choose|t: Typ|
            kall((sg.ty)(v), t) && sat_b(sg, s0.sort_at(v, u32::MAX), t, Seq::empty());
        let tx = choose|t: Typ|
            kall((sg.ty)(x), t) && sat_b(sg, s0.sort_at(x, u32::MAX), t, Seq::empty());
        if v == x {
            lemma_kall_refl((sg.ty)(v));
            lemma_sat_any(sg, (sg.ty)(v), Seq::empty());
        } else if let Some(w) = y {
            if v == w {
                if s.sort_at(v, u32::MAX) == s0.sort_at(x, u32::MAX) {
                    lemma_kall_trans((sg.ty)(w), (sg.ty)(x), tx);
                }
            }
        }
    }
    assert forall|v: u32| #![trigger s.row_sort_at(v, u32::MAX)]
        exists|r: Rw| kr_all((sg.row)(v), r) && rsat_b(
            sg,
            s.row_sort_at(v, u32::MAX),
            r,
            Seq::empty(),
        ) by {
        s0.lemma_row_sorts_follow_row_kinds(s, v, u32::MAX);
    }
}

/// Every unbound variable's sort only got finer.
pub open spec fn sorts_ok(old: &Store, new: &Store) -> bool {
    forall|v: u32| #![trigger bound(new, v)]
        bound(new, v) is None ==> finer(new.sort_at(v, u32::MAX), old.sort_at(v, u32::MAX))
}

/// The sort `k` holds of what `t` reads as, with `d` levels of record fields to look into: a
/// variable the store leaves alone is at least as fine as `k`, a constructor with no parts
/// satisfies it, a record satisfies a sort of `sat` that asks of its fields (and a variant `Eq`)
/// when each field and the row's end satisfy it, and any other constructor is read as satisfying
/// only `Any`.
pub open spec fn ssat_n(s: &Store, k: Sort, t: Typ, d: nat) -> bool
    decreases d,
{
    k == Sort::Any || match res(s, t) {
        None => true,
        Some(h) => match h {
            Typ::Var(w) => finer(s.sort_at(w, u32::MAX), k),
            Typ::Int => leaf_sat(k, Leaf::Int),
            Typ::Float => leaf_sat(k, Leaf::Float),
            Typ::Str => leaf_sat(k, Leaf::Str),
            Typ::Bool => leaf_sat(k, Leaf::Bool),
            Typ::Unit => leaf_sat(k, Leaf::Unit),
            Typ::Foreign(_) => k == Sort::Eq,
            Typ::Record(r) => (k == Sort::Eq || k == Sort::Numeric || k == Sort::Quot) && d > 0
                && rssat_n(s, k, r, (d - 1) as nat),
            Typ::Variant(r) => k == Sort::Eq && d > 0 && rssat_n(s, k, r, (d - 1) as nat),
            _ => false,
        },
    }
}

/// `ssat_n` for a row: every entry's field, and the row variable it ends in. An entry of
/// uncertain presence is read as satisfying only `Any`.
pub open spec fn rssat_n(s: &Store, k: Sort, r: Rw, d: nat) -> bool
    decreases d,
{
    match rres(s, r) {
        None => true,
        Some(h) => match h {
            Rw::Empty => true,
            Rw::Var(v) => finer(s.row_sort_at(v, u32::MAX), k),
            Rw::Ext(_, f, _, rest) => d > 0 && ssat_n(s, k, *f, (d - 1) as nat) && rssat_n(
                s,
                k,
                *rest,
                (d - 1) as nat,
            ),
            Rw::Maybe(..) => false,
        },
    }
}

/// `ssat_n` at some depth.
#[verifier::opaque]
pub open spec fn ssat(s: &Store, k: Sort, t: Typ) -> bool {
    exists|d: nat| #[trigger] ssat_n(s, k, t, d)
}

/// Every type variable bound between `old` and `new` is bound to a type that reads as
/// satisfying the sort it had in `old`, and every row variable had sort `Any`.
pub open spec fn binds_sorted(old: &Store, new: &Store) -> bool {
    &&& forall|v: u32| #![trigger bound(new, v)]
        bound(old, v) is None && bound(new, v) is Some ==> ssat(
            new,
            old.sort_at(v, u32::MAX),
            bound(new, v)->Some_0,
        )
    &&& forall|v: u32| #![trigger rbound(new, v)]
        rbound(old, v) is None && rbound(new, v) is Some ==> rssat(
            new,
            old.row_sort_at(v, u32::MAX),
            rbound(new, v)->Some_0,
        )
}

/// Every unbound row variable's sort only got finer.
pub open spec fn rsorts_ok(old: &Store, new: &Store) -> bool {
    forall|v: u32| #![trigger rbound(new, v)]
        rbound(new, v) is None ==> finer(new.row_sort_at(v, u32::MAX), old.row_sort_at(v, u32::MAX))
}

/// `rssat_n` at some depth, or the sort is `Any`.
#[verifier::opaque]
pub open spec fn rssat(s: &Store, k: Sort, r: Rw) -> bool {
    k == Sort::Any || exists|d: nat| #[trigger] rssat_n(s, k, r, d)
}

pub(super) proof fn lemma_rssat_any(s: &Store, r: Rw)
    ensures
        rssat(s, Sort::Any, r),
{
    reveal(rssat);
}

pub(super) proof fn lemma_rssat_finer(s: &Store, a: Sort, b: Sort, r: Rw)
    requires
        finer(a, b),
        rssat(s, a, r),
    ensures
        rssat(s, b, r),
{
    reveal(rssat);
    if b != Sort::Any {
        assert(a != Sort::Any);
        let d = choose|d: nat| rssat_n(s, a, r, d);
        lemma_rssat_n_finer(s, a, b, r, d);
    }
}

pub(super) proof fn lemma_ssat_any(s: &Store, t: Typ)
    ensures
        ssat(s, Sort::Any, t),
{
    reveal(ssat);
    assert(ssat_n(s, Sort::Any, t, 0nat));
}

pub(super) proof fn lemma_ssat_n_mono(s: &Store, k: Sort, t: Typ, d: nat, e: nat)
    requires
        ssat_n(s, k, t, d),
        d <= e,
    ensures
        ssat_n(s, k, t, e),
    decreases d,
{
    if k != Sort::Any {
        match res(s, t) {
            Some(Typ::Record(r)) | Some(Typ::Variant(r)) => {
                lemma_rssat_n_mono(s, k, r, (d - 1) as nat, (e - 1) as nat);
            },
            _ => {},
        }
    }
}

pub(super) proof fn lemma_rssat_n_mono(s: &Store, k: Sort, r: Rw, d: nat, e: nat)
    requires
        rssat_n(s, k, r, d),
        d <= e,
    ensures
        rssat_n(s, k, r, e),
    decreases d,
{
    if let Some(Rw::Ext(_, f, _, rest)) = rres(s, r) {
        lemma_ssat_n_mono(s, k, *f, (d - 1) as nat, (e - 1) as nat);
        lemma_rssat_n_mono(s, k, *rest, (d - 1) as nat, (e - 1) as nat);
    }
}

pub(super) proof fn lemma_ssat_n_finer(s: &Store, a: Sort, b: Sort, t: Typ, d: nat)
    requires
        finer(a, b),
        ssat_n(s, a, t, d),
    ensures
        ssat_n(s, b, t, d),
    decreases d,
{
    if b != Sort::Any {
        match res(s, t) {
            None => {},
            Some(h) => match h {
                Typ::Var(w) => lemma_finer_trans(s.sort_at(w, u32::MAX), a, b),
                Typ::Int => lemma_leaf_sat_finer(a, b, Leaf::Int),
                Typ::Float => lemma_leaf_sat_finer(a, b, Leaf::Float),
                Typ::Str => lemma_leaf_sat_finer(a, b, Leaf::Str),
                Typ::Bool => lemma_leaf_sat_finer(a, b, Leaf::Bool),
                Typ::Unit => lemma_leaf_sat_finer(a, b, Leaf::Unit),
                Typ::Record(r) | Typ::Variant(r) => lemma_rssat_n_finer(s, a, b, r, (d - 1) as nat),
                _ => {},
            },
        }
    }
}

pub(super) proof fn lemma_rssat_n_finer(s: &Store, a: Sort, b: Sort, r: Rw, d: nat)
    requires
        finer(a, b),
        a != Sort::Any,
        rssat_n(s, a, r, d),
    ensures
        rssat_n(s, b, r, d),
    decreases d,
{
    match rres(s, r) {
        Some(Rw::Var(v)) => lemma_finer_trans(s.row_sort_at(v, u32::MAX), a, b),
        Some(Rw::Ext(_, f, _, rest)) => {
            lemma_ssat_n_finer(s, a, b, *f, (d - 1) as nat);
            lemma_rssat_n_finer(s, a, b, *rest, (d - 1) as nat);
        },
        _ => {},
    }
}

pub(super) proof fn lemma_ssat_finer(s: &Store, a: Sort, b: Sort, t: Typ)
    requires
        finer(a, b),
        ssat(s, a, t),
    ensures
        ssat(s, b, t),
{
    reveal(ssat);
    let d = choose|d: nat| ssat_n(s, a, t, d);
    lemma_ssat_n_finer(s, a, b, t, d);
}

/// What reads as satisfying a sort still does after the store grows as `good` says.
pub(super) proof fn lemma_ssat_ext(old: &Store, new: &Store, k: Sort, t: Typ)
    requires
        extends(old, new),
        sorts_ok(old, new),
        binds_sorted(old, new),
        rsorts_ok(old, new),
        ssat(old, k, t),
    ensures
        ssat(new, k, t),
{
    reveal(ssat);
    let d = choose|d: nat| ssat_n(old, k, t, d);
    lemma_ssat_n_ext(old, new, k, t, d);
}

pub(super) proof fn lemma_rssat_ext(old: &Store, new: &Store, k: Sort, r: Rw)
    requires
        extends(old, new),
        sorts_ok(old, new),
        binds_sorted(old, new),
        rsorts_ok(old, new),
        rssat(old, k, r),
    ensures
        rssat(new, k, r),
{
    reveal(rssat);
    if k != Sort::Any {
        let d = choose|d: nat| rssat_n(old, k, r, d);
        let e = lemma_rssat_n_ext(old, new, k, r, d);
    }
}

pub(super) proof fn lemma_ssat_n_ext(old: &Store, new: &Store, k: Sort, t: Typ, d: nat)
    requires
        extends(old, new),
        sorts_ok(old, new),
        binds_sorted(old, new),
        rsorts_ok(old, new),
        ssat_n(old, k, t, d),
    ensures
        ssat(new, k, t),
    decreases d,
{
    reveal(ssat);
    if k == Sort::Any {
        lemma_ssat_any(new, t);
    } else {
        match res(old, t) {
            None => {
                lemma_res_none_ext(old, new, t);
                assert(ssat_n(new, k, t, 0nat));
            },
            Some(h) => {
                lemma_res_ext(old, new, t, h);
                lemma_res_stuck(old, t, h);
                match h {
                    Typ::Var(w) => match bound(new, w) {
                        None => {
                            lemma_res_of_stuck(new, h);
                            lemma_finer_trans(new.sort_at(w, u32::MAX), old.sort_at(w, u32::MAX), k);
                            assert(ssat_n(new, k, t, 0nat));
                        },
                        Some(u) => {
                            lemma_res_step(new, w, u);
                            lemma_ssat_finer(new, old.sort_at(w, u32::MAX), k, u);
                            let e = choose|e: nat| ssat_n(new, k, u, e);
                            assert(ssat_n(new, k, t, e));
                        },
                    },
                    Typ::Record(r) | Typ::Variant(r) => {
                        lemma_res_of_stuck(new, h);
                        let e = lemma_rssat_n_ext(old, new, k, r, (d - 1) as nat);
                        assert(ssat_n(new, k, t, e + 1));
                    },
                    _ => {
                        lemma_res_of_stuck(new, h);
                        assert(ssat_n(new, k, t, 0nat));
                    },
                }
            },
        }
    }
}

pub(super) proof fn lemma_rssat_n_ext(old: &Store, new: &Store, k: Sort, r: Rw, d: nat) -> (e: nat)
    requires
        extends(old, new),
        sorts_ok(old, new),
        binds_sorted(old, new),
        rsorts_ok(old, new),
        k != Sort::Any,
        rssat_n(old, k, r, d),
    ensures
        rssat_n(new, k, r, e),
    decreases d,
{
    reveal(ssat);
    match rres(old, r) {
        None => {
            lemma_rres_none_ext(old, new, r);
            0
        },
        Some(h) => {
            lemma_rres_ext(old, new, r, h);
            lemma_rres_stuck(old, r, h);
            match h {
                Rw::Var(v) => {
                    assert(rbound(old, v) is None);
                    match rbound(new, v) {
                        None => {
                            lemma_rres_of_stuck(new, h);
                            lemma_finer_trans(
                                new.row_sort_at(v, u32::MAX),
                                old.row_sort_at(v, u32::MAX),
                                k,
                            );
                            0
                        },
                        Some(u) => {
                            lemma_rres_step(new, v, u);
                            lemma_rssat_finer(new, old.row_sort_at(v, u32::MAX), k, u);
                            reveal(rssat);
                            choose|e: nat| rssat_n(new, k, u, e)
                        },
                    }
                },
                Rw::Ext(_, f, _, rest) => {
                    lemma_rres_of_stuck(new, h);
                    lemma_ssat_n_ext(old, new, k, *f, (d - 1) as nat);
                    let e1 = choose|e: nat| ssat_n(new, k, *f, e);
                    let e2 = lemma_rssat_n_ext(old, new, k, *rest, (d - 1) as nat);
                    let m = if e1 > e2 { e1 } else { e2 };
                    lemma_ssat_n_mono(new, k, *f, e1, m);
                    lemma_rssat_n_mono(new, k, *rest, e2, m);
                    m + 1
                },
                _ => {
                    lemma_rres_of_stuck(new, h);
                    0
                },
            }
        },
    }
}

} // verus!
