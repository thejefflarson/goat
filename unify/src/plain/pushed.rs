//! What pushing a variable's entries into the store does: the `pushed` relation, and the proofs
//! that it keeps the store sorted and `good`.

use super::*;
use vstd::prelude::*;

verus! {

/// The variable a type is, if it is one.
pub open spec fn ty_var(t: Ty) -> Option<u32> {
    match t {
        Ty::Var(y) => Some(y),
        _ => None,
    }
}

/// The head of the type reads as a variable the sort `k` can stand for, or as a constructor
/// with no parts that satisfies it.
pub open spec fn field_ok(s: &Store, k: Sort, f: Typ) -> bool {
    match res(s, f) {
        Some(Typ::Var(w)) => finer(s.sort_at(w, u32::MAX), k),
        Some(h) => leaf_ok(k, h),
        None => false,
    }
}

/// The row reads, through the row substitution, as entries with these field types and then
/// ends in `e`, which is `Empty` or a row variable.
pub open spec fn entries(s: &Store, r: Rw, fs: Seq<Typ>, e: Rw) -> bool
    decreases fs.len(),
{
    if fs.len() == 0 {
        rres(s, r) == Some(e)
    } else {
        match rres(s, r) {
            Some(Rw::Ext(_, f, _, rest)) => *f == fs[0] && entries(s, *rest, fs.drop_first(), e),
            _ => false,
        }
    }
}

/// The end of a record's row is `Empty` or a row variable.
pub open spec fn tail_end(e: Rw) -> bool {
    e == Rw::Empty || e is Var
}

/// The end of a record's row satisfies the sort `k`: a row variable is at least as fine.
pub open spec fn end_ok(s: &Store, k: Sort, e: Rw) -> bool {
    match e {
        Rw::Var(rv) => finer(s.row_sort_at(rv, u32::MAX), k),
        _ => true,
    }
}

/// What the kinds step leaves of row sorts when the record's row ends in `e`: a closed row
/// changes none, and an open one takes on the sort of the variable it ends in, which becomes one
/// of its old sort and `ks` and finer than both.
pub open spec fn row_pushed(s0: &Store, s: &Store, ks: Sort, e: Rw) -> bool {
    match e {
        Rw::Var(rv) => {
            &&& finer(s.row_sort_at(rv, u32::MAX), s0.row_sort_at(rv, u32::MAX))
            &&& finer(s.row_sort_at(rv, u32::MAX), ks)
            &&& (s.row_sort_at(rv, u32::MAX) == s0.row_sort_at(rv, u32::MAX) || s.row_sort_at(
                rv,
                u32::MAX,
            ) == ks)
            &&& forall|v: u32|
                #![trigger s.row_sort_at(v, u32::MAX)]
                v != rv ==> s.row_sort_at(v, u32::MAX) == s0.row_sort_at(v, u32::MAX)
        },
        _ => forall|v: u32|
            #![trigger s.row_sort_at(v, u32::MAX)]
            s.row_sort_at(v, u32::MAX) == s0.row_sort_at(v, u32::MAX),
    }
}

/// What walking the fields `fs` of a record leaves when `x` is the variable the record is bound
/// to: sorts only got finer, a variable other than `x` has the sort `ks` only if it is
/// the head of one of the fields (or kept its sort), and every field is a variable or constructor
/// with no parts that satisfies `ks`, and is not `x`.
pub open spec fn pushed(s0: &Store, s: &Store, ks: Sort, x: u32, fs: Seq<Typ>) -> bool {
    &&& forall|v: u32|
        #![trigger s.sort_at(v, u32::MAX)]
        v != x ==> finer(s.sort_at(v, u32::MAX), s0.sort_at(v, u32::MAX))
    &&& forall|v: u32|
        #![trigger s.sort_at(v, u32::MAX)]
        v != x ==> (s.sort_at(v, u32::MAX) == s0.sort_at(v, u32::MAX) || (s.sort_at(
            v,
            u32::MAX,
        ) == ks && exists|j: int|
            0 <= j < fs.len() && res(s, #[trigger] fs[j]) == Some(Typ::Var(v))))
    &&& forall|j: int|
        0 <= j < fs.len() ==> field_ok(s, ks, #[trigger] fs[j]) && res(s, fs[j]) != Some(
            Typ::Var(x),
        )
}

pub(super) proof fn lemma_same_tables(s: &Store, s2: &Store)
    requires
        s.subst == s2.subst,
        s.row_subst == s2.row_subst,
    ensures
        extends(s, s2),
        forall|v: u32| #[trigger] bound(s, v) == bound(s2, v),
        forall|v: u32| #[trigger] rbound(s, v) == rbound(s2, v),
{
    s.lemma_typ_at_follows_subst(s2);
    s.lemma_row_at_follows_row_subst(s2);
}

pub(super) proof fn lemma_res_same(s: &Store, s2: &Store, t: Typ)
    requires
        extends(s, s2),
        forall|v: u32| #[trigger] bound(s, v) == bound(s2, v),
    ensures
        res(s, t) == res(s2, t),
{
    match res(s, t) {
        Some(h) => {
            lemma_res_ext(s, s2, t, h);
            lemma_res_stuck(s, t, h);
            lemma_res_of_stuck(s2, h);
        },
        None => lemma_res_none_ext(s, s2, t),
    }
}

pub(super) proof fn lemma_rres_same(s: &Store, s2: &Store, r: Rw)
    requires
        extends(s, s2),
        forall|v: u32| #[trigger] rbound(s, v) == rbound(s2, v),
    ensures
        rres(s, r) == rres(s2, r),
{
    match rres(s, r) {
        Some(h) => {
            lemma_rres_ext(s, s2, r, h);
            lemma_rres_stuck(s, r, h);
            lemma_rres_of_stuck(s2, h);
        },
        None => lemma_rres_none_ext(s, s2, r),
    }
}

pub(super) proof fn lemma_entries_same(s: &Store, s2: &Store, r: Rw, fs: Seq<Typ>, e: Rw)
    requires
        extends(s, s2),
        forall|v: u32| #[trigger] rbound(s, v) == rbound(s2, v),
        entries(s, r, fs, e),
    ensures
        entries(s2, r, fs, e),
    decreases fs.len(),
{
    lemma_rres_same(s, s2, r);
    if fs.len() > 0 {
        if let Some(Rw::Ext(_, _, _, rest)) = rres(s, r) {
            lemma_entries_same(s, s2, *rest, fs.drop_first(), e);
        }
    }
}

pub(super) proof fn lemma_row_pushed_rebase(s0: &Store, s1: &Store, s2: &Store, ks: Sort, e: Rw)
    requires
        s1.row_kinds == s0.row_kinds,
        row_pushed(s1, s2, ks, e),
    ensures
        row_pushed(s0, s2, ks, e),
{
    assert forall|v: u32| #![trigger s1.row_sort_at(v, u32::MAX)]
        s1.row_sort_at(v, u32::MAX) == s0.row_sort_at(v, u32::MAX) by {
        s0.lemma_row_sorts_follow_row_kinds(s1, v, u32::MAX);
    }
}

/// A field step followed by a walk of the rest.
pub(super) proof fn lemma_pushed_trans(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    ks: Sort,
    x: u32,
    f: Typ,
    fs: Seq<Typ>,
)
    requires
        s1.subst == s0.subst,
        s2.subst == s1.subst,
        s1.row_subst == s0.row_subst,
        s2.row_subst == s1.row_subst,
        pushed(s0, s1, ks, x, seq![f]),
        pushed(s1, s2, ks, x, fs),
    ensures
        pushed(s0, s2, ks, x, seq![f].add(fs)),
{
    lemma_same_tables(s0, s1);
    lemma_same_tables(s1, s2);
    lemma_res_same(s1, s2, f);
    lemma_res_same(s0, s1, f);
    let all = seq![f].add(fs);
    assert forall|v: u32|
        #![trigger s2.sort_at(v, u32::MAX)]
        v != x implies finer(s2.sort_at(v, u32::MAX), s0.sort_at(v, u32::MAX)) by {
        lemma_finer_trans(
            s2.sort_at(v, u32::MAX),
            s1.sort_at(v, u32::MAX),
            s0.sort_at(v, u32::MAX),
        );
    }
    assert forall|v: u32|
        #![trigger s2.sort_at(v, u32::MAX)]
        v != x implies (s2.sort_at(v, u32::MAX) == s0.sort_at(v, u32::MAX) || (s2.sort_at(
        v,
        u32::MAX,
    ) == ks && exists|j: int|
        0 <= j < all.len() && res(s2, #[trigger] all[j]) == Some(Typ::Var(v)))) by {
        if s2.sort_at(v, u32::MAX) != s1.sort_at(v, u32::MAX) {
            let j = choose|j: int|
                0 <= j < fs.len() && res(s2, #[trigger] fs[j]) == Some(Typ::Var(v));
            assert(all[j + 1] == fs[j]);
        } else if s1.sort_at(v, u32::MAX) != s0.sort_at(v, u32::MAX) {
            assert(res(s1, f) == Some(Typ::Var(v)));
            assert(all[0] == f);
            assert(res(s2, all[0]) == Some(Typ::Var(v)));
        }
    }
    assert forall|j: int| 0 <= j < all.len() implies field_ok(s2, ks, #[trigger] all[j]) && res(
        s2,
        all[j],
    ) != Some(Typ::Var(x)) by {
        if j == 0 {
            assert(all[0] == f);
            assert(field_ok(s1, ks, f));
            if let Some(Typ::Var(w)) = res(s2, f) {
                lemma_finer_trans(s2.sort_at(w, u32::MAX), s1.sort_at(w, u32::MAX), ks);
            }
        } else {
            assert(all[j] == fs[j - 1]);
        }
    }
}

pub(super) proof fn lemma_entries_rssat(s: &Store, k: Sort, r: Rw, fs: Seq<Typ>, e: Rw)
    requires
        k != Sort::Any,
        tail_end(e),
        end_ok(s, k, e),
        entries(s, r, fs, e),
        forall|j: int| 0 <= j < fs.len() ==> field_ok(s, k, #[trigger] fs[j]),
    ensures
        rssat_n(s, k, r, fs.len()),
    decreases fs.len(),
{
    if let Some(Rw::Ext(_, f, _, rest)) = rres(s, r) {
        if fs.len() > 0 {
            assert(field_ok(s, k, fs[0]));
            assert forall|j: int| 0 <= j < fs.drop_first().len() implies field_ok(
                s,
                k,
                #[trigger] fs.drop_first()[j],
            ) by {
                assert(fs.drop_first()[j] == fs[j + 1]);
            }
            lemma_entries_rssat(s, k, *rest, fs.drop_first(), e);
            assert(ssat_n(s, k, *f, (fs.len() - 1) as nat));
        }
    }
}

/// A record whose fields are the entries `fs` satisfies `ks` when each field does.
/// A record, or a variant when `variant` is set.
pub open spec fn row_typ(kind: RowKind, r: Rw) -> Typ {
    match kind {
        RowKind::Record => Typ::Record(r),
        RowKind::Variant => Typ::Variant(r),
    }
}

pub(super) proof fn lemma_ssat_record(s: &Store, ks: Sort, kind: RowKind, r: Rw, fs: Seq<Typ>, e: Rw)
    requires
        ks != Sort::Literal,
        kind is Variant ==> ks == Sort::Any || ks == Sort::Eq,
        tail_end(e),
        end_ok(s, ks, e),
        entries(s, r, fs, e),
        forall|j: int| 0 <= j < fs.len() ==> field_ok(s, ks, #[trigger] fs[j]),
    ensures
        ssat(s, ks, row_typ(kind, r)),
{
    reveal(ssat);
    let t = row_typ(kind, r);
    if ks == Sort::Any {
        assert(ssat_n(s, ks, t, 0nat));
    } else {
        lemma_res_of_stuck(s, t);
        lemma_entries_rssat(s, ks, r, fs, e);
        assert(ssat_n(s, ks, t, fs.len() + 1));
    }
}

pub(super) proof fn lemma_rsat_find(sg: Subst, k: Sort, rb: Rw, l: Seq<char>, bv: Seq<u32>)
    requires
        rsat_b(sg, k, rb, bv),
        rfind_t(rb, l) is Some,
    ensures
        sat_b(sg, k, rfind_t(rb, l)->Some_0.0, bv),
        rsat_b(sg, k, rfind_t(rb, l)->Some_0.2, bv),
    decreases rb,
{
    match rb {
        Rw::Ext(l2, t, m, rest) => if l2 != l {
            lemma_rsat_find(sg, k, *rest, l, bv);
        },
        Rw::Maybe(l2, p, t, m, rest) => if l2 != l {
            lemma_rsat_find(sg, k, *rest, l, bv);
        },
        _ => {},
    }
}

/// The fields of a row that is, up to `req`, a row whose entries satisfy `ks`, satisfy it up to
/// `req` too.
pub(super) proof fn lemma_entries_sat(
    sg: Subst,
    s0: &Store,
    ks: Sort,
    rw: Rw,
    fs: Seq<Typ>,
    e: Rw,
    rb: Rw,
)
    requires
        respects(sg, s0),
        entries(s0, rw, fs, e),
        kr_all(apply_rw(sg, rw), rb),
        rsat_b(sg, ks, rb, Seq::empty()),
    ensures
        forall|j: int|
            0 <= j < fs.len() ==> exists|t: Typ|
                kall(apply(sg, #[trigger] fs[j]), t) && sat_b(sg, ks, t, Seq::empty()),
        e is Var ==> exists|r: Rw|
            kr_all(apply_rw(sg, e), r) && rsat_b(sg, ks, r, Seq::empty()),
    decreases fs.len(),
{
    if fs.len() == 0 {
        lemma_apply_rres(sg, s0, rw, e);
        lemma_kr_all_sym(apply_rw(sg, rw), apply_rw(sg, e));
        lemma_kr_all_trans(apply_rw(sg, e), apply_rw(sg, rw), rb);
    } else {
        if let Some(Rw::Ext(l, f, m, rest)) = rres(s0, rw) {
            let h = Rw::Ext(l, f, m, rest);
            lemma_apply_rres(sg, s0, rw, h);
            lemma_kr_all_sym(apply_rw(sg, rw), apply_rw(sg, h));
            lemma_kr_all_trans(apply_rw(sg, h), apply_rw(sg, rw), rb);
            lemma_kr_all_find(l, apply(sg, *f), apply(sg, *m), apply_rw(sg, *rest), rb);
            lemma_rsat_find(sg, ks, rb, l, Seq::empty());
            let fr = rfind_t(rb, l)->Some_0.2;
            lemma_entries_sat(sg, s0, ks, *rest, fs.drop_first(), e, fr);
            assert forall|j: int|
                0 <= j < fs.len() implies exists|t: Typ|
                kall(apply(sg, #[trigger] fs[j]), t) && sat_b(sg, ks, t, Seq::empty()) by {
                if j == 0 {
                    assert(kall(apply(sg, fs[0]), rfind_t(rb, l)->Some_0.0));
                } else {
                    assert(fs.drop_first()[j - 1] == fs[j]);
                }
            }
        }
    }
}

/// A substitution that satisfies the old sorts, and gives the record's row an image `rb` that
/// satisfies `ks`, satisfies the sorts after the walk of the fields of the record: a variable
/// whose sort became `ks` stands for one of the fields (or ends the row), and those satisfy it.
pub(super) proof fn lemma_sorted_pushed_core(
    sg: Subst,
    s0: &Store,
    s: &Store,
    x: u32,
    ks: Sort,
    rw: Rw,
    fs: Seq<Typ>,
    e: Rw,
    rb: Rw,
)
    requires
        respects(sg, s0),
        tail_end(e),
        s.subst == s0.subst,
        s.row_subst == s0.row_subst,
        entries(s0, rw, fs, e),
        pushed(s0, s, ks, x, fs),
        row_pushed(s0, s, ks, e),
        ks != Sort::Any ==> kr_all(apply_rw(sg, rw), rb) && rsat_b(sg, ks, rb, Seq::empty()),
    ensures
        forall|v: u32|
            #![trigger s.sort_at(v, u32::MAX)]
            v != x ==> exists|t: Typ|
                kall((sg.ty)(v), t) && sat_b(sg, s.sort_at(v, u32::MAX), t, Seq::empty()),
        forall|v: u32|
            #![trigger s.row_sort_at(v, u32::MAX)]
            exists|r: Rw|
                kr_all((sg.row)(v), r) && rsat_b(sg, s.row_sort_at(v, u32::MAX), r, Seq::empty()),
{
    lemma_same_tables(s0, s);
    if ks != Sort::Any {
        lemma_entries_sat(sg, s0, ks, rw, fs, e, rb);
    }
    assert forall|v: u32|
        #![trigger s.sort_at(v, u32::MAX)]
        v != x implies exists|t: Typ|
        kall((sg.ty)(v), t) && sat_b(sg, s.sort_at(v, u32::MAX), t, Seq::empty()) by {
        let t0 = choose|t: Typ|
            kall((sg.ty)(v), t) && sat_b(sg, s0.sort_at(v, u32::MAX), t, Seq::empty());
        if s.sort_at(v, u32::MAX) != s0.sort_at(v, u32::MAX) {
            if ks == Sort::Any {
                lemma_kall_refl((sg.ty)(v));
                lemma_sat_any(sg, (sg.ty)(v), Seq::empty());
            } else {
                let j = choose|j: int|
                    0 <= j < fs.len() && res(s, #[trigger] fs[j]) == Some(Typ::Var(v));
                lemma_res_same(s0, s, fs[j]);
                lemma_apply_res(sg, s0, fs[j], Typ::Var(v));
                let t = choose|t: Typ| kall(apply(sg, fs[j]), t) && sat_b(sg, ks, t, Seq::empty());
                lemma_kall_sym(apply(sg, fs[j]), (sg.ty)(v));
                lemma_kall_trans((sg.ty)(v), apply(sg, fs[j]), t);
            }
        }
    }
    assert forall|v: u32|
        #![trigger s.row_sort_at(v, u32::MAX)]
        exists|r: Rw|
            kr_all((sg.row)(v), r) && rsat_b(sg, s.row_sort_at(v, u32::MAX), r, Seq::empty()) by {
        let r0 = choose|r: Rw|
            kr_all((sg.row)(v), r) && rsat_b(sg, s0.row_sort_at(v, u32::MAX), r, Seq::empty());
        if s.row_sort_at(v, u32::MAX) == s0.row_sort_at(v, u32::MAX) {
            assert(kr_all((sg.row)(v), r0) && rsat_b(
                sg,
                s.row_sort_at(v, u32::MAX),
                r0,
                Seq::empty(),
            ));
        } else if let Rw::Var(rv) = e {
            if v == rv {
                if ks == Sort::Any {
                    lemma_kr_all_refl((sg.row)(v));
                    lemma_rsat_any(sg, (sg.row)(v), Seq::empty());
                }
            }
        }
    }
}

/// `lemma_sorted_pushed_core` for the variable `x` the record or variant is bound to: `x`'s image
/// satisfies its sort and is, up to `req`, the record or variant.
#[allow(clippy::too_many_arguments)]
pub(super) proof fn lemma_sorted_pushed(
    sg: Subst,
    s0: &Store,
    s: &Store,
    x: u32,
    kind: RowKind,
    rw: Rw,
    fs: Seq<Typ>,
    e: Rw,
)
    requires
        respects(sg, s0),
        tail_end(e),
        s.subst == s0.subst,
        s.row_subst == s0.row_subst,
        entries(s0, rw, fs, e),
        pushed(s0, s, s0.sort_at(x, u32::MAX), x, fs),
        row_pushed(s0, s, s0.sort_at(x, u32::MAX), e),
        kall((sg.ty)(x), row_typ(kind, apply_rw(sg, rw))),
    ensures
        forall|v: u32|
            #![trigger s.sort_at(v, u32::MAX)]
            v != x ==> exists|t: Typ|
                kall((sg.ty)(v), t) && sat_b(sg, s.sort_at(v, u32::MAX), t, Seq::empty()),
        forall|v: u32|
            #![trigger s.row_sort_at(v, u32::MAX)]
            exists|r: Rw|
                kr_all((sg.row)(v), r) && rsat_b(sg, s.row_sort_at(v, u32::MAX), r, Seq::empty()),
{
    let ks = s0.sort_at(x, u32::MAX);
    if ks == Sort::Any {
        lemma_sorted_pushed_core(sg, s0, s, x, ks, rw, fs, e, rw);
    } else {
        let tx = choose|t: Typ| kall((sg.ty)(x), t) && sat_b(sg, ks, t, Seq::empty());
        let tr = row_typ(kind, apply_rw(sg, rw));
        lemma_kall_sym((sg.ty)(x), tr);
        lemma_kall_trans(tr, (sg.ty)(x), tx);
        if kind is Variant && !(tx is Variant) || kind is Record && !(tx is Record) {
            lemma_kall_clash(tr, tx);
        }
        match tx {
            Typ::Record(rb) | Typ::Variant(rb) => {
                lemma_kall_rows(apply_rw(sg, rw), rb);
                lemma_sorted_pushed_core(sg, s0, s, x, ks, rw, fs, e, rb);
            },
            _ => {},
        }
    }
}

pub(super) proof fn lemma_fields_after(sp: &Store, s: &Store, ks: Sort, x: u32, fs: Seq<Typ>)
    requires
        extends(sp, s),
        forall|v: u32| v != x ==> #[trigger] bound(s, v) == bound(sp, v),
        forall|v: u32| v != x ==> #[trigger] s.sort_at(v, u32::MAX) == sp.sort_at(v, u32::MAX),
        forall|j: int|
            0 <= j < fs.len() ==> field_ok(sp, ks, #[trigger] fs[j]) && res(sp, fs[j]) != Some(
                Typ::Var(x),
            ),
    ensures
        forall|j: int| 0 <= j < fs.len() ==> field_ok(s, ks, #[trigger] fs[j]),
{
    assert forall|j: int| 0 <= j < fs.len() implies field_ok(s, ks, #[trigger] fs[j]) by {
        let h = res(sp, fs[j])->Some_0;
        lemma_res_ext(sp, s, fs[j], h);
        lemma_res_stuck(sp, fs[j], h);
        lemma_res_of_stuck(s, h);
    }
}

/// Binding `x` to a record, after the walk of its fields, leaves a `good` store.
pub(super) proof fn lemma_good_of_rec(s0: &Store, s: &Store, x: u32, tt: Typ)
    requires
        extends(s0, s),
        lacks_grow(s0, s),
        s.limit() == s0.limit(),
        rsorts_ok(s0, s),
        bound(s0, x) is None,
        forall|v: u32| v != x ==> #[trigger] bound(s, v) == bound(s0, v),
        forall|v: u32| #[trigger] rbound(s, v) == rbound(s0, v),
        bound(s, x) == Some(tt),
        forall|v: u32|
            v != x ==> finer(#[trigger] s.sort_at(v, u32::MAX), s0.sort_at(v, u32::MAX)),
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
}

} // verus!
