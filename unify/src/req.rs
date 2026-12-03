//! Finished types and rows up to `req`, as an equivalence relation.
//!
//! `kt` is equality of finished types to `n` levels with the entries of every record or variant
//! row matched up to reordering (`rperm`): two rows are related when they end alike and, for each
//! label, the entries with that label, in order, are related pairwise. Unlike the unifier's own
//! `teq_to` (`plain.rs`), whose swap rule spends a level on every entry, it is reflexive,
//! symmetric and transitive at each depth (`lemma_kt_refl`, `lemma_kt_sym`, `lemma_kt_trans`),
//! and `rperm` can be taken apart a label at a time (`lemma_rperm_find`).

use vstd::prelude::*;

verus! {

#[cfg(verus_keep_ghost)]
use crate::store::{Rw, Typ};

/// `rfind_k` on a finished row: the first entry labeled `l`, with the entries ahead of it kept.
pub open spec fn rfind_t(r: Rw, l: Seq<char>) -> Option<(Typ, Typ, Rw)>
    decreases r,
{
    match r {
        Rw::Ext(l2, t, m, rest) => if l2 == l {
            Some((*t, *m, *rest))
        } else {
            match rfind_t(*rest, l) {
                Some((ft, fm, fr)) => Some((ft, fm, Rw::Ext(l2, t, m, Box::new(fr)))),
                None => None,
            }
        },
        _ => None,
    }
}

/// The field and flag of each entry of the row labeled `l`, in order, among the entries before
/// the row ends (in a variable, `Empty` or an entry of uncertain presence).
pub open spec fn rcols(r: Rw, l: Seq<char>) -> Seq<(Typ, Typ)>
    decreases r,
{
    match r {
        Rw::Ext(l2, t, m, rest) => if l2 == l {
            seq![(*t, *m)].add(rcols(*rest, l))
        } else {
            rcols(*rest, l)
        },
        _ => Seq::empty(),
    }
}

/// What the row ends in.
pub open spec fn rtail(r: Rw) -> Rw
    decreases r,
{
    match r {
        Rw::Ext(_, _, _, rest) => rtail(*rest),
        _ => r,
    }
}

/// The two lists have one length and `eq` relates them pairwise, field and flag.
pub open spec fn cols_rel(
    eq: spec_fn(Typ, Typ) -> bool,
    p: Seq<(Typ, Typ)>,
    q: Seq<(Typ, Typ)>,
) -> bool {
    &&& p.len() == q.len()
    &&& forall|i: int|
        #![trigger p[i], q[i]]
        0 <= i < p.len() ==> eq(p[i].0, q[i].0) && eq(p[i].1, q[i].1)
}

/// The rows end alike and, label by label, their entries are related by `eq`.
pub open spec fn rperm(eq: spec_fn(Typ, Typ) -> bool, ra: Rw, rb: Rw) -> bool {
    &&& rtail(ra) == rtail(rb)
    &&& forall|l: Seq<char>| #[trigger] cols_rel(eq, rcols(ra, l), rcols(rb, l))
}

pub proof fn lemma_rfind_cols(r: Rw, l: Seq<char>)
    ensures
        match rfind_t(r, l) {
            Some((ft, fm, fr)) => {
                &&& r is Ext
                &&& rcols(r, l).len() > 0
                &&& rcols(r, l)[0] == (ft, fm)
                &&& rcols(fr, l) == rcols(r, l).drop_first()
                &&& forall|l2: Seq<char>| l2 != l ==> #[trigger] rcols(fr, l2) == rcols(r, l2)
                &&& rtail(fr) == rtail(r)
            },
            None => rcols(r, l).len() == 0,
        },
    decreases r,
{
    if let Rw::Ext(l2, t, m, rest) = r {
        if l2 == l {
            assert(rcols(r, l) == seq![(*t, *m)].add(rcols(*rest, l)));
            assert(rcols(*rest, l) =~= rcols(r, l).drop_first());
            assert forall|l3: Seq<char>| l3 != l implies #[trigger] rcols(*rest, l3) == rcols(
                r,
                l3,
            ) by {}
        } else {
            lemma_rfind_cols(*rest, l);
            if let Some((ft, fm, fr)) = rfind_t(*rest, l) {
                let nr = Rw::Ext(l2, t, m, Box::new(fr));
                assert(rcols(nr, l) == rcols(fr, l));
                assert(rcols(r, l) == rcols(*rest, l));
                assert forall|l3: Seq<char>| l3 != l implies #[trigger] rcols(nr, l3) == rcols(
                    r,
                    l3,
                ) by {
                    assert(rcols(fr, l3) == rcols(*rest, l3));
                    if l2 == l3 {
                        assert(rcols(nr, l3) == seq![(*t, *m)].add(rcols(fr, l3)));
                        assert(rcols(r, l3) == seq![(*t, *m)].add(rcols(*rest, l3)));
                    }
                }
            }
        }
    }
}

pub proof fn lemma_cols_at(eq: spec_fn(Typ, Typ) -> bool, p: Seq<(Typ, Typ)>, q: Seq<(Typ, Typ)>, i: int)
    requires
        cols_rel(eq, p, q),
        0 <= i < p.len(),
    ensures
        eq(p[i].0, q[i].0),
        eq(p[i].1, q[i].1),
{
}

proof fn lemma_cols_refl(eq: spec_fn(Typ, Typ) -> bool, p: Seq<(Typ, Typ)>)
    requires
        forall|a: Typ| #[trigger] eq(a, a),
    ensures
        cols_rel(eq, p, p),
{
    assert forall|i: int| #![trigger p[i]] 0 <= i < p.len() implies eq(p[i].0, p[i].0) && eq(p[i].1, p[i].1) by {
        assert(eq(p[i].0, p[i].0));
        assert(eq(p[i].1, p[i].1));
    }
}

pub proof fn lemma_rperm_refl(eq: spec_fn(Typ, Typ) -> bool, r: Rw)
    requires
        forall|a: Typ| #[trigger] eq(a, a),
    ensures
        rperm(eq, r, r),
{
    assert forall|l: Seq<char>| #[trigger] cols_rel(eq, rcols(r, l), rcols(r, l)) by {
        lemma_cols_refl(eq, rcols(r, l));
    }
}

pub proof fn lemma_rperm_sym(eq: spec_fn(Typ, Typ) -> bool, ra: Rw, rb: Rw)
    requires
        forall|a: Typ, b: Typ| eq(a, b) ==> #[trigger] eq(b, a),
        rperm(eq, ra, rb),
    ensures
        rperm(eq, rb, ra),
{
    assert forall|l: Seq<char>| #[trigger] cols_rel(eq, rcols(rb, l), rcols(ra, l)) by {
        assert(cols_rel(eq, rcols(ra, l), rcols(rb, l)));
        let (p, q) = (rcols(ra, l), rcols(rb, l));
        assert forall|i: int| #![trigger q[i], p[i]] 0 <= i < q.len() implies eq(q[i].0, p[i].0) && eq(q[i].1, p[i].1) by {
            assert(eq(p[i].0, q[i].0) && eq(p[i].1, q[i].1));
        }
    }
}

pub proof fn lemma_rperm_trans(eq: spec_fn(Typ, Typ) -> bool, ra: Rw, rb: Rw, rc: Rw)
    requires
        forall|a: Typ, b: Typ, c: Typ|
            #![trigger eq(a, b), eq(b, c)]
            eq(a, b) && eq(b, c) ==> eq(a, c),
        rperm(eq, ra, rb),
        rperm(eq, rb, rc),
    ensures
        rperm(eq, ra, rc),
{
    assert forall|l: Seq<char>| #[trigger] cols_rel(eq, rcols(ra, l), rcols(rc, l)) by {
        assert(cols_rel(eq, rcols(ra, l), rcols(rb, l)));
        assert(cols_rel(eq, rcols(rb, l), rcols(rc, l)));
        let (p, q, r) = (rcols(ra, l), rcols(rb, l), rcols(rc, l));
        assert forall|i: int| #![trigger p[i], r[i]] 0 <= i < p.len() implies eq(p[i].0, r[i].0) && eq(p[i].1, r[i].1) by {
            assert(eq(p[i].0, q[i].0) && eq(q[i].0, r[i].0));
            assert(eq(p[i].1, q[i].1) && eq(q[i].1, r[i].1));
        }
    }
}

/// A row that starts with an entry is related to another when the other has an entry with that
/// label, the two entries are related, and the rest of the first is related to what is left of
/// the other once its first entry with the label is taken out.
pub proof fn lemma_rperm_find(
    eq: spec_fn(Typ, Typ) -> bool,
    l: Seq<char>,
    t: Typ,
    m: Typ,
    r1: Rw,
    rb: Rw,
)
    ensures
        rperm(eq, Rw::Ext(l, Box::new(t), Box::new(m), Box::new(r1)), rb) <==> match rfind_t(rb, l) {
            Some((ft, fm, fr)) => eq(t, ft) && eq(m, fm) && rperm(eq, r1, fr),
            None => false,
        },
{
    let ra = Rw::Ext(l, Box::new(t), Box::new(m), Box::new(r1));
    lemma_rfind_cols(rb, l);
    assert(rcols(ra, l) == seq![(t, m)].add(rcols(r1, l)));
    assert(rtail(ra) == rtail(r1));
    if rperm(eq, ra, rb) {
        assert(cols_rel(eq, rcols(ra, l), rcols(rb, l)));
        let (p, q) = (rcols(ra, l), rcols(rb, l));
        assert(p.len() > 0);
        if let Some((ft, fm, fr)) = rfind_t(rb, l) {
            lemma_cols_at(eq, p, q, 0);
            assert forall|l2: Seq<char>| #[trigger] cols_rel(
                eq,
                rcols(r1, l2),
                rcols(fr, l2),
            ) by {
                assert(cols_rel(eq, rcols(ra, l2), rcols(rb, l2)));
                if l2 == l {
                    let (c1, c2) = (rcols(r1, l), rcols(fr, l));
                    assert(c2 == q.drop_first());
                    assert forall|i: int| #![trigger c1[i], c2[i]] 0 <= i < c1.len() implies eq(c1[i].0, c2[i].0) && eq(c1[i].1, c2[i].1) by {
                        assert(p[i + 1] == c1[i]);
                        assert(q[i + 1] == c2[i]);
                        lemma_cols_at(eq, p, q, i + 1);
                    }
                } else {
                    assert(rcols(ra, l2) == rcols(r1, l2));
                    assert(rcols(fr, l2) == rcols(rb, l2));
                }
            }
        }
    }
    if let Some((ft, fm, fr)) = rfind_t(rb, l) {
        if eq(t, ft) && eq(m, fm) && rperm(eq, r1, fr) {
            assert forall|l2: Seq<char>| #[trigger] cols_rel(
                eq,
                rcols(ra, l2),
                rcols(rb, l2),
            ) by {
                assert(cols_rel(eq, rcols(r1, l2), rcols(fr, l2)));
                if l2 == l {
                    let (p, q) = (rcols(ra, l), rcols(rb, l));
                    let (c1, c2) = (rcols(r1, l), rcols(fr, l));
                    assert(q == seq![(ft, fm)].add(c2)) by {
                        assert(q.drop_first() == c2);
                        assert(q[0] == (ft, fm));
                        assert(q =~= seq![q[0]].add(q.drop_first()));
                    }
                    assert forall|i: int| #![trigger p[i], q[i]] 0 <= i < p.len() implies eq(p[i].0, q[i].0) && eq(p[i].1, q[i].1) by {
                        if i > 0 {
                            assert(p[i] == c1[i - 1]);
                            assert(q[i] == c2[i - 1]);
                            lemma_cols_at(eq, c1, c2, i - 1);
                        }
                    }
                } else {
                    assert(rcols(ra, l2) == rcols(r1, l2));
                    assert(rcols(fr, l2) == rcols(rb, l2));
                }
            }
        }
    }
}

/// `eqv_args`-style pairwise relation of argument lists.
pub open spec fn kt_args(n: nat, xs: Seq<Typ>, ys: Seq<Typ>) -> bool
    decreases n, 2nat, xs.len(),
{
    if xs.len() != ys.len() {
        false
    } else if xs.len() == 0 {
        true
    } else {
        kt(n, xs[0], ys[0]) && kt_args(n, xs.drop_first(), ys.drop_first())
    }
}

/// `kt` at `n` levels, as a relation to hand to `rperm`.
pub open spec fn kt_eq(n: nat) -> spec_fn(Typ, Typ) -> bool
    decreases n, 2nat,
{
    |a: Typ, b: Typ| kt(n, a, b)
}

/// Two finished types are equal to `n` levels, with record and variant rows up to reordering.
/// Any pair of heads that is not two functions, two records or two variants is equal when it is
/// the same type.
pub open spec fn kt(n: nat, u: Typ, v: Typ) -> bool
    decreases n, 1nat,
{
    if n == 0 {
        true
    } else {
        match (u, v) {
            (Typ::Func(xs, r), Typ::Func(ys, q)) => {
                kt_args((n - 1) as nat, xs, ys) && kt((n - 1) as nat, *r, *q)
            },
            (Typ::Record(ra), Typ::Record(rb)) => {
                rperm(kt_eq((n - 1) as nat), ra, rb)
            },
            (Typ::Variant(ra), Typ::Variant(rb)) => {
                rperm(kt_eq((n - 1) as nat), ra, rb)
            },
            _ => u == v,
        }
    }
}

/// The two finished types are equal to every depth up to `req`.
pub open spec fn kall(u: Typ, v: Typ) -> bool {
    forall|n: nat| #[trigger] kt(n, u, v)
}

/// The two finished rows are related to every depth.
pub open spec fn kr_all(ra: Rw, rb: Rw) -> bool {
    forall|n: nat| #[trigger] rperm(kt_eq(n), ra, rb)
}

pub proof fn lemma_kt_args_at(n: nat, xs: Seq<Typ>, ys: Seq<Typ>, i: int)
    requires
        kt_args(n, xs, ys),
        0 <= i < xs.len(),
    ensures
        kt(n, xs[i], ys[i]),
    decreases xs.len(),
{
    if i > 0 {
        lemma_kt_args_at(n, xs.drop_first(), ys.drop_first(), i - 1);
    }
}

pub proof fn lemma_kt_args_all(n: nat, xs: Seq<Typ>, ys: Seq<Typ>)
    requires
        xs.len() == ys.len(),
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] kt(n, xs[i], ys[i]),
    ensures
        kt_args(n, xs, ys),
    decreases xs.len(),
{
    reveal_with_fuel(kt_args, 2);
    if xs.len() > 0 {
        assert forall|i: int|
            0 <= i < xs.drop_first().len() implies #[trigger] kt(
            n,
            xs.drop_first()[i],
            ys.drop_first()[i],
        ) by {
            assert(xs.drop_first()[i] == xs[i + 1]);
            assert(ys.drop_first()[i] == ys[i + 1]);
            assert(kt(n, xs[i + 1], ys[i + 1]));
        }
        assert(kt(n, xs[0], ys[0]));
        lemma_kt_args_all(n, xs.drop_first(), ys.drop_first());
    }
}

pub proof fn lemma_kt_refl(n: nat, u: Typ)
    ensures
        kt(n, u, u),
    decreases n,
{
    reveal_with_fuel(kt, 2);
    if n > 0 {
        let m = (n - 1) as nat;
        let eq = kt_eq(m);
        assert forall|a: Typ| #[trigger] eq(a, a) by {
            lemma_kt_refl(m, a);
        }
        match u {
            Typ::Func(xs, r) => {
                assert forall|i: int| 0 <= i < xs.len() implies #[trigger] kt(m, xs[i], xs[i]) by {
                    lemma_kt_refl(m, xs[i]);
                }
                lemma_kt_args_all(m, xs, xs);
                lemma_kt_refl(m, *r);
            },
            Typ::Record(r) => lemma_rperm_refl(eq, r),
            Typ::Variant(r) => lemma_rperm_refl(eq, r),
            _ => {},
        }
    }
}

pub proof fn lemma_kt_sym(n: nat, u: Typ, v: Typ)
    requires
        kt(n, u, v),
    ensures
        kt(n, v, u),
    decreases n,
{
    reveal_with_fuel(kt, 2);
    if n > 0 {
        let m = (n - 1) as nat;
        let eq = kt_eq(m);
        assert forall|a: Typ, b: Typ| eq(a, b) implies #[trigger] eq(b, a) by {
            {
                lemma_kt_sym(m, a, b);
            }
        }
        match (u, v) {
            (Typ::Func(xs, r), Typ::Func(ys, q)) => {
                assert forall|i: int| 0 <= i < ys.len() implies #[trigger] kt(m, ys[i], xs[i]) by {
                    lemma_kt_args_at(m, xs, ys, i);
                    lemma_kt_sym(m, xs[i], ys[i]);
                }
                lemma_kt_args_all(m, ys, xs);
                lemma_kt_sym(m, *r, *q);
            },
            (Typ::Record(ra), Typ::Record(rb)) => lemma_rperm_sym(eq, ra, rb),
            (Typ::Variant(ra), Typ::Variant(rb)) => lemma_rperm_sym(eq, ra, rb),
            _ => {},
        }
    }
}

pub proof fn lemma_kt_trans(n: nat, u: Typ, v: Typ, w: Typ)
    requires
        kt(n, u, v),
        kt(n, v, w),
    ensures
        kt(n, u, w),
    decreases n,
{
    reveal_with_fuel(kt, 2);
    if n > 0 {
        let m = (n - 1) as nat;
        let eq = kt_eq(m);
        assert forall|a: Typ, b: Typ, c: Typ|
            #![trigger eq(a, b), eq(b, c)]
            eq(a, b) && eq(b, c) implies eq(a, c) by {
            {
                lemma_kt_trans(m, a, b, c);
            }
        }
        match (u, v, w) {
            (Typ::Func(xs, r), Typ::Func(ys, q), Typ::Func(zs, p)) => {
                assert forall|i: int| 0 <= i < xs.len() implies #[trigger] kt(m, xs[i], zs[i]) by {
                    lemma_kt_args_at(m, xs, ys, i);
                    lemma_kt_args_at(m, ys, zs, i);
                    lemma_kt_trans(m, xs[i], ys[i], zs[i]);
                }
                lemma_kt_args_all(m, xs, zs);
                lemma_kt_trans(m, *r, *q, *p);
            },
            (Typ::Record(ra), Typ::Record(rb), Typ::Record(rc)) => lemma_rperm_trans(
                eq,
                ra,
                rb,
                rc,
            ),
            (Typ::Variant(ra), Typ::Variant(rb), Typ::Variant(rc)) => lemma_rperm_trans(
                eq,
                ra,
                rb,
                rc,
            ),
            _ => {},
        }
    }
}


pub proof fn lemma_kall_refl(u: Typ)
    ensures
        kall(u, u),
{
    assert forall|n: nat| #[trigger] kt(n, u, u) by {
        lemma_kt_refl(n, u);
    }
}

pub proof fn lemma_kall_sym(u: Typ, v: Typ)
    requires
        kall(u, v),
    ensures
        kall(v, u),
{
    assert forall|n: nat| #[trigger] kt(n, v, u) by {
        lemma_kt_sym(n, u, v);
    }
}

pub proof fn lemma_kall_trans(u: Typ, v: Typ, w: Typ)
    requires
        kall(u, v),
        kall(v, w),
    ensures
        kall(u, w),
{
    assert forall|n: nat| #[trigger] kt(n, u, w) by {
        lemma_kt_trans(n, u, v, w);
    }
}

pub proof fn lemma_kr_all_refl(r: Rw)
    ensures
        kr_all(r, r),
{
    assert forall|n: nat| #[trigger] rperm(kt_eq(n), r, r) by {
        assert forall|a: Typ| #[trigger] kt_eq(n)(a, a) by {
            lemma_kt_refl(n, a);
        }
        lemma_rperm_refl(kt_eq(n), r);
    }
}

pub proof fn lemma_kr_all_sym(ra: Rw, rb: Rw)
    requires
        kr_all(ra, rb),
    ensures
        kr_all(rb, ra),
{
    assert forall|n: nat| #[trigger] rperm(kt_eq(n), rb, ra) by {
        assert(rperm(kt_eq(n), ra, rb));
        assert forall|a: Typ, b: Typ| kt_eq(n)(a, b) implies #[trigger] kt_eq(n)(b, a) by {
            lemma_kt_sym(n, a, b);
        }
        lemma_rperm_sym(kt_eq(n), ra, rb);
    }
}

pub proof fn lemma_kr_all_trans(ra: Rw, rb: Rw, rc: Rw)
    requires
        kr_all(ra, rb),
        kr_all(rb, rc),
    ensures
        kr_all(ra, rc),
{
    assert forall|n: nat| #[trigger] rperm(kt_eq(n), ra, rc) by {
        assert(rperm(kt_eq(n), ra, rb));
        assert(rperm(kt_eq(n), rb, rc));
        assert forall|a: Typ, b: Typ, c: Typ|
            #![trigger kt_eq(n)(a, b), kt_eq(n)(b, c)]
            kt_eq(n)(a, b) && kt_eq(n)(b, c) implies kt_eq(n)(a, c) by {
            lemma_kt_trans(n, a, b, c);
        }
        lemma_rperm_trans(kt_eq(n), ra, rb, rc);
    }
}

/// Two records, or two variants, are related when their rows are.
pub proof fn lemma_kall_rows(ra: Rw, rb: Rw)
    ensures
        kall(Typ::Record(ra), Typ::Record(rb)) <==> kr_all(ra, rb),
        kall(Typ::Variant(ra), Typ::Variant(rb)) <==> kr_all(ra, rb),
{
    reveal_with_fuel(kt, 2);
    if kall(Typ::Record(ra), Typ::Record(rb)) {
        assert forall|n: nat| #[trigger] rperm(kt_eq(n), ra, rb) by {
            assert(kt((n + 1) as nat, Typ::Record(ra), Typ::Record(rb)));
        }
    }
    if kall(Typ::Variant(ra), Typ::Variant(rb)) {
        assert forall|n: nat| #[trigger] rperm(kt_eq(n), ra, rb) by {
            assert(kt((n + 1) as nat, Typ::Variant(ra), Typ::Variant(rb)));
        }
    }
    if kr_all(ra, rb) {
        assert forall|n: nat| #[trigger] kt(n, Typ::Record(ra), Typ::Record(rb)) by {
            if n > 0 {
                assert(rperm(kt_eq((n - 1) as nat), ra, rb));
            }
        }
        assert forall|n: nat| #[trigger] kt(n, Typ::Variant(ra), Typ::Variant(rb)) by {
            if n > 0 {
                assert(rperm(kt_eq((n - 1) as nat), ra, rb));
            }
        }
    }
}

/// Two types that are not both functions, both records or both variants are related only when
/// they are the same.
pub proof fn lemma_kall_clash(u: Typ, v: Typ)
    requires
        !(u is Func && v is Func),
        !(u is Record && v is Record),
        !(u is Variant && v is Variant),
        u != v,
    ensures
        !kall(u, v),
{
    reveal_with_fuel(kt, 2);
    assert(!kt(1, u, v));
}

/// Two functions are related when they take as many arguments and their arguments and results
/// are.
pub proof fn lemma_kall_func(xs: Seq<Typ>, r: Typ, ys: Seq<Typ>, q: Typ)
    ensures
        kall(Typ::Func(xs, Box::new(r)), Typ::Func(ys, Box::new(q))) <==> (xs.len() == ys.len()
            && (forall|i: int| 0 <= i < xs.len() ==> #[trigger] kall(xs[i], ys[i])) && kall(
            r,
            q,
        )),
{
    reveal_with_fuel(kt, 2);
    let (f, g) = (Typ::Func(xs, Box::new(r)), Typ::Func(ys, Box::new(q)));
    if kall(f, g) {
        assert(kt(1, f, g));
        assert(kt_args(0, xs, ys));
        assert forall|i: int| 0 <= i < xs.len() implies #[trigger] kall(xs[i], ys[i]) by {
            assert forall|n: nat| #[trigger] kt(n, xs[i], ys[i]) by {
                assert(kt((n + 1) as nat, f, g));
                lemma_kt_args_at(n, xs, ys, i);
            }
        }
        assert forall|n: nat| #[trigger] kt(n, r, q) by {
            assert(kt((n + 1) as nat, f, g));
        }
    }
    if xs.len() == ys.len() && (forall|i: int| 0 <= i < xs.len() ==> #[trigger] kall(xs[i], ys[i]))
        && kall(r, q)
    {
        assert forall|n: nat| #[trigger] kt(n, f, g) by {
            if n > 0 {
                let m = (n - 1) as nat;
                assert forall|i: int| 0 <= i < xs.len() implies #[trigger] kt(m, xs[i], ys[i]) by {
                    assert(kall(xs[i], ys[i]));
                }
                lemma_kt_args_all(m, xs, ys);
                assert(kt(m, r, q));
            }
        }
    }
}

/// A row that starts with an entry against a row that starts with an entry of the same label.
pub proof fn lemma_kr_all_cons(l: Seq<char>, t: Typ, m: Typ, r1: Rw, u: Typ, m2: Typ, r2: Rw)
    ensures
        kr_all(
            Rw::Ext(l, Box::new(t), Box::new(m), Box::new(r1)),
            Rw::Ext(l, Box::new(u), Box::new(m2), Box::new(r2)),
        ) <==> (kall(t, u) && kall(m, m2) && kr_all(r1, r2)),
{
    let (ra, rb) = (
        Rw::Ext(l, Box::new(t), Box::new(m), Box::new(r1)),
        Rw::Ext(l, Box::new(u), Box::new(m2), Box::new(r2)),
    );
    assert(rfind_t(rb, l) == Some((u, m2, r2)));
    if kr_all(ra, rb) {
        assert forall|n: nat| #[trigger] kt(n, t, u) by {
            lemma_rperm_find(kt_eq(n), l, t, m, r1, rb);
        }
        assert forall|n: nat| #[trigger] kt(n, m, m2) by {
            lemma_rperm_find(kt_eq(n), l, t, m, r1, rb);
        }
        assert forall|n: nat| #[trigger] rperm(kt_eq(n), r1, r2) by {
            lemma_rperm_find(kt_eq(n), l, t, m, r1, rb);
        }
    }
    if kall(t, u) && kall(m, m2) && kr_all(r1, r2) {
        assert forall|n: nat| #[trigger] rperm(kt_eq(n), ra, rb) by {
            lemma_rperm_find(kt_eq(n), l, t, m, r1, rb);
            assert(kt(n, t, u) && kt(n, m, m2));
        }
    }
}

/// A row that starts with an entry against any row: the other has an entry with that label, the
/// entries are related, and the rest is related to what is left of the other.
pub proof fn lemma_kr_all_find(l: Seq<char>, t: Typ, m: Typ, r1: Rw, rb: Rw)
    ensures
        kr_all(Rw::Ext(l, Box::new(t), Box::new(m), Box::new(r1)), rb) <==> match rfind_t(rb, l) {
            Some((ft, fm, fr)) => kall(t, ft) && kall(m, fm) && kr_all(r1, fr),
            None => false,
        },
{
    let ra = Rw::Ext(l, Box::new(t), Box::new(m), Box::new(r1));
    match rfind_t(rb, l) {
        None => {
            if kr_all(ra, rb) {
                lemma_rperm_find(kt_eq(0), l, t, m, r1, rb);
            }
        },
        Some((ft, fm, fr)) => {
            if kr_all(ra, rb) {
                assert forall|n: nat| #[trigger] kt(n, t, ft) by {
                    lemma_rperm_find(kt_eq(n), l, t, m, r1, rb);
                }
                assert forall|n: nat| #[trigger] kt(n, m, fm) by {
                    lemma_rperm_find(kt_eq(n), l, t, m, r1, rb);
                }
                assert forall|n: nat| #[trigger] rperm(kt_eq(n), r1, fr) by {
                    lemma_rperm_find(kt_eq(n), l, t, m, r1, rb);
                }
            }
            if kall(t, ft) && kall(m, fm) && kr_all(r1, fr) {
                assert forall|n: nat| #[trigger] rperm(kt_eq(n), ra, rb) by {
                    lemma_rperm_find(kt_eq(n), l, t, m, r1, rb);
                    assert(kt(n, t, ft) && kt(n, m, fm));
                }
            }
        },
    }
}

/// A row that is not an entry is related only to itself.
pub proof fn lemma_rperm_end(eq: spec_fn(Typ, Typ) -> bool, ra: Rw, rb: Rw)
    requires
        !(ra is Ext),
        rperm(eq, ra, rb),
    ensures
        ra == rb,
{
    if let Rw::Ext(l, t, m, rest) = rb {
        assert(rcols(rb, l) == seq![(*t, *m)].add(rcols(*rest, l)));
        assert(rcols(ra, l).len() == 0);
        assert(cols_rel(eq, rcols(ra, l), rcols(rb, l)));
    }
}

pub proof fn lemma_kr_all_end(ra: Rw, rb: Rw)
    requires
        !(ra is Ext),
        kr_all(ra, rb),
    ensures
        ra == rb,
{
    assert(rperm(kt_eq(0), ra, rb));
    lemma_rperm_end(kt_eq(0), ra, rb);
}


/// Two types related to what they read as are related exactly when those are.
pub proof fn lemma_kall_via(u: Typ, v: Typ, hu: Typ, hv: Typ)
    requires
        kall(u, hu),
        kall(v, hv),
    ensures
        kall(u, v) <==> kall(hu, hv),
{
    if kall(u, v) {
        lemma_kall_sym(u, hu);
        lemma_kall_trans(hu, u, v);
        lemma_kall_trans(hu, v, hv);
    }
    if kall(hu, hv) {
        lemma_kall_trans(u, hu, hv);
        lemma_kall_sym(v, hv);
        lemma_kall_trans(u, hv, v);
    }
}

pub proof fn lemma_kr_all_via(u: Rw, v: Rw, hu: Rw, hv: Rw)
    requires
        kr_all(u, hu),
        kr_all(v, hv),
    ensures
        kr_all(u, v) <==> kr_all(hu, hv),
{
    if kr_all(u, v) {
        lemma_kr_all_sym(u, hu);
        lemma_kr_all_trans(hu, u, v);
        lemma_kr_all_trans(hu, v, hv);
    }
    if kr_all(hu, hv) {
        lemma_kr_all_trans(u, hu, hv);
        lemma_kr_all_sym(v, hv);
        lemma_kr_all_trans(u, hv, v);
    }
}

} // verus!
