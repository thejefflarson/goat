//! A reading and the type it reads from have images equal up to `req` under a substitution that
//! respects the store.

use super::*;
use vstd::prelude::*;

verus! {

/// Two rows that start with entries of one label and one presence are related when their rests
/// are, and, unless the presence is `Bool`, their fields and flags.
pub(in crate::plain) proof fn lemma_kr_all_cons_maybe(
    l: Seq<char>,
    p: Typ,
    t1: Typ,
    m1: Typ,
    r1: Rw,
    t2: Typ,
    m2: Typ,
    r2: Rw,
)
    requires
        kr_all(r1, r2),
        p == Typ::Bool || (kall(t1, t2) && kall(m1, m2)),
    ensures
        kr_all(
            Rw::Maybe(l, Box::new(p), Box::new(t1), Box::new(m1), Box::new(r1)),
            Rw::Maybe(l, Box::new(p), Box::new(t2), Box::new(m2), Box::new(r2)),
        ),
{
    assert forall|n: nat|
        #[trigger] rperm(
            kt_eq(n),
            Rw::Maybe(l, Box::new(p), Box::new(t1), Box::new(m1), Box::new(r1)),
            Rw::Maybe(l, Box::new(p), Box::new(t2), Box::new(m2), Box::new(r2)),
        ) by {
        assert(rperm(kt_eq(n), r1, r2));
        if p != Typ::Bool {
            assert(kt(n, t1, t2));
            assert(kt(n, m1, m2));
        }
        lemma_rperm_cons_maybe(kt_eq(n), l, p, t1, m1, r1, t2, m2, r2);
    }
}

/// Under a substitution that respects the store, a type and its reading have images equal up to
/// `req`, when the reading's presences are `Unit` or `Bool` under it and its flags are leaves: a
/// presence `kall`-equal to `Unit` or `Bool` is that presence, which `rcols` compares by `==`.
pub(in crate::plain) proof fn lemma_apply_reads(sg: Subst, s: &Store, t: Typ, u: Typ, n: nat)
    requires
        respects(sg, s),
        reads(s, t, u, n),
        ps_a(sg, u),
        flags_leaf(u),
    ensures
        kall(apply(sg, t), apply(sg, u)),
    decreases n, 1nat,
{
    reveal_with_fuel(reads, 2);
    let h = res(s, t)->Some_0;
    lemma_apply_res(sg, s, t, h);
    match (h, u) {
        (Typ::Func(xs, r), Typ::Func(us, ur)) => {
            lemma_ps_func(sg, us, *ur);
            let (ah, au) = (apply(sg, h), apply(sg, u));
            assert forall|i: int| 0 <= i < xs.len() implies #[trigger] kall(
                ah->Func_0[i],
                au->Func_0[i],
            ) by {
                lemma_reads_args_apply(sg, s, xs, us, (n - 1) as nat, i);
            }
            lemma_reads_args_apply(sg, s, xs, us, (n - 1) as nat, 0);
            lemma_apply_reads(sg, s, *r, *ur, (n - 1) as nat);
            lemma_kall_func(ah->Func_0, *ah->Func_1, au->Func_0, *au->Func_1);
            lemma_kall_trans(apply(sg, t), ah, au);
        },
        (Typ::Record(ra), Typ::Record(ua)) => {
            lemma_apply_reads_rw(sg, s, ra, ua, (n - 1) as nat);
            lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, ua));
            lemma_kall_trans(apply(sg, t), apply(sg, h), apply(sg, u));
        },
        (Typ::Variant(ra), Typ::Variant(ua)) => {
            lemma_apply_reads_rw(sg, s, ra, ua, (n - 1) as nat);
            lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, ua));
            lemma_kall_trans(apply(sg, t), apply(sg, h), apply(sg, u));
        },
        _ => {},
    }
}

proof fn lemma_reads_args_apply(sg: Subst, s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat, i: int)
    requires
        respects(sg, s),
        reads_args(s, xs, us, n),
        forall|j: int| 0 <= j < us.len() ==> ps_a(sg, #[trigger] us[j]),
        forall|j: int| 0 <= j < us.len() ==> flags_leaf(#[trigger] us[j]),
        0 <= i,
    ensures
        xs.len() == us.len(),
        i < xs.len() ==> kall(apply(sg, xs[i]), apply(sg, us[i])),
    decreases n, 2nat, xs.len(),
{
    reveal_with_fuel(reads_args, 2);
    if xs.len() > 0 {
        assert(ps_a(sg, us[0]) && flags_leaf(us[0]));
        if i == 0 {
            lemma_apply_reads(sg, s, xs[0], us[0], n);
        } else if i < xs.len() {
            assert forall|j: int| 0 <= j < us.drop_first().len() implies ps_a(
                sg,
                #[trigger] us.drop_first()[j],
            ) && flags_leaf(us.drop_first()[j]) by {
                assert(us.drop_first()[j] == us[j + 1]);
            }
            lemma_reads_args_apply(sg, s, xs.drop_first(), us.drop_first(), n, i - 1);
        } else {
            lemma_reads_args_apply(sg, s, xs.drop_first(), us.drop_first(), n, 0);
        }
    }
}

proof fn lemma_apply_reads_rw(sg: Subst, s: &Store, r: Rw, u: Rw, n: nat)
    requires
        respects(sg, s),
        reads_rw(s, r, u, n),
        psr_a(sg, u),
        flags_leaf_rw(u),
    ensures
        kr_all(apply_rw(sg, r), apply_rw(sg, u)),
    decreases n, 2nat,
{
    reveal_with_fuel(reads_rw, 2);
    let h = rres(s, r)->Some_0;
    lemma_apply_rres(sg, s, r, h);
    match (h, u) {
        (Rw::Ext(l, t, f, r1), Rw::Ext(_, ut, uf, ur)) => {
            lemma_apply_reads(sg, s, *t, *ut, (n - 1) as nat);
            lemma_apply_reads(sg, s, *f, *uf, (n - 1) as nat);
            lemma_apply_reads_rw(sg, s, *r1, *ur, (n - 1) as nat);
            lemma_kr_all_cons(
                l,
                apply(sg, *t),
                apply(sg, *f),
                apply_rw(sg, *r1),
                apply(sg, *ut),
                apply(sg, *uf),
                apply_rw(sg, *ur),
            );
            lemma_kr_all_trans(apply_rw(sg, r), apply_rw(sg, h), apply_rw(sg, u));
        },
        (Rw::Maybe(l, p, t, f, r1), Rw::Maybe(_, up, ut, uf, ur)) => {
            lemma_apply_reads(sg, s, *p, *up, (n - 1) as nat);
            lemma_kall_sym(apply(sg, *p), apply(sg, *up));
            lemma_kall_pres(apply(sg, *up), apply(sg, *p));
            let pp = apply(sg, *up);
            if pp != Typ::Bool {
                lemma_apply_reads(sg, s, *t, *ut, (n - 1) as nat);
                lemma_apply_reads(sg, s, *f, *uf, (n - 1) as nat);
            }
            lemma_apply_reads_rw(sg, s, *r1, *ur, (n - 1) as nat);
            lemma_kr_all_cons_maybe(
                l,
                pp,
                apply(sg, *t),
                apply(sg, *f),
                apply_rw(sg, *r1),
                apply(sg, *ut),
                apply(sg, *uf),
                apply_rw(sg, *ur),
            );
            lemma_kr_all_trans(apply_rw(sg, r), apply_rw(sg, h), apply_rw(sg, u));
        },
        _ => {},
    }
}

/// `apply(sg, t)` and `apply(sg, full(s, t))` are equal up to `req` when `sg` respects the store,
/// under the presence and flag conditions of `lemma_apply_reads`.
pub proof fn lemma_apply_full(sg: Subst, s: &Store, t: Typ)
    requires
        fin(s),
        respects(sg, s),
        ps_a(sg, full(s, t)),
        flags_leaf(full(s, t)),
    ensures
        kall(apply(sg, t), apply(sg, full(s, t))),
{
    lemma_full_reads(s, t);
    let n = choose|n: nat| reads(s, t, full(s, t), n);
    lemma_apply_reads(sg, s, t, full(s, t), n);
}

} // verus!
