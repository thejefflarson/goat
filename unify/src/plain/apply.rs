//! Substitutions of the calculus and the agreement, meeting and ordering facts about
//! applying one.

use super::*;
use vstd::prelude::*;

verus! {

/// A substitution in the calculus: what each type variable stands for, as a type, and what
/// each row variable stands for, as a row.
#[cfg(verus_keep_ghost)]
pub struct Sub {
    pub ty: spec_fn(u32) -> Typ,
    pub row: spec_fn(u32) -> Rw,
    pub tsort: spec_fn(u32) -> Sort,
    pub rsort: spec_fn(u32) -> Sort,
}

#[cfg(verus_keep_ghost)]
pub type Subst = Sub;

/// `t` with every variable replaced as `sg` says. A record, a variant or a recursive type is
/// left as it is: the plain fragment never looks inside one.
pub open spec fn apply(sg: Subst, t: Typ) -> Typ
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Var(v) => (sg.ty)(v),
        Typ::Func(xs, r) => Typ::Func(
            Seq::new(
                xs.len(),
                |i: int| if 0 <= i < xs.len() {
                    apply(sg, xs[i])
                } else {
                    Typ::Unit
                },
            ),
            Box::new(apply(sg, *r)),
        ),
        Typ::Record(r) => Typ::Record(apply_rw(sg, r)),
        Typ::Variant(r) => Typ::Variant(apply_rw(sg, r)),
        _ => t,
    }
}

/// A row with `sg` applied to its fields and to its row variable, which becomes the row `sg`
/// gives it.
pub open spec fn apply_rw(sg: Subst, r: Rw) -> Rw
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(l, t, m, rest) => Rw::Ext(
            l,
            Box::new(apply(sg, *t)),
            Box::new(apply(sg, *m)),
            Box::new(apply_rw(sg, *rest)),
        ),
        Rw::Maybe(l, p, t, m, rest) => Rw::Maybe(
            l,
            Box::new(apply(sg, *p)),
            Box::new(apply(sg, *t)),
            Box::new(apply(sg, *m)),
            Box::new(apply_rw(sg, *rest)),
        ),
        Rw::Var(v) => (sg.row)(v),
        Rw::Empty => r,
    }
}

/// `sg` makes the two rows the same up to `req` (`kr_all`).
pub open spec fn unifies_rw(sg: Subst, ra: Rw, rb: Rw) -> bool {
    kr_all(apply_rw(sg, ra), apply_rw(sg, rb))
}

/// `sg` makes `a` and `b` the same type up to `req` (`kall`) in the rows of records and
/// variants, wherever they sit.
pub open spec fn unifies(sg: Subst, a: Typ, b: Typ) -> bool {
    kall(apply(sg, a), apply(sg, b))
}

/// No entry of the row has its label in what follows it, and none is followed by a row variable
/// that does not lack its label (`rwf` of the kinding of rows in `proofs/Calculus/Defs.v`).
pub open spec fn rwf(s: &Store, r: Rw) -> bool
    decreases r,
{
    match r {
        Rw::Ext(l, _, _, rest) => rl(s, *rest, l) && rwf(s, *rest),
        Rw::Maybe(l, _, _, _, rest) => rl(s, *rest, l) && rwf(s, *rest),
        _ => true,
    }
}

/// `sg` extends the store's substitution (each bound variable stands for what its binding
/// stands for, up to `req`), gives each row variable a well-kinded row (`rwf`) that lacks the
/// labels the variable lacks, and gives each variable an image of the sort the store gives it.
pub open spec fn respects(sg: Subst, s: &Store) -> bool {
    &&& forall|v: u32, u: Typ| #![trigger bound(s, v), apply(sg, u)]
        bound(s, v) == Some(u) ==> kall((sg.ty)(v), apply(sg, u))
    &&& forall|v: u32, u: Rw| #![trigger rbound(s, v), apply_rw(sg, u)]
        rbound(s, v) == Some(u) ==> kr_all((sg.row)(v), apply_rw(sg, u))
    &&& forall|v: u32, l: Seq<char>| #![trigger s.lacks_at(v, u32::MAX, l)]
        s.lacks_at(v, u32::MAX, l) ==> rl(s, (sg.row)(v), l)
    &&& forall|v: u32| #![trigger rwf(s, (sg.row)(v))] rwf(s, (sg.row)(v))
    &&& sorted_by(sg, s)
}

/// `psA` of `proofs/Completeness/UnifierSpec.v`: the presence of every entry of `t`, under `sg`, is `Unit` or
/// `Bool`. Presences are compared with `==`, which is `teq` on `Unit` and `Bool`. The calculus's
/// arrows take one argument and its entries carry no method flag, so a flag is not asked about,
/// and a variant's row is read as a record's.
pub open spec fn ps_a(sg: Subst, t: Typ) -> bool
    decreases t, 2nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => ps_args(sg, t, 0) && ps_a(sg, *r),
        Typ::Record(r) => psr_a(sg, r),
        Typ::Variant(r) => psr_a(sg, r),
        _ => true,
    }
}

pub open spec fn psr_a(sg: Subst, r: Rw) -> bool
    decreases r, 2nat, 0nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => ps_a(sg, *t) && psr_a(sg, *rest),
        Rw::Maybe(_, p, t, _, rest) => {
            &&& apply(sg, *p) == Typ::Unit || apply(sg, *p) == Typ::Bool
            &&& ps_a(sg, *t)
            &&& psr_a(sg, *rest)
        },
        _ => true,
    }
}

/// `rlacksD D l r` of `proofs/Calculus/Defs.v`, with the lacks set of a row variable read from the store: an
/// entry of `r` labeled `l` is absent with the same property behind it, and `r` ends in `Empty`
/// or in a row variable that lacks `l`.
pub open spec fn rl_d(s: &Store, r: Rw, l: Seq<char>) -> bool
    decreases r,
{
    match r {
        Rw::Empty => true,
        Rw::Var(w) => s.lacks_at(w, u32::MAX, l),
        Rw::Ext(l2, _, _, rest) => l != l2 && rl_d(s, *rest, l),
        Rw::Maybe(l2, p, _, _, rest) => if l != l2 {
            rl_d(s, *rest, l)
        } else {
            *p == Typ::Bool && rl_d(s, *rest, l)
        },
    }
}

/// `ldT D Sg t` of `proofs/Completeness/UnifierSpec.v`: every entry `sg` makes absent has a rest that lacks its
/// label (the side condition of `req_abs`), the lack read from the store as `D` gives it.
pub open spec fn ld_t(s: &Store, sg: Subst, t: Typ) -> bool
    decreases t, 2nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => ld_args(s, sg, t, 0) && ld_t(s, sg, *r),
        Typ::Record(r) => ldr_d(s, sg, r),
        Typ::Variant(r) => ldr_d(s, sg, r),
        _ => true,
    }
}

pub open spec fn ldr_d(s: &Store, sg: Subst, r: Rw) -> bool
    decreases r, 2nat, 0nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => ld_t(s, sg, *t) && ldr_d(s, sg, *rest),
        Rw::Maybe(l, p, t, _, rest) => {
            &&& apply(sg, *p) == Typ::Bool ==> rl_d(s, *rest, l)
            &&& ld_t(s, sg, *t)
            &&& ldr_d(s, sg, *rest)
        },
        _ => true,
    }
}

/// `af d_any Sg t` of `proofs/Completeness/UnifierSpec.v`: the field of an entry `sg` makes absent satisfies `Eq`,
/// the most a row's kind asks in the fragment, at the sorts `sg` gives its variables.
pub open spec fn af_t(sg: Subst, t: Typ) -> bool
    decreases t, 2nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => af_args(sg, t, 0) && af_t(sg, *r),
        Typ::Record(r) => afr_t(sg, r),
        Typ::Variant(r) => afr_t(sg, r),
        _ => true,
    }
}

pub open spec fn afr_t(sg: Subst, r: Rw) -> bool
    decreases r, 2nat, 0nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => af_t(sg, *t) && afr_t(sg, *rest),
        Rw::Maybe(_, p, t, _, rest) => {
            &&& apply(sg, *p) == Typ::Bool ==> sat_b(sg, Sort::Eq, apply(sg, *t), Seq::empty())
            &&& af_t(sg, *t)
            &&& afr_t(sg, *rest)
        },
        _ => true,
    }
}

/// The entries of `r` labeled `l`, in order, each with whether its presence is `Bool`, its field
/// and its flag (`rents` of `proofs/Completeness/UnifierSpec.v`, which has no flags).
pub open spec fn rents(r: Rw, l: Seq<char>) -> Seq<(bool, Typ, Typ)>
    decreases r,
{
    match r {
        Rw::Ext(l2, t, f, rest) => if l2 == l {
            seq![(false, *t, *f)].add(rents(*rest, l))
        } else {
            rents(*rest, l)
        },
        Rw::Maybe(l2, p, t, f, rest) => if l2 == l {
            seq![(*p == Typ::Bool, *t, *f)].add(rents(*rest, l))
        } else {
            rents(*rest, l)
        },
        _ => Seq::empty(),
    }
}

/// `AgT` of `proofs/Completeness/UnifierSpec.v` by a derivation of depth `n`: the entries of one label that the
/// rows' alignment pairs (the k-th entry of the label on each side), at any depth, have equal
/// fields and equal flags (`kall`) whenever one of the pair reads absent. The calculus has no
/// flags; a dead entry's flag, like its field, carries no meaning, and the unifier unifies both.
/// Two functions or two records are related only through their parts; any other pair is related
/// (`AgOther`).
pub open spec fn ag_n(n: nat, a: Typ, b: Typ) -> bool
    decreases n, 1nat, 0nat,
{
    if a is Func && b is Func {
        n > 0 && ag_args((n - 1) as nat, a->Func_0, b->Func_0) && ag_n(
            (n - 1) as nat,
            *a->Func_1,
            *b->Func_1,
        )
    } else if a is Record && b is Record {
        n > 0 && ag_rows(ag_l_eq((n - 1) as nat), a->Record_0, b->Record_0)
    } else {
        true
    }
}

/// `ag_l` at depth `n`, as a relation to hand to `ag_rows`; going through a function value keeps
/// the quantifier in `ag_rows` out of the recursion, as `kt_eq` does for `rperm`.
pub open spec fn ag_l_eq(n: nat) -> spec_fn(Seq<(bool, Typ, Typ)>, Seq<(bool, Typ, Typ)>) -> bool
    decreases n, 3nat,
{
    |xs: Seq<(bool, Typ, Typ)>, ys: Seq<(bool, Typ, Typ)>| ag_l(n, xs, ys)
}

/// The entries of every label of the two rows are related by `eq`.
pub open spec fn ag_rows(
    eq: spec_fn(Seq<(bool, Typ, Typ)>, Seq<(bool, Typ, Typ)>) -> bool,
    r1: Rw,
    r2: Rw,
) -> bool {
    forall|l: Seq<char>| #[trigger] eq(rents(r1, l), rents(r2, l))
}

pub open spec fn ag_args(n: nat, xs: Seq<Typ>, ys: Seq<Typ>) -> bool
    decreases n, 2nat, xs.len(),
{
    if xs.len() != ys.len() {
        false
    } else if xs.len() == 0 {
        true
    } else {
        ag_n(n, xs[0], ys[0]) && ag_args(n, xs.drop_first(), ys.drop_first())
    }
}

/// `AgL`: the k-th entries of the two lists agree, as far as the shorter list reaches.
pub open spec fn ag_l(n: nat, xs: Seq<(bool, Typ, Typ)>, ys: Seq<(bool, Typ, Typ)>) -> bool
    decreases n, 2nat, xs.len(),
{
    if xs.len() == 0 || ys.len() == 0 {
        true
    } else {
        &&& (xs[0].0 || ys[0].0) ==> kall(xs[0].1, ys[0].1) && kall(xs[0].2, ys[0].2)
        &&& ag_n(n, xs[0].1, ys[0].1)
        &&& ag_l(n, xs.drop_first(), ys.drop_first())
    }
}

/// `RowsAgree Sg a b`: `a` and `b`, with `sg` applied, agree to some depth.
pub open spec fn rows_agree(sg: Subst, a: Typ, b: Typ) -> bool {
    exists|n: nat| ag_n(n, apply(sg, a), apply(sg, b))
}

/// A variable, or a record or variant whose row is a variable. Two types that meet one junction
/// meet each other: the unifier binds it to the first and unifies the second with that binding.
pub open spec fn junction(t: Typ) -> bool {
    ||| t is Var
    ||| t is Record && t->Record_0 is Var
    ||| t is Variant && t->Variant_0 is Var
}

pub open spec fn row_tail(r: Rw) -> Rw
    decreases r,
{
    match r {
        Rw::Ext(_, _, _, rest) => row_tail(*rest),
        Rw::Maybe(_, _, _, _, rest) => row_tail(*rest),
        _ => r,
    }
}

/// `r` less its first entry labeled `l`.
pub open spec fn rw_less(r: Rw, l: Seq<char>) -> Rw
    decreases r,
{
    match r {
        Rw::Ext(l2, t, f, rest) => if l2 == l {
            *rest
        } else {
            Rw::Ext(l2, t, f, Box::new(rw_less(*rest, l)))
        },
        Rw::Maybe(l2, p, t, f, rest) => if l2 == l {
            *rest
        } else {
            Rw::Maybe(l2, p, t, f, Box::new(rw_less(*rest, l)))
        },
        _ => r,
    }
}

/// `r2` less one entry of each label for each entry of `r1`.
pub open spec fn rw_drop(r1: Rw, r2: Rw) -> Rw
    decreases r1,
{
    match r1 {
        Rw::Ext(l, _, _, rest) => rw_drop(*rest, rw_less(r2, l)),
        Rw::Maybe(l, _, _, _, rest) => rw_drop(*rest, rw_less(r2, l)),
        _ => r2,
    }
}

/// `r` less the entries whose label `s` says `w` lacks: the unifier settles such an entry absent
/// and does not hand it to `w`.
pub open spec fn rw_keep(s: &Store, w: u32, r: Rw) -> Rw
    decreases r,
{
    match r {
        Rw::Ext(l, t, f, rest) => if s.lacks_at(w, u32::MAX, l) {
            rw_keep(s, w, *rest)
        } else {
            Rw::Ext(l, t, f, Box::new(rw_keep(s, w, *rest)))
        },
        Rw::Maybe(l, p, t, f, rest) => if s.lacks_at(w, u32::MAX, l) {
            rw_keep(s, w, *rest)
        } else {
            Rw::Maybe(l, p, t, f, Box::new(rw_keep(s, w, *rest)))
        },
        _ => r,
    }
}

/// Every entry of `r1` has a partner in `r2`, or `r2`'s end takes none of it. Then `r1`'s row
/// variable meets exactly `r2` less `r1`'s entries; otherwise both row variables meet rows that
/// end in one fresh variable, which no pair of the inputs names.
pub open spec fn covered(s: &Store, r1: Rw, r2: Rw) -> bool {
    forall|l: Seq<char>|
        #![trigger rents(r1, l)]
        rents(r1, l).len() <= rents(r2, l).len() || row_tail(r2) is Empty || (row_tail(r2) is Var
            && s.lacks_at(row_tail(r2)->Var_0, u32::MAX, l))
}

/// `(a, b)` are parts of two rows that the unifier unifies when it unifies the rows: the fields,
/// or the flags, of the k-th entries of one label, or, when `covered`, the first row's variable,
/// wrapped as `c` is, against the second row less the first row's entries and the labels the
/// variable lacks.
pub open spec fn row_part(s: &Store, c: Typ, r1: Rw, r2: Rw, a: Typ, b: Typ) -> bool {
    let w = row_tail(r1);
    let rest = rw_keep(s, w->Var_0, rw_drop(r1, r2));
    ||| exists|l: Seq<char>, k: int|
        0 <= k < rents(r1, l).len() && k < rents(r2, l).len() && {
            ||| a == #[trigger] rents(r1, l)[k].1 && b == rents(r2, l)[k].1
            ||| a == rents(r1, l)[k].2 && b == rents(r2, l)[k].2
        }
    ||| w is Var && covered(s, r1, r2) && c is Record && a == Typ::Record(w) && b == Typ::Record(rest)
    ||| w is Var && covered(s, r1, r2) && c is Variant && a == Typ::Variant(w) && b == Typ::Variant(
        rest,
    )
}

/// `(a, b)` are parts of `(c, d)` that the unifier unifies when it unifies `c` with `d`: arguments
/// or results of two functions of one arity, or `row_part` of two records or two variants. A
/// recursive type is not entered.
pub open spec fn meet_part(s: &Store, c: Typ, d: Typ, a: Typ, b: Typ) -> bool {
    ||| c is Func && d is Func && c->Func_0.len() == d->Func_0.len() && {
        ||| a == *c->Func_1 && b == *d->Func_1
        ||| exists|i: int| 0 <= i < c->Func_0.len() && a == #[trigger] c->Func_0[i] && b == d->Func_0[i]
    }
    ||| c is Record && d is Record && row_part(s, c, c->Record_0, d->Record_0, a, b)
    ||| c is Variant && d is Variant && row_part(s, c, c->Variant_0, d->Variant_0, a, b)
}

/// `Meets D T1 T2 a b` of `proofs/Completeness/UnifierSpec.v` by a derivation of depth `n`: unifying `t1` with `t2`
/// unifies `a` with `b`, read over the inputs and the lacks of `s` alone. The pairs are
/// `(t1, t2)`, closed under symmetry, `meet_part`, and meeting through a `junction`.
pub open spec fn meets(s: &Store, n: nat, t1: Typ, t2: Typ, a: Typ, b: Typ) -> bool
    decreases n, 1nat,
{
    ||| a == t1 && b == t2
    ||| n > 0 && meets_from(s, meets_eq(s, (n - 1) as nat, t1, t2), a, b)
}

/// `meets` at depth `n`, as a relation to hand to `meets_from`; going through a function value
/// keeps the quantifiers in `meets_from` out of the recursion, as `ag_l_eq` does for `ag_rows`.
pub open spec fn meets_eq(s: &Store, n: nat, t1: Typ, t2: Typ) -> spec_fn(Typ, Typ) -> bool
    decreases n, 2nat,
{
    |a: Typ, b: Typ| meets(s, n, t1, t2, a, b)
}

/// One step of `meets` from the pairs of `m`.
pub open spec fn meets_from(s: &Store, m: spec_fn(Typ, Typ) -> bool, a: Typ, b: Typ) -> bool {
    ||| m(a, b)
    ||| m(b, a)
    ||| exists|j: Typ| junction(j) && #[trigger] m(a, j) && m(j, b)
    ||| exists|c: Typ, d: Typ| #[trigger] m(c, d) && meet_part(s, c, d, a, b)
}

/// Every pair the inputs meet agrees under `sg1` (`rows_agree`).
pub open spec fn meets_ag(s: &Store, sg1: Subst, t1: Typ, t2: Typ) -> bool {
    forall|n: nat, a: Typ, b: Typ| #[trigger] meets(s, n, t1, t2, a, b) ==> rows_agree(sg1, a, b)
}

/// `MeetsAgree D Sg T1 T2`: some re-choice of `sg` (`re_at`) makes every pair the inputs meet
/// agree. An optional field keeps one type whether or not it is present, so two entries that meet
/// through a shared variable agree even where `sg`'s image of it drops them; the re-choice lets a
/// witness differ from an agreeing one at atoms it reads only in dead fields.
pub open spec fn meets_agree(s: &Store, sg: Subst, t1: Typ, t2: Typ) -> bool {
    exists|sg1: Subst| #[trigger] re_at(sg, sg1, t1, t2) && meets_ag(s, sg1, t1, t2)
}

pub(super) proof fn lemma_meets_sym(s: &Store, n: nat, t1: Typ, t2: Typ, a: Typ, b: Typ)
    requires
        meets(s, n, t1, t2, a, b),
    ensures
        meets(s, n + 1, t1, t2, b, a),
        meets(s, n + 1, t1, t2, a, b),
{
    assert(meets_eq(s, n, t1, t2)(a, b));
    lemma_meets_step(s, n, t1, t2, b, a);
    lemma_meets_step(s, n, t1, t2, a, b);
}

pub(super) proof fn lemma_meets_step(s: &Store, n: nat, t1: Typ, t2: Typ, a: Typ, b: Typ)
    requires
        meets_from(s, meets_eq(s, n, t1, t2), a, b),
    ensures
        meets(s, n + 1, t1, t2, a, b),
{
    assert(((n + 1) - 1) as nat == n);
}

pub(super) proof fn lemma_meets_part(s: &Store, n: nat, t1: Typ, t2: Typ, c: Typ, d: Typ, a: Typ, b: Typ)
    requires
        meets(s, n, t1, t2, c, d),
        meet_part(s, c, d, a, b),
    ensures
        meets(s, n + 1, t1, t2, a, b),
{
    assert(meets_eq(s, n, t1, t2)(c, d) && meet_part(s, c, d, a, b));
    lemma_meets_step(s, n, t1, t2, a, b);
}

pub(super) proof fn lemma_meets_junction(s: &Store, n: nat, t1: Typ, t2: Typ, a: Typ, j: Typ, b: Typ)
    requires
        junction(j),
        meets(s, n, t1, t2, a, j),
        meets(s, n, t1, t2, j, b),
    ensures
        meets(s, n + 1, t1, t2, a, b),
{
    assert(junction(j) && meets_eq(s, n, t1, t2)(a, j) && meets_eq(s, n, t1, t2)(j, b));
    lemma_meets_step(s, n, t1, t2, a, b);
}

/// The labels along a row's spine, an entry of uncertain presence included (`spine` of
/// `proofs/Completeness/UnifierSpec.v`).
pub open spec fn spine(r: Rw) -> Seq<Seq<char>>
    decreases r,
{
    match r {
        Rw::Ext(l, _, _, rest) => seq![l].add(spine(*rest)),
        Rw::Maybe(l, _, _, _, rest) => seq![l].add(spine(*rest)),
        _ => Seq::empty(),
    }
}

/// `nodupT` of `proofs/Completeness/UnifierSpec.v`, the premise on the run's inputs: no label repeats on any record
/// spine of `t`, a row's rest may be any variable, and a field's type is checked with a fresh
/// spine. It is read syntactically, with no store and no lacks. A variant's row is read as a
/// record's.
pub open spec fn rows_nodup(t: Typ) -> bool
    decreases t, 2nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => nodup_args(t, 0) && rows_nodup(*r),
        Typ::Record(r) => spine(r).no_duplicates() && nodup_fields(r),
        Typ::Variant(r) => spine(r).no_duplicates() && nodup_fields(r),
        _ => true,
    }
}

pub open spec fn nodup_fields(r: Rw) -> bool
    decreases r, 2nat, 0nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => rows_nodup(*t) && nodup_fields(*rest),
        Rw::Maybe(_, _, t, _, rest) => rows_nodup(*t) && nodup_fields(*rest),
        _ => true,
    }
}

/// The arguments of the function `t` from the `i`-th on satisfy `ps_a`. The arguments are read by
/// a recursion on the index, not by a `forall` triggered on a call of `ps_a` inside its own
/// body: such a quantifier never fires from outside (`lemma_ps_func` is how a caller uses it).
pub open spec fn ps_args(sg: Subst, t: Typ, i: nat) -> bool
    decreases t, 1nat, (if t is Func {
        (t->Func_0.len() - i) as nat
    } else {
        0nat
    }),
{
    match t {
        Typ::Func(xs, _) => if i < xs.len() {
            ps_a(sg, xs[i as int]) && ps_args(sg, t, i + 1)
        } else {
            true
        },
        _ => true,
    }
}

pub(super) proof fn lemma_ps_args(sg: Subst, xs: Seq<Typ>, r: Typ, i: nat)
    ensures
        ps_args(sg, Typ::Func(xs, Box::new(r)), i) <==> forall|j: int|
            i <= j < xs.len() ==> #[trigger] ps_a(sg, xs[j]),
    decreases (xs.len() - i) as nat,
{
    reveal_with_fuel(ps_args, 2);
    let t = Typ::Func(xs, Box::new(r));
    if i < xs.len() {
        lemma_ps_args(sg, xs, r, i + 1);
        assert(ps_args(sg, t, i) == (ps_a(sg, xs[i as int]) && ps_args(sg, t, i + 1)));
        if ps_args(sg, t, i) {
            assert forall|j: int| i <= j < xs.len() implies #[trigger] ps_a(sg, xs[j]) by {
                if j > i {
                    assert(i + 1 <= j);
                }
            }
        }
        if forall|j: int| i <= j < xs.len() ==> #[trigger] ps_a(sg, xs[j]) {
            assert(ps_a(sg, xs[i as int]));
            assert(forall|j: int| i + 1 <= j < xs.len() ==> #[trigger] ps_a(sg, xs[j]));
        }
    }
}

/// A function satisfies `ps_a` when its arguments and result do, and only then.
pub proof fn lemma_ps_func(sg: Subst, xs: Seq<Typ>, r: Typ)
    ensures
        ps_a(sg, Typ::Func(xs, Box::new(r))) <==> ((forall|i: int|
            0 <= i < xs.len() ==> #[trigger] ps_a(sg, xs[i])) && ps_a(sg, r)),
{
    lemma_ps_args(sg, xs, r, 0);
}

/// The arguments of the function `t` from the `i`-th on satisfy `ld_t`. The arguments are read by
/// a recursion on the index, not by a `forall` triggered on a call of `ld_t` inside its own
/// body: such a quantifier never fires from outside (`lemma_ld_func` is how a caller uses it).
pub open spec fn ld_args(s: &Store, sg: Subst, t: Typ, i: nat) -> bool
    decreases t, 1nat, (if t is Func {
        (t->Func_0.len() - i) as nat
    } else {
        0nat
    }),
{
    match t {
        Typ::Func(xs, _) => if i < xs.len() {
            ld_t(s, sg, xs[i as int]) && ld_args(s, sg, t, i + 1)
        } else {
            true
        },
        _ => true,
    }
}

pub(super) proof fn lemma_ld_args(s: &Store, sg: Subst, xs: Seq<Typ>, r: Typ, i: nat)
    ensures
        ld_args(s, sg, Typ::Func(xs, Box::new(r)), i) <==> forall|j: int|
            i <= j < xs.len() ==> #[trigger] ld_t(s, sg, xs[j]),
    decreases (xs.len() - i) as nat,
{
    reveal_with_fuel(ld_args, 2);
    let t = Typ::Func(xs, Box::new(r));
    if i < xs.len() {
        lemma_ld_args(s, sg, xs, r, i + 1);
        assert(ld_args(s, sg, t, i) == (ld_t(s, sg, xs[i as int]) && ld_args(s, sg, t, i + 1)));
        if ld_args(s, sg, t, i) {
            assert forall|j: int| i <= j < xs.len() implies #[trigger] ld_t(s, sg, xs[j]) by {
                if j > i {
                    assert(i + 1 <= j);
                }
            }
        }
        if forall|j: int| i <= j < xs.len() ==> #[trigger] ld_t(s, sg, xs[j]) {
            assert(ld_t(s, sg, xs[i as int]));
            assert(forall|j: int| i + 1 <= j < xs.len() ==> #[trigger] ld_t(s, sg, xs[j]));
        }
    }
}

/// A function satisfies `ld_t` when its arguments and result do, and only then.
pub proof fn lemma_ld_func(s: &Store, sg: Subst, xs: Seq<Typ>, r: Typ)
    ensures
        ld_t(s, sg, Typ::Func(xs, Box::new(r))) <==> ((forall|i: int|
            0 <= i < xs.len() ==> #[trigger] ld_t(s, sg, xs[i])) && ld_t(s, sg, r)),
{
    lemma_ld_args(s, sg, xs, r, 0);
}

/// The arguments of the function `t` from the `i`-th on satisfy `af_t`. The arguments are read by
/// a recursion on the index, not by a `forall` triggered on a call of `af_t` inside its own
/// body: such a quantifier never fires from outside (`lemma_af_func` is how a caller uses it).
pub open spec fn af_args(sg: Subst, t: Typ, i: nat) -> bool
    decreases t, 1nat, (if t is Func {
        (t->Func_0.len() - i) as nat
    } else {
        0nat
    }),
{
    match t {
        Typ::Func(xs, _) => if i < xs.len() {
            af_t(sg, xs[i as int]) && af_args(sg, t, i + 1)
        } else {
            true
        },
        _ => true,
    }
}

pub(super) proof fn lemma_af_args(sg: Subst, xs: Seq<Typ>, r: Typ, i: nat)
    ensures
        af_args(sg, Typ::Func(xs, Box::new(r)), i) <==> forall|j: int|
            i <= j < xs.len() ==> #[trigger] af_t(sg, xs[j]),
    decreases (xs.len() - i) as nat,
{
    reveal_with_fuel(af_args, 2);
    let t = Typ::Func(xs, Box::new(r));
    if i < xs.len() {
        lemma_af_args(sg, xs, r, i + 1);
        assert(af_args(sg, t, i) == (af_t(sg, xs[i as int]) && af_args(sg, t, i + 1)));
        if af_args(sg, t, i) {
            assert forall|j: int| i <= j < xs.len() implies #[trigger] af_t(sg, xs[j]) by {
                if j > i {
                    assert(i + 1 <= j);
                }
            }
        }
        if forall|j: int| i <= j < xs.len() ==> #[trigger] af_t(sg, xs[j]) {
            assert(af_t(sg, xs[i as int]));
            assert(forall|j: int| i + 1 <= j < xs.len() ==> #[trigger] af_t(sg, xs[j]));
        }
    }
}

/// A function satisfies `af_t` when its arguments and result do, and only then.
pub proof fn lemma_af_func(sg: Subst, xs: Seq<Typ>, r: Typ)
    ensures
        af_t(sg, Typ::Func(xs, Box::new(r))) <==> ((forall|i: int|
            0 <= i < xs.len() ==> #[trigger] af_t(sg, xs[i])) && af_t(sg, r)),
{
    lemma_af_args(sg, xs, r, 0);
}

/// The arguments of the function `t` from the `i`-th on satisfy `rows_nodup`. The arguments are read by
/// a recursion on the index, not by a `forall` triggered on a call of `rows_nodup` inside its own
/// body: such a quantifier never fires from outside (`lemma_nodup_func` is how a caller uses it).
pub open spec fn nodup_args(t: Typ, i: nat) -> bool
    decreases t, 1nat, (if t is Func {
        (t->Func_0.len() - i) as nat
    } else {
        0nat
    }),
{
    match t {
        Typ::Func(xs, _) => if i < xs.len() {
            rows_nodup(xs[i as int]) && nodup_args(t, i + 1)
        } else {
            true
        },
        _ => true,
    }
}

pub(super) proof fn lemma_nodup_args(xs: Seq<Typ>, r: Typ, i: nat)
    ensures
        nodup_args(Typ::Func(xs, Box::new(r)), i) <==> forall|j: int|
            i <= j < xs.len() ==> #[trigger] rows_nodup(xs[j]),
    decreases (xs.len() - i) as nat,
{
    reveal_with_fuel(nodup_args, 2);
    let t = Typ::Func(xs, Box::new(r));
    if i < xs.len() {
        lemma_nodup_args(xs, r, i + 1);
        assert(nodup_args(t, i) == (rows_nodup(xs[i as int]) && nodup_args(t, i + 1)));
        if nodup_args(t, i) {
            assert forall|j: int| i <= j < xs.len() implies #[trigger] rows_nodup(xs[j]) by {
                if j > i {
                    assert(i + 1 <= j);
                }
            }
        }
        if forall|j: int| i <= j < xs.len() ==> #[trigger] rows_nodup(xs[j]) {
            assert(rows_nodup(xs[i as int]));
            assert(forall|j: int| i + 1 <= j < xs.len() ==> #[trigger] rows_nodup(xs[j]));
        }
    }
}

/// A function satisfies `rows_nodup` when its arguments and result do, and only then.
pub proof fn lemma_nodup_func(xs: Seq<Typ>, r: Typ)
    ensures
        rows_nodup(Typ::Func(xs, Box::new(r))) <==> ((forall|i: int|
            0 <= i < xs.len() ==> #[trigger] rows_nodup(xs[i])) && rows_nodup(r)),
{
    lemma_nodup_args(xs, r, 0);
}

/// `RowsAgree` does not pass from a variable to what the store binds it to. Let `v` be bound to
/// the record `{l: Int | rho}`, `rho` lack `l`, and `sg` send `v` to `{l: Int}` and `rho` to a
/// row with an absent `l` of `Bool`; `respects` holds, since `{l: Int}` and `{l: Int, l absent}`
/// are related. Against `{l: Int | sigma}`, where `sigma` goes to an absent `l` of `Int`, the
/// two rows agree at `v` (the shorter list ends the pairing) and disagree at the binding's
/// target (two absent entries of one label with fields `Bool` and `Int`), though `sg` unifies
/// them. The inputs are free of duplicate labels (`rows_nodup`).
pub(super) proof fn example_rows_agree_not_through_binding()
    ensures
        ({
            let l = "l"@;
            let at_v = Typ::Record(Rw::Ext(l, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(Rw::Empty)));
            let dead_bool = Rw::Maybe(l, Box::new(Typ::Bool), Box::new(Typ::Bool), Box::new(Typ::Unit), Box::new(Rw::Empty));
            let dead_int = Rw::Maybe(l, Box::new(Typ::Bool), Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(Rw::Empty));
            let at_u = Typ::Record(Rw::Ext(l, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(dead_bool)));
            let at_q = Typ::Record(Rw::Ext(l, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(dead_int)));
            &&& kall(at_v, at_u)
            &&& kall(at_v, at_q)
            &&& ag_n(1, at_v, at_q)
            &&& forall|n: nat| !ag_n(n, at_u, at_q)
        }),
{
    let l = "l"@;
    let e = Rw::Empty;
    let dead_bool = Rw::Maybe(l, Box::new(Typ::Bool), Box::new(Typ::Bool), Box::new(Typ::Unit), Box::new(e));
    let dead_int = Rw::Maybe(l, Box::new(Typ::Bool), Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(e));
    let rv = Rw::Ext(l, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(e));
    let ru = Rw::Ext(l, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(dead_bool));
    let rq = Rw::Ext(l, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(dead_int));
    lemma_kr_all_abs(l, Typ::Bool, Typ::Unit, e);
    lemma_kr_all_abs(l, Typ::Int, Typ::Unit, e);
    lemma_kr_all_sym(dead_bool, e);
    lemma_kr_all_sym(dead_int, e);
    lemma_kall_refl(Typ::Int);
    lemma_kall_refl(Typ::Unit);
    lemma_kr_all_cons(l, Typ::Int, Typ::Unit, e, Typ::Int, Typ::Unit, dead_bool);
    lemma_kr_all_cons(l, Typ::Int, Typ::Unit, e, Typ::Int, Typ::Unit, dead_int);
    lemma_kall_rows(rv, ru);
    lemma_kall_rows(rv, rq);
    reveal_with_fuel(rents, 3);
    reveal_with_fuel(ag_l, 3);
    reveal_with_fuel(ag_n, 2);
    reveal_with_fuel(ag_l_eq, 2);
    assert forall|m: Seq<char>| #[trigger] ag_l_eq(0)(rents(rv, m), rents(rq, m)) by {
        if m == l {
            assert(rents(rv, m) =~= seq![(false, Typ::Int, Typ::Unit)]);
            assert(rents(rq, m) =~= seq![(false, Typ::Int, Typ::Unit), (true, Typ::Int, Typ::Unit)]);
        } else {
            assert(rents(rv, m) =~= Seq::<(bool, Typ, Typ)>::empty());
        }
    }
    lemma_ag_record(0, rv, rq);
    assert forall|n: nat| !ag_n(n, Typ::Record(ru), Typ::Record(rq)) by {
        if ag_n(n, Typ::Record(ru), Typ::Record(rq)) {
            assert(n > 0);
            let k = (n - 1) as nat;
            lemma_ag_record(k, ru, rq);
            assert(k + 1 == n);
            lemma_ag_rows_at(k, ru, rq, l);
            assert(rents(ru, l) =~= seq![(false, Typ::Int, Typ::Unit), (true, Typ::Bool, Typ::Unit)]);
            assert(rents(rq, l) =~= seq![(false, Typ::Int, Typ::Unit), (true, Typ::Int, Typ::Unit)]);
            lemma_kall_clash(Typ::Bool, Typ::Int);
            assert(false);
        }
    }
}

/// `respects` reads a lack as `KR D d_any` does: the image of a row variable that has a lacks set
/// is not a row that ends in a row variable, whatever lacks set the store gives that variable.
pub(super) proof fn lemma_respects_lack_syntactic(sg: Subst, s: &Store, v: u32, w: u32, l: Seq<char>)
    requires
        respects(sg, s),
        s.lacks_at(v, u32::MAX, l),
    ensures
        (sg.row)(v) != Rw::Var(w),
{
}

/// Rows that agree agree label by label.
pub(super) proof fn lemma_ag_rows_at(n: nat, r1: Rw, r2: Rw, l: Seq<char>)
    requires
        ag_rows(ag_l_eq(n), r1, r2),
    ensures
        ag_l(n, rents(r1, l), rents(r2, l)),
{
    assert(ag_l_eq(n)(rents(r1, l), rents(r2, l)));
    reveal_with_fuel(ag_l_eq, 2);
}

/// Two records agree to depth `n + 1` when their rows agree to depth `n`.
pub(super) proof fn lemma_ag_record(n: nat, r1: Rw, r2: Rw)
    ensures
        ag_n(n + 1, Typ::Record(r1), Typ::Record(r2)) <==> ag_rows(ag_l_eq(n), r1, r2),
{
    reveal_with_fuel(ag_n, 2);
    assert(((n + 1) - 1) as nat == n);
}

/// `RowsAgree` asks nothing of two present entries' fields (`rowsagree_live_free`).
pub(super) proof fn example_rows_agree_live_free()
    ensures
        ag_n(
            1,
            Typ::Record(
                Rw::Ext("l"@, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(Rw::Empty)),
            ),
            Typ::Record(
                Rw::Ext("l"@, Box::new(Typ::Bool), Box::new(Typ::Unit), Box::new(Rw::Empty)),
            ),
        ),
{
    let r1 = Rw::Ext("l"@, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(Rw::Empty));
    let r2 = Rw::Ext("l"@, Box::new(Typ::Bool), Box::new(Typ::Unit), Box::new(Rw::Empty));
    reveal_with_fuel(rents, 2);
    reveal_with_fuel(ag_l, 3);
    reveal_with_fuel(ag_l_eq, 2);
    reveal_with_fuel(ag_n, 2);
    assert forall|l: Seq<char>| #[trigger] ag_l_eq(0)(rents(r1, l), rents(r2, l)) by {
        if l == "l"@ {
            assert(rents(r1, l) =~= seq![(false, Typ::Int, Typ::Unit)]);
            assert(rents(r2, l) =~= seq![(false, Typ::Bool, Typ::Unit)]);
        } else {
            assert(rents(r1, l) =~= Seq::<(bool, Typ, Typ)>::empty());
        }
    }
    lemma_ag_record(0, r1, r2);
}

/// `RowsAgree` rejects a dead field that disagrees with the entry it is paired with
/// (`rowsagree_rejects_dead_clash`).
pub(super) proof fn example_rows_agree_rejects_dead_clash(n: nat)
    ensures
        !ag_n(
            n,
            Typ::Record(
                Rw::Maybe(
                    "l"@,
                    Box::new(Typ::Bool),
                    Box::new(Typ::Int),
                    Box::new(Typ::Unit),
                    Box::new(Rw::Empty),
                ),
            ),
            Typ::Record(
                Rw::Maybe(
                    "l"@,
                    Box::new(Typ::Bool),
                    Box::new(Typ::Bool),
                    Box::new(Typ::Unit),
                    Box::new(Rw::Empty),
                ),
            ),
        ),
{
    let r1 = Rw::Maybe(
        "l"@,
        Box::new(Typ::Bool),
        Box::new(Typ::Int),
        Box::new(Typ::Unit),
        Box::new(Rw::Empty),
    );
    let r2 = Rw::Maybe(
        "l"@,
        Box::new(Typ::Bool),
        Box::new(Typ::Bool),
        Box::new(Typ::Unit),
        Box::new(Rw::Empty),
    );
    reveal_with_fuel(ag_n, 2);
    reveal_with_fuel(rents, 2);
    reveal_with_fuel(ag_l, 2);
    let l = "l"@;
    assert(rents(r1, l) =~= seq![(true, Typ::Int, Typ::Unit)]);
    assert(rents(r2, l) =~= seq![(true, Typ::Bool, Typ::Unit)]);
    lemma_kall_clash(Typ::Int, Typ::Bool);
    if ag_n(n, Typ::Record(r1), Typ::Record(r2)) {
        assert(n > 0);
        let m = (n - 1) as nat;
        lemma_ag_record(m, r1, r2);
        assert(m + 1 == n);
        lemma_ag_rows_at(m, r1, r2, l);
        assert(false);
    }
}

/// `RowsAgree` accepts a dead field that agrees with its pair (`rowsagree_accepts_dead_agreement`).
pub(super) proof fn example_rows_agree_accepts_dead_agreement()
    ensures
        ag_n(
            1,
            Typ::Record(
                Rw::Maybe(
                    "l"@,
                    Box::new(Typ::Bool),
                    Box::new(Typ::Int),
                    Box::new(Typ::Unit),
                    Box::new(Rw::Empty),
                ),
            ),
            Typ::Record(
                Rw::Ext("l"@, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(Rw::Empty)),
            ),
        ),
{
    let r1 = Rw::Maybe(
        "l"@,
        Box::new(Typ::Bool),
        Box::new(Typ::Int),
        Box::new(Typ::Unit),
        Box::new(Rw::Empty),
    );
    let r2 = Rw::Ext("l"@, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(Rw::Empty));
    reveal_with_fuel(rents, 2);
    reveal_with_fuel(ag_l, 3);
    reveal_with_fuel(ag_l_eq, 2);
    reveal_with_fuel(ag_n, 2);
    assert forall|l: Seq<char>| #[trigger] ag_l_eq(0)(rents(r1, l), rents(r2, l)) by {
        if l == "l"@ {
            assert(rents(r1, l) =~= seq![(true, Typ::Int, Typ::Unit)]);
            assert(rents(r2, l) =~= seq![(false, Typ::Int, Typ::Unit)]);
            lemma_kall_refl(Typ::Int);
            lemma_kall_refl(Typ::Unit);
        } else {
            assert(rents(r1, l) =~= Seq::<(bool, Typ, Typ)>::empty());
        }
    }
    lemma_ag_record(0, r1, r2);
}

/// `psA` rejects a presence that is neither `Unit` nor `Bool`, and `ldT` an absent entry whose
/// rest does not lack its label.
pub(super) proof fn example_ps_ld(sg: Subst, s: &Store)
    requires
        forall|v: u32| #[trigger] (sg.ty)(v) == Typ::Int,
    ensures
        !ps_a(
            sg,
            Typ::Record(
                Rw::Maybe(
                    "l"@,
                    Box::new(Typ::Var(0)),
                    Box::new(Typ::Int),
                    Box::new(Typ::Unit),
                    Box::new(Rw::Empty),
                ),
            ),
        ),
        !ld_t(
            s,
            sg,
            Typ::Record(
                Rw::Maybe(
                    "l"@,
                    Box::new(Typ::Bool),
                    Box::new(Typ::Int),
                    Box::new(Typ::Unit),
                    Box::new(Rw::Ext(
                        "l"@,
                        Box::new(Typ::Int),
                        Box::new(Typ::Unit),
                        Box::new(Rw::Empty),
                    )),
                ),
            ),
        ),
{
    reveal_with_fuel(ps_a, 2);
    reveal_with_fuel(psr_a, 2);
    reveal_with_fuel(ld_t, 2);
    reveal_with_fuel(ldr_d, 2);
    reveal_with_fuel(rl_d, 2);
}

pub open spec fn sub_ty(sg: Subst, v: u32) -> Typ {
    (sg.ty)(v)
}

pub open spec fn sub_row(sg: Subst, v: u32) -> Rw {
    (sg.row)(v)
}

/// `sg2` stands for every variable below `lim` as `sg` does, and has the same sorts.
pub open spec fn agree(sg: Subst, sg2: Subst, lim: int) -> bool {
    &&& forall|v: u32| #![trigger sub_ty(sg2, v)] v < lim ==> sub_ty(sg2, v) == sub_ty(sg, v)
    &&& forall|v: u32| #![trigger sub_row(sg2, v)] v < lim ==> sub_row(sg2, v) == sub_row(sg, v)
    &&& sg2.tsort == sg.tsort
    &&& sg2.rsort == sg.rsort
}

pub(super) proof fn lemma_agree_refl(sg: Subst, lim: int)
    ensures
        agree(sg, sg, lim),
{
}

/// Every substitution agrees with itself, as a fact the solver can instantiate.
pub(super) proof fn lemma_agree_self()
    ensures
        forall|sg: Subst, lim: int| #[trigger] agree(sg, sg, lim),
{
    assert forall|sg: Subst, lim: int| #[trigger] agree(sg, sg, lim) by {
        lemma_agree_refl(sg, lim);
    }
}

pub(super) proof fn lemma_agree_trans(a: Subst, b: Subst, c: Subst, l1: int, l2: int, l: int)
    requires
        agree(a, b, l1),
        agree(b, c, l2),
        l <= l1,
        l <= l2,
    ensures
        agree(a, c, l),
{
    assert forall|v: u32| #![trigger sub_ty(c, v)] v < l implies sub_ty(c, v) == sub_ty(a, v) by {
        assert(sub_ty(b, v) == sub_ty(a, v));
    }
    assert forall|v: u32| #![trigger sub_row(c, v)] v < l implies sub_row(c, v) == sub_row(a, v) by {
        assert(sub_row(b, v) == sub_row(a, v));
    }
}

pub(super) proof fn lemma_apply_agree(sg: Subst, sg2: Subst, lim: int, t: Typ)
    requires
        agree(sg, sg2, lim),
        typ_below(t, lim),
    ensures
        apply(sg2, t) == apply(sg, t),
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => {
            assert forall|i: int| 0 <= i < xs.len() implies apply(sg2, xs[i]) == apply(
                sg,
                xs[i],
            ) by {
                lemma_apply_agree(sg, sg2, lim, xs[i]);
            }
            lemma_apply_agree(sg, sg2, lim, *r);
            assert(apply(sg2, t)->Func_0 =~= apply(sg, t)->Func_0);
        },
        Typ::Record(r) => lemma_apply_rw_agree(sg, sg2, lim, r),
        Typ::Variant(r) => lemma_apply_rw_agree(sg, sg2, lim, r),
        Typ::Var(v) => {
            assert(sub_ty(sg2, v) == sub_ty(sg, v));
        },
        _ => {},
    }
}

pub(super) proof fn lemma_apply_rw_agree(sg: Subst, sg2: Subst, lim: int, r: Rw)
    requires
        agree(sg, sg2, lim),
        rw_below(r, lim),
    ensures
        apply_rw(sg2, r) == apply_rw(sg, r),
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, m, rest) => {
            lemma_apply_agree(sg, sg2, lim, *t);
            lemma_apply_agree(sg, sg2, lim, *m);
            lemma_apply_rw_agree(sg, sg2, lim, *rest);
        },
        Rw::Maybe(_, p, t, m, rest) => {
            lemma_apply_agree(sg, sg2, lim, *p);
            lemma_apply_agree(sg, sg2, lim, *t);
            lemma_apply_agree(sg, sg2, lim, *m);
            lemma_apply_rw_agree(sg, sg2, lim, *rest);
        },
        Rw::Var(v) => {
            assert(sub_row(sg2, v) == sub_row(sg, v));
        },
        _ => {},
    }
}

pub(super) proof fn lemma_rwf_mono(s: &Store, s2: &Store, r: Rw)
    requires
        lacks_grow(s, s2),
        rwf(s, r),
    ensures
        rwf(s2, r),
    decreases r,
{
    match r {
        Rw::Ext(l, _, _, rest) => {
            lemma_rl_mono(s, s2, *rest, l);
            lemma_rwf_mono(s, s2, *rest);
        },
        Rw::Maybe(l, _, _, _, rest) => {
            lemma_rl_mono(s, s2, *rest, l);
            lemma_rwf_mono(s, s2, *rest);
        },
        _ => {},
    }
}

/// A store whose lacks sets only grew keeps every row of a substitution well kinded.
pub(super) proof fn lemma_respects_rwf(sg: Subst, s: &Store, s2: &Store)
    requires
        respects(sg, s),
        lacks_grow(s, s2),
    ensures
        forall|v: u32| #![trigger rwf(s2, (sg.row)(v))] rwf(s2, (sg.row)(v)),
{
    assert forall|v: u32| #![trigger rwf(s2, (sg.row)(v))] rwf(s2, (sg.row)(v)) by {
        assert(rwf(s, (sg.row)(v)));
        lemma_rwf_mono(s, s2, (sg.row)(v));
    }
}

pub(super) proof fn lemma_apply_res_k(sg: Subst, s: &Store, t: Typ, k: nat)
    requires
        respects(sg, s),
    ensures
        kall(apply(sg, t), apply(sg, res_k(s, t, k))),
    decreases k,
{
    lemma_kall_refl(apply(sg, t));
    if k > 0 {
        if let Typ::Var(v) = t {
            if let Some(u) = bound(s, v) {
                lemma_apply_res_k(sg, s, u, (k - 1) as nat);
                lemma_kall_trans(
                    apply(sg, t),
                    apply(sg, u),
                    apply(sg, res_k(s, u, (k - 1) as nat)),
                );
            }
        }
    }
}

pub(super) proof fn lemma_apply_rres_k(sg: Subst, s: &Store, r: Rw, k: nat)
    requires
        respects(sg, s),
    ensures
        kr_all(apply_rw(sg, r), apply_rw(sg, rres_k(s, r, k))),
    decreases k,
{
    lemma_kr_all_refl(apply_rw(sg, r));
    if k > 0 {
        if let Rw::Var(v) = r {
            if let Some(u) = rbound(s, v) {
                lemma_apply_rres_k(sg, s, u, (k - 1) as nat);
                lemma_kr_all_trans(
                    apply_rw(sg, r),
                    apply_rw(sg, u),
                    apply_rw(sg, rres_k(s, u, (k - 1) as nat)),
                );
            }
        }
    }
}

/// A row reads as its head under any substitution that extends the store.
pub(super) proof fn lemma_apply_rres(sg: Subst, s: &Store, r: Rw, h: Rw)
    requires
        respects(sg, s),
        rres(s, r) == Some(h),
    ensures
        kr_all(apply_rw(sg, r), apply_rw(sg, h)),
{
    assert(exists|k: nat| rsettles(s, r, k));
    let k = choose|k: nat| rsettles(s, r, k);
    lemma_rres_is(s, r, k);
    lemma_apply_rres_k(sg, s, r, k);
}

/// A type reads as its head under any substitution that extends the store.
pub(super) proof fn lemma_apply_res(sg: Subst, s: &Store, t: Typ, r: Typ)
    requires
        respects(sg, s),
        res(s, t) == Some(r),
    ensures
        kall(apply(sg, t), apply(sg, r)),
{
    assert(exists|k: nat| settles(s, t, k));
    let k = choose|k: nat| settles(s, t, k);
    lemma_res_is(s, t, k);
    lemma_apply_res_k(sg, s, t, k);
}

} // verus!
