//! Instantiating a type scheme over the checker's store: the fresh variables a use of a scheme
//! gets, what they inherit from the variables they stand for, and the scheme's type with its
//! variables renamed to them. Inside the `verus!` block, verified by `proofs/verus/run.sh`.
//!
//! The held equations a carried scheme re-opens, and the origins of the new variables, stay in
//! the checker.

use crate::types::ty::{Origin, Row, Ty, TypeVar};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

use crate::subst::store::Store;
use crate::subst::table::Table;
#[cfg(verus_keep_ghost)]
use crate::subst::model::{rw_of, typ_of, Rw, Typ};
#[cfg(verus_keep_ghost)]
use crate::plain::lemma_args_of;
#[cfg(verus_keep_ghost)]
use crate::subst::model::args_of;

/// What a renaming sends `v` to: its entry, or `v` itself where it has none.
pub open spec fn rn(m: &Table<u32>, v: u32) -> u32 {
    match m.reading(v) {
        Some(w) => w,
        None => v,
    }
}

/// `t` with every variable renamed by `m`, a recursive binder included: the instance of a scheme
/// whose quantified variables are `m`'s keys. Unlike `subst_ty`, a binder is renamed, not a
/// shadow.
pub open spec fn rn_typ(m: &Table<u32>, t: Typ) -> Typ
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Var(v) => Typ::Var(rn(m, v)),
        Typ::Func(xs, r) => Typ::Func(rn_args(m, t, xs.len()), Box::new(rn_typ(m, *r))),
        Typ::Record(r) => Typ::Record(rn_rw(m, r)),
        Typ::Variant(r) => Typ::Variant(rn_rw(m, r)),
        Typ::Rec(b, body) => Typ::Rec(rn(m, b), Box::new(rn_typ(m, *body))),
        _ => t,
    }
}

/// The first `n` arguments of the function type `t`, renamed.
pub open spec fn rn_args(m: &Table<u32>, t: Typ, n: nat) -> Seq<Typ>
    decreases t, 0nat, n,
{
    match t {
        Typ::Func(xs, _) => if n == 0 || n > xs.len() {
            Seq::empty()
        } else {
            rn_args(m, t, (n - 1) as nat).push(rn_typ(m, xs[(n - 1) as int]))
        },
        _ => Seq::empty(),
    }
}

pub open spec fn rn_rw(m: &Table<u32>, r: Rw) -> Rw
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Empty => Rw::Empty,
        Rw::Var(v) => Rw::Var(rn(m, v)),
        Rw::Ext(l, t, f, rest) => Rw::Ext(
            l,
            Box::new(rn_typ(m, *t)),
            Box::new(rn_typ(m, *f)),
            Box::new(rn_rw(m, *rest)),
        ),
        Rw::Maybe(l, p, t, f, rest) => Rw::Maybe(
            l,
            Box::new(rn_typ(m, *p)),
            Box::new(rn_typ(m, *t)),
            Box::new(rn_typ(m, *f)),
            Box::new(rn_rw(m, *rest)),
        ),
    }
}

proof fn lemma_rn_args_at(m: &Table<u32>, t: Typ, n: nat)
    requires
        t is Func,
        n <= t->Func_0.len(),
    ensures
        rn_args(m, t, n).len() == n,
        forall|i: int|
            0 <= i < n ==> #[trigger] rn_args(m, t, n)[i] == rn_typ(m, t->Func_0[i]),
    decreases n,
{
    if n > 0 {
        lemma_rn_args_at(m, t, (n - 1) as nat);
    }
}

#[verifier::external_body]
pub(crate) fn func_ty(args: Vec<Ty>, ret: Ty) -> (t: Ty)
    ensures
        t is Func,
        t->Func_0@ == args@,
        typ_of(*t->Func_1) == typ_of(ret),
{
    Ty::Func(args, Arc::new(ret))
}

#[verifier::external_body]
pub(crate) fn record_ty(row: Row) -> (t: Ty)
    ensures
        typ_of(t) == Typ::Record(rw_of(row)),
{
    Ty::Record(row)
}

#[verifier::external_body]
pub(crate) fn variant_ty(row: Row) -> (t: Ty)
    ensures
        typ_of(t) == Typ::Variant(rw_of(row)),
{
    Ty::Variant(row)
}

#[verifier::external_body]
pub(crate) fn rec_ty(binder: TypeVar, body: Ty) -> (t: Ty)
    ensures
        typ_of(t) == Typ::Rec(binder, Box::new(typ_of(body))),
{
    Ty::Rec(binder, Arc::new(body))
}

#[verifier::external_body]
pub(crate) fn var_ty(v: TypeVar) -> (t: Ty)
    ensures
        typ_of(t) == Typ::Var(v),
{
    Ty::Var(v)
}

#[verifier::external_body]
pub(crate) fn var_row(v: TypeVar) -> (r: Row)
    ensures
        rw_of(r) == Rw::Var(v),
{
    Row::Var(v)
}

#[verifier::external_body]
pub(crate) fn empty_row() -> (r: Row)
    ensures
        rw_of(r) == Rw::Empty,
{
    Row::Empty
}

#[verifier::external_body]
#[allow(clippy::ptr_arg)]
pub(crate) fn extend_row(label: &String, field: Ty, method: Ty, at: &Origin, rest: Row) -> (r: Row)
    ensures
        rw_of(r) == Rw::Ext(
            label@,
            Box::new(typ_of(field)),
            Box::new(typ_of(method)),
            Box::new(rw_of(rest)),
        ),
{
    Row::Extend {
        label: label.clone(),
        field: Arc::new(field),
        method: Arc::new(method),
        at: *at,
        rest: Arc::new(rest),
    }
}

#[verifier::external_body]
#[allow(clippy::ptr_arg)]
pub(crate) fn maybe_row(label: &String, pres: TypeVar, field: Ty, method: Ty, rest: Row) -> (r: Row)
    ensures
        rw_of(r) == Rw::Maybe(
            label@,
            Box::new(Typ::Var(pres)),
            Box::new(typ_of(field)),
            Box::new(typ_of(method)),
            Box::new(rw_of(rest)),
        ),
{
    Row::Maybe {
        label: label.clone(),
        pres,
        field: Arc::new(field),
        method: Arc::new(method),
        rest: Arc::new(rest),
    }
}

/// A copy of a constant type.
#[verifier::external_body]
pub(crate) fn copy_const(t: &Ty) -> (r: Ty)
    requires
        !(t is Var || t is Func || t is Record || t is Variant || t is Rec),
    ensures
        typ_of(r) == typ_of(*t),
{
    t.clone()
}

/// The renaming of a looked-up variable.
fn look(m: &Table<u32>, v: u32) -> (w: u32)
    requires
        m.wf(),
    ensures
        w == rn(m, v),
{
    match m.get(&v) {
        Some(w) => *w,
        None => v,
    }
}

/// Whether `a` and `b` are one body in memory, and so read alike: both are alive here, so one
/// address is one allocation, and nothing changes a type behind an `Arc`. The pinned `vstd`
/// specifies no pointer equality for `Arc`.
#[verifier::external_body]
pub(crate) fn same_body(a: &Arc<Ty>, b: &Arc<Ty>) -> (r: bool)
    ensures
        r ==> typ_of(**a) == typ_of(**b),
{
    Arc::ptr_eq(a, b)
}

/// Another mention of `body`.
pub(crate) fn share(body: &Arc<Ty>) -> (r: Arc<Ty>)
    ensures
        typ_of(*r) == typ_of(**body),
{
    body.clone()
}

/// `t` renamed by `m`.
pub fn rename_ty(t: &Ty, m: &Table<u32>) -> (r: Ty)
    requires
        m.wf(),
    ensures
        typ_of(r) == rn_typ(m, typ_of(*t)),
{
    let mut done: Vec<(Arc<Ty>, Arc<Ty>)> = Vec::new();
    rename_ty_in(t, m, &mut done)
}

/// Whether each pair of `done` is a recursive body and what `m` renames it to.
pub open spec fn renamed_all(m: &Table<u32>, done: Seq<(Arc<Ty>, Arc<Ty>)>) -> bool {
    forall|i: int|
        0 <= i < done.len() ==> typ_of(*(#[trigger] done[i]).1) == rn_typ(m, typ_of(*done[i].0))
}

/// The renamed body `done` holds for `body`.
fn renamed_body(
    done: &[(Arc<Ty>, Arc<Ty>)],
    body: &Arc<Ty>,
    Ghost(m): Ghost<&Table<u32>>,
) -> (r: Option<Arc<Ty>>)
    requires
        renamed_all(m, done@),
    ensures
        r is Some ==> typ_of(*r->Some_0) == rn_typ(m, typ_of(**body)),
{
    let mut i: usize = 0;
    while i < done.len()
        invariant
            i <= done@.len(),
            renamed_all(m, done@),
        decreases done.len() - i,
    {
        if same_body(&done[i].0, body) {
            return Some(share(&done[i].1));
        }
        i += 1;
    }
    None
}

/// [`rename_ty`], renaming a recursive body once however often it is mentioned, so the mentions
/// of the result share one body too.
fn rename_ty_in(t: &Ty, m: &Table<u32>, done: &mut Vec<(Arc<Ty>, Arc<Ty>)>) -> (r: Ty)
    requires
        m.wf(),
        renamed_all(m, old(done)@),
    ensures
        typ_of(r) == rn_typ(m, typ_of(*t)),
        renamed_all(m, final(done)@),
    decreases *t,
{
    match t {
        Ty::Var(v) => var_ty(look(m, *v)),
        Ty::Func(args, ret) => {
            let mut out: Vec<Ty> = Vec::new();
            let mut i: usize = 0;
            assert forall|j: int| 0 <= j < args@.len() implies decreases_to!(*t => args@[j]) by {}
            while i < args.len()
                invariant
                    i <= args.len(),
                    out@.len() == i,
                    m.wf(),
                    renamed_all(m, done@),
                    forall|j: int| 0 <= j < args@.len() ==> decreases_to!(*t => args@[j]),
                    forall|j: int|
                        0 <= j < i ==> typ_of(#[trigger] out@[j]) == rn_typ(m, typ_of(args@[j])),
                decreases args.len() - i,
            {
                let a = rename_ty_in(&args[i], m, done);
                out.push(a);
                i += 1;
            }
            let r = rename_ty_in(ret, m, done);
            let res = func_ty(out, r);
            proof {
                let tt = typ_of(*t);
                let n = args@.len();
                lemma_args_of(*t, n);
                lemma_rn_args_at(m, tt, n);
                lemma_args_of(res, n);
                assert(tt == Typ::Func(args_of(*t, n), Box::new(typ_of(**ret))));
                assert(rn_args(m, tt, n) =~= args_of(res, n));
            }
            res
        },
        Ty::Record(row) => record_ty(rename_row(row, m, done)),
        Ty::Variant(row) => variant_ty(rename_row(row, m, done)),
        Ty::Rec(b, body) => {
            let new = match renamed_body(done, body, Ghost(m)) {
                Some(known) => known,
                None => {
                    let new = Arc::new(rename_ty_in(body, m, done));
                    done.push((share(body), share(&new)));
                    new
                },
            };
            Ty::Rec(look(m, *b), new)
        },
        _ => copy_const(t),
    }
}

fn rename_row(r: &Row, m: &Table<u32>, done: &mut Vec<(Arc<Ty>, Arc<Ty>)>) -> (res: Row)
    requires
        m.wf(),
        renamed_all(m, old(done)@),
    ensures
        rw_of(res) == rn_rw(m, rw_of(*r)),
        renamed_all(m, final(done)@),
    decreases *r,
{
    match r {
        Row::Empty => empty_row(),
        Row::Var(v) => var_row(look(m, *v)),
        Row::Extend { label, field, method, at, rest } => {
            let f = rename_ty_in(field, m, done);
            let g = rename_ty_in(method, m, done);
            let tail = rename_row(rest, m, done);
            proof {
                reveal_with_fuel(rn_rw, 2);
            }
            extend_row(label, f, g, at, tail)
        },
        Row::Maybe { label, pres, field, method, rest } => {
            let f = rename_ty_in(field, m, done);
            let g = rename_ty_in(method, m, done);
            let tail = rename_row(rest, m, done);
            proof {
                reveal_with_fuel(rn_rw, 2);
                reveal_with_fuel(rn_typ, 2);
            }
            maybe_row(label, look(m, *pres), f, g, tail)
        },
    }
}

/// The closed row of the tags from `i` on, each payload renamed by `m`, every flag plain.
pub open spec fn group_row(m: &Table<u32>, tags: Seq<(String, Ty)>, i: nat) -> Rw
    decreases tags.len() - i,
{
    if i >= tags.len() {
        Rw::Empty
    } else {
        Rw::Ext(
            tags[i as int].0@,
            Box::new(rn_typ(m, typ_of(tags[i as int].1))),
            Box::new(Typ::Str),
            Box::new(group_row(m, tags, (i + 1) as nat)),
        )
    }
}

/// The type of a group: its tags as a closed variant, closed over `binder` when it is recursive.
pub open spec fn group_typ(m: &Table<u32>, tags: Seq<(String, Ty)>, recursive: bool, binder: u32) -> Typ {
    let body = Typ::Variant(group_row(m, tags, 0));
    if recursive {
        Typ::Rec(binder, Box::new(body))
    } else {
        body
    }
}

#[verifier::external_body]
fn plain_flag() -> (t: Ty)
    ensures
        typ_of(t) == Typ::Str,
{
    Ty::Str
}

#[verifier::external_body]
fn no_origin() -> (o: Origin) {
    Origin::default()
}

/// The group with `tags` as a type: `self_var` stands for the group in its payloads and
/// `params[i]` for its `i`th parameter; they are replaced by `binder` and `args[i]`.
pub fn instantiate_group(
    tags: &[(String, Ty)],
    recursive: bool,
    binder: TypeVar,
    self_var: TypeVar,
    params: &[TypeVar],
    args: &[TypeVar],
) -> (r: (Ty, Table<u32>))
    requires
        params@.len() == args@.len(),
    ensures
        r.1.wf(),
        typ_of(r.0) == group_typ(&r.1, tags@, recursive, binder),
{
    let mut m: Table<u32> = Table::untracked();
    m.insert(self_var, binder);
    let mut k: usize = 0;
    while k < params.len()
        invariant
            k <= params@.len(),
            params@.len() == args@.len(),
            m.wf(),
        decreases params.len() - k,
    {
        m.insert(params[k], args[k]);
        k += 1;
    }
    let mut row = empty_row();
    let mut i: usize = tags.len();
    proof {
        reveal_with_fuel(group_row, 2);
    }
    while i > 0
        invariant
            i <= tags@.len(),
            m.wf(),
            rw_of(row) == group_row(&m, tags@, i as nat),
        decreases i,
    {
        i -= 1;
        let payload = rename_ty(&tags[i].1, &m);
        row = extend_row(&tags[i].0, payload, plain_flag(), &no_origin(), row);
        proof {
            reveal_with_fuel(group_row, 2);
        }
    }
    let variant = variant_ty(row);
    let ty = if recursive {
        rec_ty(binder, variant)
    } else {
        variant
    };
    (ty, m)
}

/// The fresh variables for a scheme's quantified variables, and the renaming they stand for.
pub struct Minted {
    /// Each quantified variable's newest fresh variable.
    pub renaming: Table<u32>,
    /// The fresh variable taken for each quantified variable, in order.
    pub fresh: Vec<u32>,
}

/// Takes one fresh variable for each of `quantified`, in order. A variable listed twice is taken
/// twice and renamed to the second.
pub fn mint(store: &mut Store, quantified: &[TypeVar]) -> (m: Minted)
    requires
        old(store).wf(),
    ensures
        final(store).wf(),
        m.renaming.wf(),
        m.fresh@.len() == quantified@.len(),
        final(store).subst == old(store).subst,
        final(store).row_subst == old(store).row_subst,
        final(store).kinds == old(store).kinds,
        final(store).row_kinds == old(store).row_kinds,
        final(store).lacks == old(store).lacks,
        final(store).now() == old(store).now(),
        old(store).next_id() + quantified@.len() < u32::MAX ==> {
            &&& final(store).next_id() == old(store).next_id() + quantified@.len()
            &&& forall|i: int|
                0 <= i < quantified@.len() ==> #[trigger] m.fresh@[i] == old(store).next_id() + i
        },
        forall|i: int|
            0 <= i < quantified@.len() ==> #[trigger] m.fresh@[i] < final(store).limit(),
        forall|i: int|
            0 <= i < quantified@.len() && (forall|j: int|
                i < j < quantified@.len() ==> quantified@[j] != quantified@[i])
                ==> #[trigger] m.renaming.reading(quantified@[i]) == Some(m.fresh@[i]),
        forall|x: u32|
            (forall|i: int| 0 <= i < quantified@.len() ==> quantified@[i] != x)
                ==> #[trigger] m.renaming.reading(x) is None,
{
    let mut renaming: Table<u32> = Table::untracked();
    let mut fresh: Vec<u32> = Vec::new();
    let mut k: usize = 0;
    proof {
        assert forall|x: u32| #[trigger] renaming.reading(x) is None by {
            renaming.lemma_reading_is_at_view(x);
        }
    }
    while k < quantified.len()
        invariant
            k <= quantified@.len(),
            store.wf(),
            renaming.wf(),
            renaming.at_view() == u32::MAX,
            fresh@.len() == k,
            store.subst == old(store).subst,
            store.row_subst == old(store).row_subst,
            store.kinds == old(store).kinds,
            store.row_kinds == old(store).row_kinds,
            store.lacks == old(store).lacks,
            store.now() == old(store).now(),
            old(store).next_id() + quantified@.len() < u32::MAX ==> {
                &&& store.next_id() == old(store).next_id() + k
                &&& forall|i: int| 0 <= i < k ==> #[trigger] fresh@[i] == old(store).next_id() + i
            },
            forall|i: int| 0 <= i < k ==> #[trigger] fresh@[i] < store.limit(),
            forall|i: int|
                0 <= i < k && (forall|j: int| i < j < k ==> quantified@[j] != quantified@[i])
                    ==> #[trigger] renaming.reading(quantified@[i]) == Some(fresh@[i]),
            forall|x: u32|
                (forall|i: int| 0 <= i < k ==> quantified@[i] != x)
                    ==> #[trigger] renaming.reading(x) is None,
        decreases quantified.len() - k,
    {
        let id = store.take_id();
        let ghost before = renaming;
        renaming.insert(quantified[k], id);
        fresh.push(id);
        proof {
            renaming.lemma_write_reads(before, quantified@[k as int], id);
            assert forall|i: int|
                0 <= i < k + 1 && (forall|j: int|
                    i < j < k + 1 ==> quantified@[j] != quantified@[i]) implies #[trigger] renaming.reading(
                quantified@[i],
            ) == Some(fresh@[i]) by {
                if i < k {
                    assert(quantified@[k as int] != quantified@[i]);
                    assert(forall|j: int| i < j < k ==> quantified@[j] != quantified@[i]);
                }
            }
        }
        k += 1;
    }
    Minted { renaming, fresh }
}

/// `s` lets `to` lack what `o` has it lack and what `from` lacks.
pub open spec fn lacks_ok(s: &Store, o: &Store, from: u32, to: u32) -> bool {
    forall|l: Seq<char>|
        #[trigger] s.lacks_at(to, u32::MAX, l) == (o.lacks_at(to, u32::MAX, l) || o.lacks_at(
            from,
            u32::MAX,
            l,
        ))
}

/// Whether `fresh` is the variable a renaming sends the `i`th quantified variable to, so the
/// entry for `quantified[i]` is the one a repeated variable keeps.
pub open spec fn keeps(m: &Minted, quantified: Seq<u32>, i: int) -> bool {
    m.renaming.reading(quantified[i]) == Some(m.fresh@[i])
}

/// Gives `to` the labels `from` lacks, and `from`'s kinds and row kinds if it has any.
pub fn inherit_one(store: &mut Store, from: &TypeVar, to: TypeVar)
    requires
        old(store).wf(),
        old(store).now(),
        to < old(store).limit(),
    ensures
        final(store).wf(),
        final(store).now(),
        final(store).next_id() == old(store).next_id(),
        final(store).limit() == old(store).limit(),
        final(store).subst == old(store).subst,
        final(store).row_subst == old(store).row_subst,
        forall|v: u32|
            v != to ==> {
                &&& #[trigger] final(store).kinds.reading_at(v, u32::MAX) == old(
                    store,
                ).kinds.reading_at(v, u32::MAX)
                &&& final(store).row_kinds.reading_at(v, u32::MAX) == old(
                    store,
                ).row_kinds.reading_at(v, u32::MAX)
            },
        forall|v: u32, l: Seq<char>|
            v != to ==> #[trigger] final(store).lacks_at(v, u32::MAX, l) == old(store).lacks_at(
                v,
                u32::MAX,
                l,
            ),
        old(store).kinds.reading_at(*from, u32::MAX) is Some ==> final(store).kinds.reading_at(
            to,
            u32::MAX,
        ) == old(store).kinds.reading_at(*from, u32::MAX),
        old(store).kinds.reading_at(*from, u32::MAX) is None ==> final(store).kinds.reading_at(
            to,
            u32::MAX,
        ) == old(store).kinds.reading_at(to, u32::MAX),
        old(store).row_kinds.reading_at(*from, u32::MAX) is Some
            ==> final(store).row_kinds.reading_at(to, u32::MAX)
            == old(store).row_kinds.reading_at(*from, u32::MAX),
        old(store).row_kinds.reading_at(*from, u32::MAX) is None
            ==> final(store).row_kinds.reading_at(to, u32::MAX)
            == old(store).row_kinds.reading_at(to, u32::MAX),
        forall|l: Seq<char>|
            #[trigger] final(store).lacks_at(to, u32::MAX, l) == (old(store).lacks_at(
                to,
                u32::MAX,
                l,
            ) || old(store).lacks_at(*from, u32::MAX, l)),
{
    let ghost s0 = *store;
    store.inherit_lacks(from, to);
    let ghost s1 = *store;
    let k1 = store.kinds_of(from);
    if let Some(kinds) = k1 {
        store.set_kinds(to, kinds);
    }
    let ghost s2 = *store;
    let k2 = store.row_kinds_of(from);
    if let Some(kinds) = k2 {
        store.set_row_kinds(to, kinds);
    }
    proof {
        assert(k1 is None ==> s2 == s1);
        assert(k2 is None ==> *store == s2);
        assert(s1.kinds == s0.kinds);
        assert(s1.row_kinds == s0.row_kinds);
        assert(s2.lacks == s1.lacks);
        assert(store.lacks == s2.lacks);
        assert(store.kinds == s2.kinds);
        assert(s2.row_kinds == s1.row_kinds);
        store.lemma_lacks_at_follows_lacks(&s1);
        assert forall|v: u32, l: Seq<char>| #[trigger] store.lacks_at(v, u32::MAX, l) == s1.lacks_at(
            v,
            u32::MAX,
            l,
        ) by {}
        assert forall|v: u32, l: Seq<char>|
            #[trigger] s1.lacks_at(v, u32::MAX, l) == (s0.lacks_at(v, u32::MAX, l) || (v == to
                && s0.lacks_at(*from, u32::MAX, l))) by {}
    }
}

/// Whether the `i`th fresh variable takes what `quantified[i]` carries: the renaming keeps the
/// entry, and the variable was in the store before the fresh ids were taken (`first` is the
/// first of them). A variable the store had not yet seen carries nothing.
pub open spec fn inherits(m: &Minted, quantified: Seq<u32>, i: int, first: u32) -> bool {
    keeps(m, quantified, i) && quantified[i] < first
}

/// Gives each fresh variable the labels it lacks, and the kinds of the variable it stands for.
/// A variable renamed twice passes only the entry the renaming keeps.
pub fn inherit(store: &mut Store, quantified: &[TypeVar], m: &Minted, first: u32)
    requires
        old(store).wf(),
        old(store).now(),
        m.renaming.wf(),
        m.fresh@.len() == quantified@.len(),
        forall|i: int| 0 <= i < quantified@.len() ==> #[trigger] m.fresh@[i] < old(store).limit(),
        forall|i: int, j: int|
            0 <= i < j < quantified@.len() ==> #[trigger] m.fresh@[i] != #[trigger] m.fresh@[j],
        forall|j: int| 0 <= j < quantified@.len() ==> first <= #[trigger] m.fresh@[j],
    ensures
        final(store).wf(),
        final(store).now(),
        final(store).next_id() == old(store).next_id(),
        final(store).limit() == old(store).limit(),
        final(store).subst == old(store).subst,
        final(store).row_subst == old(store).row_subst,
        forall|v: u32|
            (forall|j: int| 0 <= j < quantified@.len() ==> m.fresh@[j] != v) ==> {
                &&& #[trigger] final(store).kinds.reading_at(v, u32::MAX) == old(
                    store,
                ).kinds.reading_at(v, u32::MAX)
                &&& final(store).row_kinds.reading_at(v, u32::MAX) == old(
                    store,
                ).row_kinds.reading_at(v, u32::MAX)
                &&& forall|l: Seq<char>|
                    final(store).lacks_at(v, u32::MAX, l) == old(store).lacks_at(v, u32::MAX, l)
            },
        forall|i: int|
            0 <= i < quantified@.len() && inherits(m, quantified@, i, first) ==> {
                &&& old(store).kinds.reading_at(quantified@[i], u32::MAX) is Some
                    ==> #[trigger] final(store).kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                    store,
                ).kinds.reading_at(quantified@[i], u32::MAX)
                &&& old(store).kinds.reading_at(quantified@[i], u32::MAX) is None
                    ==> final(store).kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                    store,
                ).kinds.reading_at(m.fresh@[i], u32::MAX)
                &&& old(store).row_kinds.reading_at(quantified@[i], u32::MAX) is Some
                    ==> final(store).row_kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                    store,
                ).row_kinds.reading_at(quantified@[i], u32::MAX)
                &&& old(store).row_kinds.reading_at(quantified@[i], u32::MAX) is None
                    ==> final(store).row_kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                    store,
                ).row_kinds.reading_at(m.fresh@[i], u32::MAX)
                &&& lacks_ok(final(store), old(store), quantified@[i], m.fresh@[i])
            },
{
    let mut k: usize = 0;
    while k < quantified.len()
        invariant
            k <= quantified@.len(),
            store.wf(),
            store.now(),
            store.next_id() == old(store).next_id(),
            store.limit() == old(store).limit(),
            store.subst == old(store).subst,
            store.row_subst == old(store).row_subst,
            m.renaming.wf(),
            m.fresh@.len() == quantified@.len(),
            forall|i: int|
                0 <= i < quantified@.len() ==> #[trigger] m.fresh@[i] < old(store).limit(),
            forall|i: int, j: int|
                0 <= i < j < quantified@.len() ==> #[trigger] m.fresh@[i] != #[trigger] m.fresh@[j],
            forall|j: int| 0 <= j < quantified@.len() ==> first <= #[trigger] m.fresh@[j],
            forall|v: u32|
                (forall|j: int| 0 <= j < k ==> m.fresh@[j] != v) ==> {
                    &&& #[trigger] store.kinds.reading_at(v, u32::MAX) == old(
                        store,
                    ).kinds.reading_at(v, u32::MAX)
                    &&& store.row_kinds.reading_at(v, u32::MAX) == old(
                        store,
                    ).row_kinds.reading_at(v, u32::MAX)
                    &&& forall|l: Seq<char>|
                        store.lacks_at(v, u32::MAX, l) == old(store).lacks_at(v, u32::MAX, l)
                },
            forall|i: int|
                0 <= i < k && inherits(m, quantified@, i, first) ==> {
                    &&& old(store).kinds.reading_at(quantified@[i], u32::MAX) is Some
                        ==> #[trigger] store.kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                        store,
                    ).kinds.reading_at(quantified@[i], u32::MAX)
                    &&& old(store).kinds.reading_at(quantified@[i], u32::MAX) is None
                        ==> store.kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                        store,
                    ).kinds.reading_at(m.fresh@[i], u32::MAX)
                    &&& old(store).row_kinds.reading_at(quantified@[i], u32::MAX) is Some
                        ==> store.row_kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                        store,
                    ).row_kinds.reading_at(quantified@[i], u32::MAX)
                    &&& old(store).row_kinds.reading_at(quantified@[i], u32::MAX) is None
                        ==> store.row_kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                        store,
                    ).row_kinds.reading_at(m.fresh@[i], u32::MAX)
                    &&& lacks_ok(store, old(store), quantified@[i], m.fresh@[i])
                },
        decreases quantified.len() - k,
    {
        let from = quantified[k];
        let to = m.fresh[k];
        let ghost s0 = *store;
        proof {
            assert(forall|v: u32|
                (forall|j: int| 0 <= j < k ==> m.fresh@[j] != v) ==> {
                    &&& #[trigger] s0.kinds.reading_at(v, u32::MAX) == old(store).kinds.reading_at(v, u32::MAX)
                    &&& s0.row_kinds.reading_at(v, u32::MAX) == old(store).row_kinds.reading_at(v, u32::MAX)
                    &&& forall|l: Seq<char>|
                        s0.lacks_at(v, u32::MAX, l) == old(store).lacks_at(v, u32::MAX, l)
                });
            assert(s0 == *store);
            assert forall|i: int|
                0 <= i < k && inherits(m, quantified@, i, first) implies {
                &&& old(store).kinds.reading_at(quantified@[i], u32::MAX) is Some
                    ==> #[trigger] s0.kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                    store,
                ).kinds.reading_at(quantified@[i], u32::MAX)
                &&& old(store).kinds.reading_at(quantified@[i], u32::MAX) is None
                    ==> s0.kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                    store,
                ).kinds.reading_at(m.fresh@[i], u32::MAX)
                &&& old(store).row_kinds.reading_at(quantified@[i], u32::MAX) is Some
                    ==> s0.row_kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                    store,
                ).row_kinds.reading_at(quantified@[i], u32::MAX)
                &&& old(store).row_kinds.reading_at(quantified@[i], u32::MAX) is None
                    ==> s0.row_kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                    store,
                ).row_kinds.reading_at(m.fresh@[i], u32::MAX)
                &&& lacks_ok(&s0, old(store), quantified@[i], m.fresh@[i])
            } by {
                assert(inherits(m, quantified@, i, first));
                assert(old(store).kinds.reading_at(quantified@[i], u32::MAX) is Some
                    ==> s0.kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                    store,
                ).kinds.reading_at(quantified@[i], u32::MAX));
                assert(old(store).kinds.reading_at(quantified@[i], u32::MAX) is None
                    ==> s0.kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                    store,
                ).kinds.reading_at(m.fresh@[i], u32::MAX));
                assert(old(store).row_kinds.reading_at(quantified@[i], u32::MAX) is Some
                    ==> s0.row_kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                    store,
                ).row_kinds.reading_at(quantified@[i], u32::MAX));
                assert(lacks_ok(&s0, old(store), quantified@[i], m.fresh@[i]));
            }
        }
        let kept = from < first && match m.renaming.get(&from) {
            Some(w) => *w == to,
            None => false,
        };
        proof {
            assert(kept == inherits(m, quantified@, k as int, first));
            assert(kept ==> forall|j: int| 0 <= j < quantified@.len() ==> m.fresh@[j] != from);
            assert(kept ==> from != to);
        }
        if kept {
            inherit_one(store, &from, to);
        }
        proof {
            assert(!kept ==> *store == s0);
            assert(forall|j: int| 0 <= j < k ==> m.fresh@[j] != to);
            assert forall|v: u32|
                (forall|j: int| 0 <= j < k + 1 ==> m.fresh@[j] != v) implies {
                &&& #[trigger] store.kinds.reading_at(v, u32::MAX) == old(
                    store,
                ).kinds.reading_at(v, u32::MAX)
                &&& store.row_kinds.reading_at(v, u32::MAX) == old(
                    store,
                ).row_kinds.reading_at(v, u32::MAX)
                &&& forall|l: Seq<char>|
                    store.lacks_at(v, u32::MAX, l) == old(store).lacks_at(v, u32::MAX, l)
            } by {
                assert(forall|j: int| 0 <= j < k ==> m.fresh@[j] != v);
                assert(v != to);
            }
            assert forall|i: int|
                0 <= i < k + 1 && inherits(m, quantified@, i, first) implies {
                &&& old(store).kinds.reading_at(quantified@[i], u32::MAX) is Some
                    ==> #[trigger] store.kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                    store,
                ).kinds.reading_at(quantified@[i], u32::MAX)
                &&& old(store).kinds.reading_at(quantified@[i], u32::MAX) is None
                    ==> store.kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                    store,
                ).kinds.reading_at(m.fresh@[i], u32::MAX)
                &&& old(store).row_kinds.reading_at(quantified@[i], u32::MAX) is Some
                    ==> store.row_kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                    store,
                ).row_kinds.reading_at(quantified@[i], u32::MAX)
                &&& old(store).row_kinds.reading_at(quantified@[i], u32::MAX) is None
                    ==> store.row_kinds.reading_at(m.fresh@[i], u32::MAX) == old(
                    store,
                ).row_kinds.reading_at(m.fresh@[i], u32::MAX)
                &&& lacks_ok(store, old(store), quantified@[i], m.fresh@[i])
            } by {
                if i < k {
                    assert(m.fresh@[i] != to);
                } else {
                    assert(i == k);
                    assert(forall|j: int| 0 <= j < quantified@.len() ==> m.fresh@[j] != from);
                    assert(forall|j: int| 0 <= j < k ==> m.fresh@[j] != from);
                    assert(forall|j: int| 0 <= j < k ==> m.fresh@[j] != to);
                }
            }
        }
        k += 1;
    }
}

/// Whether a scheme's variable `v` is taken up by an instance: always, or when `skip_bound` is
/// off or the substitution leaves `v` alone.
pub open spec fn taken(s: &Store, skip_bound: bool, v: u32) -> bool {
    !skip_bound || (s.typ_at(v, u32::MAX) is None && s.row_at(v, u32::MAX) is None)
}

/// The variables of `xs` an instance takes, in order.
pub open spec fn taken_of(s: &Store, skip_bound: bool, xs: Seq<u32>) -> Seq<u32>
    decreases xs.len(),
{
    if xs.len() == 0 {
        Seq::empty()
    } else {
        let rest = taken_of(s, skip_bound, xs.drop_last());
        if taken(s, skip_bound, xs.last()) {
            rest.push(xs.last())
        } else {
            rest
        }
    }
}

/// The variables of `xs` an instance takes, in order.
fn collect_taken(store: &Store, skip_bound: bool, xs: &[TypeVar], out: &mut Vec<u32>)
    requires
        store.wf(),
        store.now(),
    ensures
        final(out)@ == old(out)@ + taken_of(store, skip_bound, xs@),
{
    let mut k: usize = 0;
    while k < xs.len()
        invariant
            k <= xs@.len(),
            store.wf(),
            store.now(),
            out@ == old(out)@ + taken_of(store, skip_bound, xs@.take(k as int)),
        decreases xs.len() - k,
    {
        let v = xs[k];
        let take = !skip_bound || (store.bound_ty(&v).is_none() && store.bound_row(&v).is_none());
        proof {
            assert(xs@.take(k as int + 1).drop_last() =~= xs@.take(k as int));
            assert(xs@.take(k as int + 1).last() == v);
        }
        if take {
            out.push(v);
        }
        k += 1;
    }
    proof {
        assert(xs@.take(xs@.len() as int) =~= xs@);
    }
}

/// The fresh variables of an instance of a scheme, and the variables they replace.
pub struct Instance {
    /// The scheme's variables an instance took, in the order they were given fresh ones.
    pub quantified: Vec<u32>,
    pub minted: Minted,
}

/// Instantiates the scheme `forall vars. body`, whose recursive binders are `binders`: takes a
/// fresh variable for each variable the substitution leaves alone (or each, when `skip_bound` is
/// off) and gives it the labels it lacks and the kinds of the variable it replaces. The scheme's
/// body is then `rename_ty` of the returned renaming. While ids last, one id is taken per
/// variable and nothing else changes.
#[verifier::rlimit(200)]
#[verifier::spinoff_prover]
pub fn instantiate(
    store: &mut Store,
    vars: &[TypeVar],
    binders: &[TypeVar],
    skip_bound: bool,
) -> (r: Instance)
    requires
        old(store).wf(),
        old(store).now(),
    ensures
        final(store).wf(),
        final(store).now(),
        final(store).subst == old(store).subst,
        final(store).row_subst == old(store).row_subst,
        r.quantified@ == taken_of(old(store), skip_bound, vars@) + taken_of(
            old(store),
            skip_bound,
            binders@,
        ),
        r.minted.renaming.wf(),
        r.minted.fresh@.len() == r.quantified@.len(),
        forall|i: int|
            0 <= i < r.quantified@.len() && (forall|j: int|
                i < j < r.quantified@.len() ==> r.quantified@[j] != r.quantified@[i])
                ==> #[trigger] r.minted.renaming.reading(r.quantified@[i]) == Some(
                r.minted.fresh@[i],
            ),
        forall|x: u32|
            (forall|i: int| 0 <= i < r.quantified@.len() ==> r.quantified@[i] != x)
                ==> #[trigger] r.minted.renaming.reading(x) is None,
        old(store).next_id() + r.quantified@.len() < u32::MAX ==> {
            &&& final(store).next_id() == old(store).next_id() + r.quantified@.len()
            &&& forall|i: int|
                0 <= i < r.quantified@.len() ==> #[trigger] r.minted.fresh@[i] == old(
                    store,
                ).next_id() + i
            &&& forall|v: u32|
                (forall|j: int| 0 <= j < r.quantified@.len() ==> r.minted.fresh@[j] != v) ==> {
                    &&& #[trigger] final(store).kinds.reading_at(v, u32::MAX) == old(
                        store,
                    ).kinds.reading_at(v, u32::MAX)
                    &&& final(store).row_kinds.reading_at(v, u32::MAX) == old(
                        store,
                    ).row_kinds.reading_at(v, u32::MAX)
                    &&& forall|l: Seq<char>|
                        final(store).lacks_at(v, u32::MAX, l) == old(store).lacks_at(
                            v,
                            u32::MAX,
                            l,
                        )
                }
            &&& forall|i: int|
                0 <= i < r.quantified@.len() && inherits(&r.minted, r.quantified@, i, old(store).next_id()) ==> {
                    &&& #[trigger] final(store).kinds.reading_at(r.minted.fresh@[i], u32::MAX)
                        == old(store).kinds.reading_at(r.quantified@[i], u32::MAX)
                    &&& final(store).row_kinds.reading_at(r.minted.fresh@[i], u32::MAX) == old(
                        store,
                    ).row_kinds.reading_at(r.quantified@[i], u32::MAX)
                    &&& forall|l: Seq<char>|
                        final(store).lacks_at(r.minted.fresh@[i], u32::MAX, l) == old(
                            store,
                        ).lacks_at(r.quantified@[i], u32::MAX, l)
                }
        },
{
    let first = store.peek_id();
    let mut quantified: Vec<u32> = Vec::new();
    collect_taken(store, skip_bound, vars, &mut quantified);
    collect_taken(store, skip_bound, binders, &mut quantified);
    let ghost s0 = *store;
    let minted = mint(store, &quantified);
    let ghost s1 = *store;
    if quantified.len() < (u32::MAX - first) as usize {
        proof {
            s0.lemma_limit_is_next();
            assert forall|i: int, j: int|
                0 <= i < j < quantified@.len() implies #[trigger] minted.fresh@[i]
                != #[trigger] minted.fresh@[j] by {}
        }
        inherit(store, &quantified, &minted, first);
        proof {
            s0.lemma_limit_is_next();
            s1.lemma_lacks_at_follows_lacks(&s0);
            assert forall|i: int|
                0 <= i < quantified@.len() && inherits(&minted, quantified@, i, first) implies {
                &&& #[trigger] store.kinds.reading_at(minted.fresh@[i], u32::MAX) == old(
                    store,
                ).kinds.reading_at(quantified@[i], u32::MAX)
                &&& store.row_kinds.reading_at(minted.fresh@[i], u32::MAX) == old(
                    store,
                ).row_kinds.reading_at(quantified@[i], u32::MAX)
                &&& forall|l: Seq<char>|
                    store.lacks_at(minted.fresh@[i], u32::MAX, l) == old(store).lacks_at(
                        quantified@[i],
                        u32::MAX,
                        l,
                    )
            } by {
                s0.lemma_unused_id(minted.fresh@[i]);
                assert(lacks_ok(store, &s1, quantified@[i], minted.fresh@[i]));
                assert forall|l: Seq<char>|
                    store.lacks_at(minted.fresh@[i], u32::MAX, l) == old(store).lacks_at(
                        quantified@[i],
                        u32::MAX,
                        l,
                    ) by {
                    assert(s1.lacks_at(minted.fresh@[i], u32::MAX, l) == s0.lacks_at(
                        minted.fresh@[i],
                        u32::MAX,
                        l,
                    ));
                    assert(s1.lacks_at(quantified@[i], u32::MAX, l) == s0.lacks_at(
                        quantified@[i],
                        u32::MAX,
                        l,
                    ));
                }
            }
            assert forall|v: u32|
                (forall|j: int| 0 <= j < quantified@.len() ==> minted.fresh@[j] != v) implies {
                &&& #[trigger] store.kinds.reading_at(v, u32::MAX) == old(
                    store,
                ).kinds.reading_at(v, u32::MAX)
                &&& store.row_kinds.reading_at(v, u32::MAX) == old(
                    store,
                ).row_kinds.reading_at(v, u32::MAX)
                &&& forall|l: Seq<char>|
                    store.lacks_at(v, u32::MAX, l) == old(store).lacks_at(v, u32::MAX, l)
            } by {
                assert forall|l: Seq<char>|
                    store.lacks_at(v, u32::MAX, l) == old(store).lacks_at(v, u32::MAX, l) by {
                    assert(s1.lacks_at(v, u32::MAX, l) == s0.lacks_at(v, u32::MAX, l));
                }
            }
        }
    }
    Instance { quantified, minted }
}

/// What a renaming-with-held-equations produces: the type, the id the next variable gets, and the
/// equations made, in the order they are made.
#[cfg(verus_keep_ghost)]
pub struct Rh<T> {
    pub t: T,
    pub n: u32,
    pub eqs: Seq<EqSp>,
}

/// A held equation as the calculus reads it: the entry `label` of presence `pres` has the field
/// `field` once the presence settles present, and the instance's own field variable is `own`.
#[cfg(verus_keep_ghost)]
pub struct EqSp {
    pub label: Seq<char>,
    pub pres: u32,
    pub own: u32,
    pub field: Typ,
    pub rest: Rw,
}

/// The id after taking one.
pub open spec fn sat(n: u32) -> u32 {
    if n < u32::MAX {
        (n + 1) as u32
    } else {
        n
    }
}

/// `rn_typ`, except that each entry of uncertain presence whose presence variable `m` renames
/// gets a field variable of its own, the next id, taken after the ids of its field, method and
/// rest, and an equation from that variable to the renamed field (ADR 0033: a use of the scheme is
/// as open as the entry was).
pub open spec fn rh_typ(m: &Table<u32>, t: Typ, n: u32) -> Rh<Typ>
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Var(v) => Rh { t: Typ::Var(rn(m, v)), n, eqs: Seq::empty() },
        Typ::Func(xs, r) => {
            let a = rh_args(m, t, xs.len(), n);
            let b = rh_typ(m, *r, a.n);
            Rh { t: Typ::Func(a.t, Box::new(b.t)), n: b.n, eqs: a.eqs + b.eqs }
        },
        Typ::Record(r) => {
            let a = rh_rw(m, r, n);
            Rh { t: Typ::Record(a.t), n: a.n, eqs: a.eqs }
        },
        Typ::Variant(r) => {
            let a = rh_rw(m, r, n);
            Rh { t: Typ::Variant(a.t), n: a.n, eqs: a.eqs }
        },
        Typ::Rec(b, body) => {
            let a = rh_typ(m, *body, n);
            Rh { t: Typ::Rec(rn(m, b), Box::new(a.t)), n: a.n, eqs: a.eqs }
        },
        _ => Rh { t, n, eqs: Seq::empty() },
    }
}

/// The first `k` arguments of the function type `t`, in order.
pub open spec fn rh_args(m: &Table<u32>, t: Typ, k: nat, n: u32) -> Rh<Seq<Typ>>
    decreases t, 0nat, k,
{
    match t {
        Typ::Func(xs, _) => if k == 0 || k > xs.len() {
            Rh { t: Seq::empty(), n, eqs: Seq::empty() }
        } else {
            let a = rh_args(m, t, (k - 1) as nat, n);
            let b = rh_typ(m, xs[(k - 1) as int], a.n);
            Rh { t: a.t.push(b.t), n: b.n, eqs: a.eqs + b.eqs }
        },
        _ => Rh { t: Seq::empty(), n, eqs: Seq::empty() },
    }
}

pub open spec fn rh_rw(m: &Table<u32>, r: Rw, n: u32) -> Rh<Rw>
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Empty => Rh { t: Rw::Empty, n, eqs: Seq::empty() },
        Rw::Var(v) => Rh { t: Rw::Var(rn(m, v)), n, eqs: Seq::empty() },
        Rw::Ext(l, f, g, rest) => {
            let a = rh_typ(m, *f, n);
            let b = rh_typ(m, *g, a.n);
            let c = rh_rw(m, *rest, b.n);
            Rh {
                t: Rw::Ext(l, Box::new(a.t), Box::new(b.t), Box::new(c.t)),
                n: c.n,
                eqs: a.eqs + b.eqs + c.eqs,
            }
        },
        Rw::Maybe(l, p, f, g, rest) => {
            let a = rh_typ(m, *f, n);
            let b = rh_typ(m, *g, a.n);
            let c = rh_rw(m, *rest, b.n);
            let eqs = a.eqs + b.eqs + c.eqs;
            match *p {
                Typ::Var(v) if m.reading(v) is Some => {
                    let pres = rn(m, v);
                    Rh {
                        t: Rw::Maybe(
                            l,
                            Box::new(Typ::Var(pres)),
                            Box::new(Typ::Var(c.n)),
                            Box::new(b.t),
                            Box::new(c.t),
                        ),
                        n: sat(c.n),
                        eqs: eqs.push(EqSp { label: l, pres, own: c.n, field: a.t, rest: c.t }),
                    }
                },
                _ => Rh {
                    t: Rw::Maybe(
                        l,
                        Box::new(rn_typ(m, *p)),
                        Box::new(a.t),
                        Box::new(b.t),
                        Box::new(c.t),
                    ),
                    n: c.n,
                    eqs,
                },
            }
        },
    }
}

pub open spec fn typ_arc(t: &Arc<Ty>) -> Typ {
    typ_of(**t)
}

pub open spec fn rw_arc(r: &Arc<Row>) -> Rw {
    rw_of(**r)
}

/// A held equation the checker records: `own` equals `field` once `pres` settles present, in a
/// row whose remainder is `rest`.
pub struct HeldEq {
    pub label: String,
    pub pres: TypeVar,
    pub own: TypeVar,
    pub field: Ty,
    pub rest: Row,
}

pub open spec fn eq_sp(e: HeldEq) -> EqSp {
    EqSp { label: e.label@, pres: e.pres, own: e.own, field: typ_of(e.field), rest: rw_of(e.rest) }
}

/// `b` differs from `a` only in the ids it has handed out.
pub open spec fn only_ids(a: &Store, b: &Store) -> bool {
    &&& a.subst == b.subst
    &&& a.row_subst == b.row_subst
    &&& a.kinds == b.kinds
    &&& a.row_kinds == b.row_kinds
    &&& a.lacks == b.lacks
    &&& a.self_defs == b.self_defs
    &&& a.now() == b.now()
}

#[verifier::external_body]
fn copy_row(r: &Row) -> (c: Row)
    ensures
        rw_of(c) == rw_of(*r),
{
    r.clone()
}

#[verifier::external_body]
#[allow(clippy::ptr_arg)]
fn copy_label(l: &String) -> (c: String)
    ensures
        c@ == l@,
{
    l.clone()
}

/// `t` renamed by `m` as `rh_typ` says: each entry of uncertain presence whose presence variable
/// `m` renames takes a field variable of its own from `store`, and an equation from it to the
/// renamed field is appended to `out`.
#[verifier::rlimit(100)]
pub fn reheld_ty(t: &Ty, m: &Table<u32>, store: &mut Store, out: &mut Vec<HeldEq>) -> (r: Ty)
    requires
        m.wf(),
        old(store).wf(),
    ensures
        final(store).wf(),
        only_ids(final(store), old(store)),
        typ_of(r) == rh_typ(m, typ_of(*t), old(store).next_id()).t,
        final(store).next_id() == rh_typ(m, typ_of(*t), old(store).next_id()).n,
        final(out)@.map_values(|e: HeldEq| eq_sp(e)) == old(out)@.map_values(
            |e: HeldEq| eq_sp(e),
        ) + rh_typ(m, typ_of(*t), old(store).next_id()).eqs,
    decreases *t,
{
    match t {
        Ty::Var(v) => {
            proof {
                reveal_with_fuel(rh_typ, 1);
                assert(old(out)@.map_values(|e: HeldEq| eq_sp(e)) + Seq::<EqSp>::empty() =~= old(
                    out,
                )@.map_values(|e: HeldEq| eq_sp(e)));
            }
            var_ty(look(m, *v))
        },
        Ty::Func(args, ret) => {
            let ghost n0 = store.next_id();
            let ghost base = out@.map_values(|e: HeldEq| eq_sp(e));
            let ghost s0 = *store;
            let mut done: Vec<Ty> = Vec::new();
            let mut i: usize = 0;
            assert forall|j: int| 0 <= j < args@.len() implies decreases_to!(*t => args@[j]) by {}
            let ghost tt = typ_of(*t);
            proof {
                lemma_args_of(*t, args@.len());
                assert(rh_args(m, tt, 0, n0).eqs =~= Seq::<EqSp>::empty());
                assert(base + Seq::<EqSp>::empty() =~= base);
            }
            while i < args.len()
                invariant
                    i <= args.len(),
                    done@.len() == i,
                    m.wf(),
                    store.wf(),
                    only_ids(store, &s0),
                    s0.next_id() == n0,
                    tt == typ_of(*t),
                    t is Func,
                    args == t->Func_0,
                    forall|j: int| 0 <= j < args@.len() ==> decreases_to!(*t => args@[j]),
                    store.next_id() == rh_args(m, tt, i as nat, n0).n,
                    forall|j: int|
                        0 <= j < i ==> typ_of(#[trigger] done@[j]) == rh_args(
                            m,
                            tt,
                            i as nat,
                            n0,
                        ).t[j],
                    rh_args(m, tt, i as nat, n0).t.len() == i,
                    out@.map_values(|e: HeldEq| eq_sp(e)) == base + rh_args(
                        m,
                        tt,
                        i as nat,
                        n0,
                    ).eqs,
                decreases args.len() - i,
            {
                let ghost before = rh_args(m, tt, i as nat, n0);
                let a = reheld_ty(&args[i], m, store, out);
                proof {
                    lemma_args_of(*t, args@.len());
                    assert(tt->Func_0[i as int] == typ_of(args@[i as int]));
                    let step = rh_typ(m, typ_of(args@[i as int]), before.n);
                    assert(rh_args(m, tt, (i + 1) as nat, n0).eqs == before.eqs + step.eqs);
                    assert(base + (before.eqs + step.eqs) =~= (base + before.eqs) + step.eqs);
                }
                done.push(a);
                i += 1;
            }
            let b = reheld_ty(ret, m, store, out);
            let res = func_ty(done, b);
            proof {
                let n = args@.len();
                lemma_args_of(res, n);
                let fa = rh_args(m, tt, n, n0);
                assert(fa.t =~= args_of(res, n));
                reveal_with_fuel(rh_typ, 2);
                assert(base + fa.eqs + rh_typ(m, *tt->Func_1, fa.n).eqs =~= base + (fa.eqs + rh_typ(
                    m,
                    *tt->Func_1,
                    fa.n,
                ).eqs));
            }
            res
        },
        Ty::Record(row) => {
            let rw = reheld_row(row, m, store, out);
            proof {
                reveal_with_fuel(rh_typ, 2);
            }
            record_ty(rw)
        },
        Ty::Variant(row) => {
            let rw = reheld_row(row, m, store, out);
            proof {
                reveal_with_fuel(rh_typ, 2);
            }
            variant_ty(rw)
        },
        Ty::Rec(b, body) => {
            let inner = reheld_ty(body, m, store, out);
            proof {
                reveal_with_fuel(rh_typ, 2);
            }
            rec_ty(look(m, *b), inner)
        },
        _ => {
            proof {
                reveal_with_fuel(rh_typ, 1);
                assert(old(out)@.map_values(|e: HeldEq| eq_sp(e)) + Seq::<EqSp>::empty() =~= old(
                    out,
                )@.map_values(|e: HeldEq| eq_sp(e)));
            }
            copy_const(t)
        },
    }
}

/// `r` renamed by `m` as `rh_rw` says.
#[verifier::rlimit(100)]
pub fn reheld_row(r: &Row, m: &Table<u32>, store: &mut Store, out: &mut Vec<HeldEq>) -> (res: Row)
    requires
        m.wf(),
        old(store).wf(),
    ensures
        final(store).wf(),
        only_ids(final(store), old(store)),
        rw_of(res) == rh_rw(m, rw_of(*r), old(store).next_id()).t,
        final(store).next_id() == rh_rw(m, rw_of(*r), old(store).next_id()).n,
        final(out)@.map_values(|e: HeldEq| eq_sp(e)) == old(out)@.map_values(
            |e: HeldEq| eq_sp(e),
        ) + rh_rw(m, rw_of(*r), old(store).next_id()).eqs,
    decreases *r,
{
    match r {
        Row::Empty => {
            proof {
                reveal_with_fuel(rh_rw, 1);
                assert(old(out)@.map_values(|e: HeldEq| eq_sp(e)) + Seq::<EqSp>::empty() =~= old(
                    out,
                )@.map_values(|e: HeldEq| eq_sp(e)));
            }
            empty_row()
        },
        Row::Var(v) => {
            proof {
                reveal_with_fuel(rh_rw, 1);
                assert(old(out)@.map_values(|e: HeldEq| eq_sp(e)) + Seq::<EqSp>::empty() =~= old(
                    out,
                )@.map_values(|e: HeldEq| eq_sp(e)));
            }
            var_row(look(m, *v))
        },
        Row::Extend { label, field, method, at, rest } => {
            let ghost base = out@.map_values(|e: HeldEq| eq_sp(e));
            let ghost n0 = store.next_id();
            let f = reheld_ty(field, m, store, out);
            let ghost a = rh_typ(m, typ_arc(field), n0);
            let g = reheld_ty(method, m, store, out);
            let ghost b = rh_typ(m, typ_arc(method), a.n);
            let tail = reheld_row(rest, m, store, out);
            proof {
                reveal_with_fuel(rh_rw, 2);
                let c = rh_rw(m, rw_arc(rest), b.n);
                assert(base + a.eqs + b.eqs + c.eqs =~= base + (a.eqs + b.eqs + c.eqs));
            }
            extend_row(label, f, g, at, tail)
        },
        Row::Maybe { label, pres, field, method, rest } => {
            let ghost base = out@.map_values(|e: HeldEq| eq_sp(e));
            let ghost n0 = store.next_id();
            let f = reheld_ty(field, m, store, out);
            let ghost a = rh_typ(m, typ_arc(field), n0);
            let g = reheld_ty(method, m, store, out);
            let ghost b = rh_typ(m, typ_arc(method), a.n);
            let tail = reheld_row(rest, m, store, out);
            let ghost c = rh_rw(m, rw_arc(rest), b.n);
            proof {
                reveal_with_fuel(rh_rw, 2);
                reveal_with_fuel(rh_typ, 2);
                assert(base + a.eqs + b.eqs + c.eqs =~= base + (a.eqs + b.eqs + c.eqs));
            }
            match m.get(pres) {
                Some(w) => {
                    let w = *w;
                    let own = store.take_id();
                    let value = f;
                    let kept = copy_row(&tail);
                    let ghost before = out@;
                    out.push(
                        HeldEq { label: copy_label(label), pres: w, own, field: value, rest: kept },
                    );
                    proof {
                        let e = EqSp {
                            label: label@,
                            pres: w,
                            own: c.n,
                            field: a.t,
                            rest: c.t,
                        };
                        assert(out@.map_values(|e: HeldEq| eq_sp(e)) =~= before.map_values(
                            |e: HeldEq| eq_sp(e),
                        ).push(e));
                        let eqs = a.eqs + b.eqs + c.eqs;
                        assert(base + eqs.push(e) =~= (base + eqs).push(e));
                    }
                    maybe_row(label, w, var_ty(own), g, tail)
                },
                None => {
                    maybe_row(label, *pres, f, g, tail)
                },
            }
        },
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::entry;
    use crate::types::kinds::{Kind, Kinds};
    use crate::types::ops::subst_vars;
    use crate::types::ty::PLAIN;
    use std::collections::{BTreeSet, HashMap};
    use std::rc::Rc;

    fn store_at(next: TypeVar) -> Store {
        Store {
            next,
            ..Store::new()
        }
    }

    fn presence(label: &str, pres: TypeVar, field: Ty, rest: Row) -> Row {
        Row::Maybe {
            label: label.to_string(),
            pres,
            field: Arc::new(field),
            method: Arc::new(PLAIN),
            rest: Arc::new(rest),
        }
    }

    fn renaming(pairs: &[(TypeVar, TypeVar)]) -> (Table<u32>, HashMap<TypeVar, TypeVar>) {
        let mut table = Table::untracked();
        for (old, new) in pairs {
            table.insert(*old, *new);
        }
        (table, pairs.iter().copied().collect())
    }

    #[test]
    fn renaming_a_type_agrees_with_substituting_its_variables() {
        let ty = Ty::Func(
            vec![
                Ty::Var(1),
                Ty::Record(entry(
                    "a",
                    Ty::Var(2),
                    presence("b", 3, Ty::Var(1), Row::Var(4)),
                )),
            ],
            Arc::new(Ty::Rec(
                5,
                Arc::new(Ty::Variant(entry("n", Ty::Var(5), Row::Empty))),
            )),
        );
        let (table, map) = renaming(&[(1, 10), (3, 30), (4, 40), (5, 50)]);
        assert_eq!(rename_ty(&ty, &table), subst_vars(&ty, &map));
        assert_ne!(rename_ty(&ty, &table), ty);
    }

    #[test]
    fn instantiating_takes_consecutive_ids_and_renames_each_variable_once() {
        let mut store = store_at(100);
        let got = instantiate(&mut store, &[7, 3], &[5], false);
        assert_eq!(got.quantified, [7, 3, 5]);
        assert_eq!(got.minted.fresh, [100, 101, 102]);
        assert_eq!(store.peek_id(), 103);
        let body = Ty::Func(vec![Ty::Var(7), Ty::Var(3)], Arc::new(Ty::Var(9)));
        assert_eq!(
            rename_ty(&body, &got.minted.renaming),
            Ty::Func(vec![Ty::Var(100), Ty::Var(101)], Arc::new(Ty::Var(9)))
        );
    }

    #[test]
    fn a_variable_listed_twice_takes_two_ids_and_is_renamed_to_the_second() {
        let mut store = store_at(100);
        let got = instantiate(&mut store, &[7, 7], &[], false);
        assert_eq!(got.minted.fresh, [100, 101]);
        assert_eq!(rename_ty(&Ty::Var(7), &got.minted.renaming), Ty::Var(101));
    }

    #[test]
    fn a_carried_scheme_leaves_out_the_variables_already_bound() {
        let mut store = store_at(100);
        store.bind_ty(3, Rc::new(Ty::Int));
        let kept = instantiate(&mut store, &[3, 4], &[], true);
        assert_eq!(kept.quantified, [4]);
        let all = instantiate(&mut store, &[3, 4], &[], false);
        assert_eq!(all.quantified, [3, 4]);
    }

    #[test]
    fn a_fresh_variable_inherits_the_lacks_and_kinds_of_the_one_it_replaces() {
        let mut store = store_at(100);
        store.ban_labels(2, BTreeSet::from(["x".to_string()]));
        store.set_kinds(1, Kinds::of(Kind::Numeric));
        store.set_row_kinds(2, Kinds::of(Kind::Ordered));
        let got = instantiate(&mut store, &[1, 2, 3], &[], false);
        let [a, b, c] = got.minted.fresh[..] else {
            panic!("three fresh ids")
        };
        assert_eq!(store.kinds_of(&a), Some(Kinds::of(Kind::Numeric)));
        assert_eq!(store.row_kinds_of(&b), Some(Kinds::of(Kind::Ordered)));
        assert!(store.lacks_has(&b, &"x".to_string()));
        assert!(!store.lacks_has(&c, &"x".to_string()));
        assert!(store.is_unkinded(&c));
        assert!(store.kinds_of(&1).is_some(), "the original keeps its kinds");
    }

    #[test]
    fn a_variable_the_store_has_not_seen_carries_nothing_to_its_fresh_one() {
        let mut store = store_at(100);
        store.set_kinds(5, Kinds::of(Kind::Numeric));
        let got = instantiate(&mut store, &[5, 150], &[], false);
        let [a, b] = got.minted.fresh[..] else {
            panic!("two fresh ids")
        };
        assert_eq!(store.kinds_of(&a), Some(Kinds::of(Kind::Numeric)));
        assert!(store.is_unkinded(&b));
    }

    #[test]
    fn a_recursive_group_is_its_tags_closed_over_the_binder_with_parameters_replaced() {
        let group = crate::types::ty::Group {
            name: "List".to_string(),
            tags: vec![
                ("Nil".to_string(), Ty::Unit),
                (
                    "Cons".to_string(),
                    Ty::Record(entry(
                        "0",
                        Ty::Var(crate::types::ty::Group::param(0)),
                        entry_row("1", Ty::Var(crate::types::ty::Group::SELF)),
                    )),
                ),
            ],
            recursive: true,
            params: 1,
        };
        let got = group.instantiate_with(40, &[41]);
        let expected = Ty::Rec(
            40,
            Arc::new(Ty::Variant(entry(
                "Nil",
                Ty::Unit,
                entry_row(
                    "Cons",
                    Ty::Record(entry("0", Ty::Var(41), entry_row("1", Ty::Var(40)))),
                ),
            ))),
        );
        assert_eq!(got, expected);
        let mut plain = group;
        plain.recursive = false;
        assert!(matches!(plain.instantiate_with(40, &[41]), Ty::Variant(_)));
    }

    fn entry_row(label: &str, field: Ty) -> Row {
        entry(label, field, Row::Empty)
    }

    #[test]
    fn instantiating_leaves_the_substitution_alone() {
        let mut store = store_at(100);
        store.bind_ty(1, Rc::new(Ty::Var(2)));
        let marks = store.mark();
        instantiate(&mut store, &[2, 3], &[], false);
        assert_eq!(store.mark().tys, marks.tys);
        assert_eq!(store.mark().rows, marks.rows);
    }

    fn nested_entries() -> Ty {
        let inner = presence("b", 3, Ty::Var(1), Row::Var(4));
        Ty::Func(
            vec![Ty::Record(presence("a", 2, Ty::Record(inner), Row::Var(5)))],
            Arc::new(Ty::Record(presence("c", 9, Ty::Var(2), Row::Empty))),
        )
    }

    fn put_back(ty: &Ty, made: &[HeldEq]) -> Ty {
        let by_own: HashMap<TypeVar, &Ty> = made.iter().map(|e| (e.own, &e.field)).collect();
        fn ty_of(ty: &Ty, by_own: &HashMap<TypeVar, &Ty>) -> Ty {
            match ty {
                Ty::Func(args, ret) => Ty::Func(
                    args.iter().map(|a| ty_of(a, by_own)).collect(),
                    Arc::new(ty_of(ret, by_own)),
                ),
                Ty::Record(row) => Ty::Record(row_of(row, by_own)),
                other => other.clone(),
            }
        }
        fn row_of(row: &Row, by_own: &HashMap<TypeVar, &Ty>) -> Row {
            match row {
                Row::Maybe {
                    label,
                    pres,
                    field,
                    method,
                    rest,
                } => {
                    let field = match &**field {
                        Ty::Var(own) if let Some(value) = by_own.get(own) => ty_of(value, by_own),
                        other => ty_of(other, by_own),
                    };
                    Row::Maybe {
                        label: label.clone(),
                        pres: *pres,
                        field: Arc::new(field),
                        method: method.clone(),
                        rest: Arc::new(row_of(rest, by_own)),
                    }
                }
                other => other.clone(),
            }
        }
        ty_of(ty, &by_own)
    }

    #[test]
    fn reholding_gives_each_renamed_entry_a_field_and_an_equation_in_the_order_made() {
        let mut store = store_at(100);
        let (table, _) = renaming(&[(2, 20), (3, 30), (4, 40)]);
        let mut made = Vec::new();
        let ty = nested_entries();
        let got = reheld_ty(&ty, &table, &mut store, &mut made);
        let labels: Vec<_> = made
            .iter()
            .map(|e| (e.label.as_str(), e.pres, e.own))
            .collect();
        assert_eq!(labels, [("b", 30, 100), ("a", 20, 101)]);
        assert_eq!(store.peek_id(), 102);
        assert_eq!(made[0].field, Ty::Var(1));
        assert_eq!(made[0].rest, Row::Var(40));
        assert_eq!(put_back(&got, &made), rename_ty(&ty, &table));
    }

    #[test]
    fn reholding_with_no_renamed_presence_is_a_renaming() {
        let mut store = store_at(100);
        let (table, _) = renaming(&[(1, 10), (4, 40)]);
        let mut made = Vec::new();
        let ty = nested_entries();
        let got = reheld_ty(&ty, &table, &mut store, &mut made);
        assert!(made.is_empty());
        assert_eq!(store.peek_id(), 100);
        assert_eq!(got, rename_ty(&ty, &table));
    }

    #[test]
    fn reholding_leaves_the_substitution_and_constraints_alone() {
        let mut store = store_at(100);
        store.bind_ty(1, Rc::new(Ty::Int));
        store.set_kinds(2, Kinds::of(Kind::Numeric));
        let marks = store.mark();
        let (table, _) = renaming(&[(2, 20), (3, 30)]);
        reheld_ty(&nested_entries(), &table, &mut store, &mut Vec::new());
        assert_eq!(store.mark().tys, marks.tys);
        assert_eq!(store.mark().rows, marks.rows);
        assert!(store.kinds_of(&2).is_some());
        assert!(store.is_unkinded(&100));
    }
}
