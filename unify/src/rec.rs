//! Introducing a recursive type: `μb. body[v := b]`, the type a record literal's receiver variable
//! is bound to. Inside the `verus!` block, verified by `proofs/verus/run.sh`.
//!
//! The checker decides when a receiver closes over itself and which fresh id is the binder; this
//! module builds the type and proves it reads as the calculus's `Rec` over the substitution.

use crate::scheme::inst::{
    copy_const, empty_row, extend_row, func_ty, maybe_row, rec_ty, record_ty, same_body, share,
    var_row, var_ty, variant_ty,
};
use crate::types::ty::{Row, Ty, TypeVar};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

#[cfg(verus_keep_ghost)]
use crate::subst::model::{rw_of, typ_of, Rw, Typ};
#[cfg(verus_keep_ghost)]
use crate::plain::lemma_args_of;
#[cfg(verus_keep_ghost)]
use crate::subst::model::args_of;

/// `t` with the free occurrences of the type variable `v` replaced by the variable `w`, as
/// `Ty::substitute` does: a recursive binder named `v` shadows its body, and row variables and the
/// presence variable of an entry are left alone.
pub open spec fn sub_typ(t: Typ, v: u32, w: u32) -> Typ
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Var(x) => if x == v {
            Typ::Var(w)
        } else {
            t
        },
        Typ::Func(xs, r) => Typ::Func(sub_args(t, v, w, xs.len()), Box::new(sub_typ(*r, v, w))),
        Typ::Record(r) => Typ::Record(sub_rw(r, v, w)),
        Typ::Variant(r) => Typ::Variant(sub_rw(r, v, w)),
        Typ::Rec(b, body) => if b == v {
            t
        } else {
            Typ::Rec(b, Box::new(sub_typ(*body, v, w)))
        },
        _ => t,
    }
}

/// The first `n` arguments of the function type `t`, substituted.
pub open spec fn sub_args(t: Typ, v: u32, w: u32, n: nat) -> Seq<Typ>
    decreases t, 0nat, n,
{
    match t {
        Typ::Func(xs, _) => if n == 0 || n > xs.len() {
            Seq::empty()
        } else {
            sub_args(t, v, w, (n - 1) as nat).push(sub_typ(xs[(n - 1) as int], v, w))
        },
        _ => Seq::empty(),
    }
}

pub open spec fn sub_rw(r: Rw, v: u32, w: u32) -> Rw
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Empty => r,
        Rw::Var(_) => r,
        Rw::Ext(l, t, f, rest) => Rw::Ext(
            l,
            Box::new(sub_typ(*t, v, w)),
            Box::new(sub_typ(*f, v, w)),
            Box::new(sub_rw(*rest, v, w)),
        ),
        Rw::Maybe(l, p, t, f, rest) => Rw::Maybe(
            l,
            p,
            Box::new(sub_typ(*t, v, w)),
            Box::new(sub_typ(*f, v, w)),
            Box::new(sub_rw(*rest, v, w)),
        ),
    }
}

/// The type a receiver `v` is bound to when its record closes over itself under the fresh binder
/// `b`: the record's type with `v` replaced by `b`, under `b`.
pub open spec fn close_typ(body: Typ, v: u32, b: u32) -> Typ {
    Typ::Rec(b, Box::new(sub_typ(body, v, b)))
}

proof fn lemma_sub_args_at(t: Typ, v: u32, w: u32, n: nat)
    requires
        t is Func,
        n <= t->Func_0.len(),
    ensures
        sub_args(t, v, w, n).len() == n,
        forall|i: int|
            0 <= i < n ==> #[trigger] sub_args(t, v, w, n)[i] == sub_typ(t->Func_0[i], v, w),
    decreases n,
{
    if n > 0 {
        lemma_sub_args_at(t, v, w, (n - 1) as nat);
    }
}

/// A recursive body, what replacing makes of it, and whether that differs.
struct Replaced {
    body: Arc<Ty>,
    new: Arc<Ty>,
    changed: bool,
}

spec fn replaced(e: Replaced, v: u32, w: u32) -> bool {
    &&& typ_of(*e.new) == sub_typ(typ_of(*e.body), v, w)
    &&& !e.changed ==> typ_of(*e.new) == typ_of(*e.body)
}

spec fn replaced_all(done: Seq<Replaced>, v: u32, w: u32) -> bool {
    forall|i: int| 0 <= i < done.len() ==> replaced(#[trigger] done[i], v, w)
}

fn replaced_body(
    done: &[Replaced],
    body: &Arc<Ty>,
    Ghost(v): Ghost<u32>,
    Ghost(w): Ghost<u32>,
) -> (r: Option<(Arc<Ty>, bool)>)
    requires
        replaced_all(done@, v, w),
    ensures
        r is Some ==> typ_of(*r->Some_0.0) == sub_typ(typ_of(**body), v, w),
        r is Some && !r->Some_0.1 ==> typ_of(*r->Some_0.0) == typ_of(**body),
{
    let mut i: usize = 0;
    while i < done.len()
        invariant
            i <= done@.len(),
            replaced_all(done@, v, w),
        decreases done.len() - i,
    {
        if same_body(&done[i].body, body) {
            assert(replaced(done@[i as int], v, w));
            return Some((share(&done[i].new), done[i].changed));
        }
        i += 1;
    }
    None
}

/// `t` with the free occurrences of `v` replaced by `w`.
pub fn subst_ty(t: &Ty, v: TypeVar, w: TypeVar) -> (r: Ty)
    ensures
        typ_of(r) == sub_typ(typ_of(*t), v, w),
{
    let mut done: Vec<Replaced> = Vec::new();
    subst_in(t, v, w, &mut done).0
}

/// [`subst_ty`], and whether it changed anything. A recursive body is visited once however often
/// it is mentioned, and one that does not change stays shared with `t`.
fn subst_in(t: &Ty, v: TypeVar, w: TypeVar, done: &mut Vec<Replaced>) -> (r: (Ty, bool))
    requires
        replaced_all(old(done)@, v, w),
    ensures
        replaced_all(final(done)@, v, w),
        typ_of(r.0) == sub_typ(typ_of(*t), v, w),
        !r.1 ==> typ_of(r.0) == typ_of(*t),
    decreases *t,
{
    match t {
        Ty::Var(x) => if *x == v {
            (var_ty(w), true)
        } else {
            (var_ty(*x), false)
        },
        Ty::Func(args, ret) => {
            let mut out: Vec<Ty> = Vec::new();
            let mut changed = false;
            let mut i: usize = 0;
            assert forall|j: int| 0 <= j < args@.len() implies decreases_to!(*t => args@[j]) by {}
            while i < args.len()
                invariant
                    i <= args.len(),
                    out@.len() == i,
                    replaced_all(done@, v, w),
                    forall|j: int| 0 <= j < args@.len() ==> decreases_to!(*t => args@[j]),
                    forall|j: int|
                        0 <= j < i ==> typ_of(#[trigger] out@[j]) == sub_typ(typ_of(args@[j]), v, w),
                    !changed ==> forall|j: int|
                        0 <= j < i ==> typ_of(#[trigger] out@[j]) == typ_of(args@[j]),
                decreases args.len() - i,
            {
                let (a, new) = subst_in(&args[i], v, w, done);
                out.push(a);
                changed = changed || new;
                i += 1;
            }
            let (r, new) = subst_in(ret, v, w, done);
            changed = changed || new;
            let res = func_ty(out, r);
            proof {
                let tt = typ_of(*t);
                let n = args@.len();
                lemma_args_of(*t, n);
                lemma_sub_args_at(tt, v, w, n);
                lemma_args_of(res, n);
                assert(tt == Typ::Func(args_of(*t, n), Box::new(typ_of(**ret))));
                assert(sub_args(tt, v, w, n) =~= args_of(res, n));
                if !changed {
                    assert(args_of(*t, n) =~= args_of(res, n));
                }
            }
            (res, changed)
        },
        Ty::Record(row) => {
            let (row, changed) = subst_row(row, v, w, done);
            (record_ty(row), changed)
        },
        Ty::Variant(row) => {
            let (row, changed) = subst_row(row, v, w, done);
            (variant_ty(row), changed)
        },
        Ty::Rec(b, body) => if *b == v {
            (Ty::Rec(*b, share(body)), false)
        } else {
            let (new, changed) = match replaced_body(done, body, Ghost(v), Ghost(w)) {
                Some(known) => known,
                None => {
                    let (new, changed) = subst_in(body, v, w, done);
                    let new = if changed {
                        Arc::new(new)
                    } else {
                        share(body)
                    };
                    done.push(Replaced { body: share(body), new: share(&new), changed });
                    (new, changed)
                },
            };
            (Ty::Rec(*b, new), changed)
        },
        _ => (copy_const(t), false),
    }
}

/// [`subst_in`] for a row.
fn subst_row(r: &Row, v: TypeVar, w: TypeVar, done: &mut Vec<Replaced>) -> (res: (Row, bool))
    requires
        replaced_all(old(done)@, v, w),
    ensures
        replaced_all(final(done)@, v, w),
        rw_of(res.0) == sub_rw(rw_of(*r), v, w),
        !res.1 ==> rw_of(res.0) == rw_of(*r),
    decreases *r,
{
    match r {
        Row::Empty => (empty_row(), false),
        Row::Var(x) => (var_row(*x), false),
        Row::Extend { label, field, method, at, rest } => {
            let (f, a) = subst_in(field, v, w, done);
            let (g, b) = subst_in(method, v, w, done);
            let (tail, c) = subst_row(rest, v, w, done);
            proof {
                reveal_with_fuel(sub_rw, 2);
            }
            (extend_row(label, f, g, at, tail), a || b || c)
        },
        Row::Maybe { label, pres, field, method, rest } => {
            let (f, a) = subst_in(field, v, w, done);
            let (g, b) = subst_in(method, v, w, done);
            let (tail, c) = subst_row(rest, v, w, done);
            proof {
                reveal_with_fuel(sub_rw, 2);
            }
            (maybe_row(label, *pres, f, g, tail), a || b || c)
        },
    }
}

/// The type the receiver `receiver` is bound to when its record `body` closes over itself under
/// the binder `binder`.
pub fn close_rec(binder: TypeVar, receiver: TypeVar, body: &Ty) -> (r: Ty)
    ensures
        typ_of(r) == close_typ(typ_of(*body), receiver, binder),
{
    rec_ty(binder, subst_ty(body, receiver, binder))
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::entry;
    use crate::types::ty::PLAIN;

    fn sample(receiver: TypeVar) -> Ty {
        Ty::Record(entry(
            "next",
            Ty::Func(vec![Ty::Var(receiver)], Arc::new(Ty::Var(receiver))),
            Row::Maybe {
                label: "peek".to_string(),
                pres: receiver,
                field: Arc::new(Ty::Var(receiver)),
                method: Arc::new(PLAIN),
                rest: Arc::new(Row::Var(receiver)),
            },
        ))
    }

    #[test]
    fn closing_a_receiver_agrees_with_substitute() {
        let body = sample(7);
        let closed = close_rec(9, 7, &body);
        assert_eq!(
            closed,
            Ty::Rec(9, Arc::new(body.substitute(7, &Ty::Var(9))))
        );
    }

    #[test]
    fn a_binder_of_the_same_name_shadows() {
        let body = Ty::Func(
            vec![Ty::Var(7), Ty::Rec(7, Arc::new(Ty::Var(7)))],
            Arc::new(Ty::Var(7)),
        );
        let closed = close_rec(9, 7, &body);
        assert_eq!(
            closed,
            Ty::Rec(
                9,
                Arc::new(Ty::Func(
                    vec![Ty::Var(9), Ty::Rec(7, Arc::new(Ty::Var(7)))],
                    Arc::new(Ty::Var(9))
                ))
            )
        );
    }
}
