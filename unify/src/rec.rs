//! Introducing a recursive type: `μb. body[v := b]`, the type a record literal's receiver variable
//! is bound to. Inside the `verus!` block, verified by `proofs/verus/run.sh`.
//!
//! The checker decides when a receiver closes over itself and which fresh id is the binder; this
//! module builds the type and proves it reads as the calculus's `Rec` over the substitution.

use crate::scheme::inst::{
    copy_const, empty_row, extend_row, func_ty, maybe_row, rec_ty, record_ty, var_row, var_ty,
    variant_ty,
};
use crate::types::ty::{Row, Ty, TypeVar};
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

/// `t` with the free occurrences of `v` replaced by `w`.
pub fn subst_ty(t: &Ty, v: TypeVar, w: TypeVar) -> (r: Ty)
    ensures
        typ_of(r) == sub_typ(typ_of(*t), v, w),
    decreases *t,
{
    match t {
        Ty::Var(x) => if *x == v {
            var_ty(w)
        } else {
            var_ty(*x)
        },
        Ty::Func(args, ret) => {
            let mut out: Vec<Ty> = Vec::new();
            let mut i: usize = 0;
            assert forall|j: int| 0 <= j < args@.len() implies decreases_to!(*t => args@[j]) by {}
            while i < args.len()
                invariant
                    i <= args.len(),
                    out@.len() == i,
                    forall|j: int| 0 <= j < args@.len() ==> decreases_to!(*t => args@[j]),
                    forall|j: int|
                        0 <= j < i ==> typ_of(#[trigger] out@[j]) == sub_typ(typ_of(args@[j]), v, w),
                decreases args.len() - i,
            {
                let a = subst_ty(&args[i], v, w);
                out.push(a);
                i += 1;
            }
            let r = subst_ty(ret, v, w);
            let res = func_ty(out, r);
            proof {
                let tt = typ_of(*t);
                let n = args@.len();
                lemma_args_of(*t, n);
                lemma_sub_args_at(tt, v, w, n);
                lemma_args_of(res, n);
                assert(tt == Typ::Func(args_of(*t, n), Box::new(typ_of(**ret))));
                assert(sub_args(tt, v, w, n) =~= args_of(res, n));
            }
            res
        },
        Ty::Record(row) => record_ty(subst_row(row, v, w)),
        Ty::Variant(row) => variant_ty(subst_row(row, v, w)),
        Ty::Rec(b, body) => if *b == v {
            rec_ty(*b, copy_ty(body))
        } else {
            rec_ty(*b, subst_ty(body, v, w))
        },
        _ => copy_const(t),
    }
}

/// [`subst_ty`] for a row.
pub fn subst_row(r: &Row, v: TypeVar, w: TypeVar) -> (res: Row)
    ensures
        rw_of(res) == sub_rw(rw_of(*r), v, w),
    decreases *r,
{
    match r {
        Row::Empty => empty_row(),
        Row::Var(x) => var_row(*x),
        Row::Extend { label, field, method, at, rest } => {
            let f = subst_ty(field, v, w);
            let g = subst_ty(method, v, w);
            let tail = subst_row(rest, v, w);
            proof {
                reveal_with_fuel(sub_rw, 2);
            }
            extend_row(label, f, g, at, tail)
        },
        Row::Maybe { label, pres, field, method, rest } => {
            let f = subst_ty(field, v, w);
            let g = subst_ty(method, v, w);
            let tail = subst_row(rest, v, w);
            proof {
                reveal_with_fuel(sub_rw, 2);
            }
            maybe_row(label, *pres, f, g, tail)
        },
    }
}

/// A copy of a type.
#[verifier::external_body]
fn copy_ty(t: &Ty) -> (r: Ty)
    ensures
        typ_of(r) == typ_of(*t),
{
    t.clone()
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
    use crate::types::ty::{Origin, PLAIN};
    use std::sync::Arc;

    fn entry(label: &str, field: Ty, rest: Row) -> Row {
        Row::Extend {
            label: label.to_string(),
            field: Arc::new(field),
            method: Arc::new(PLAIN),
            at: Origin::default(),
            rest: Arc::new(rest),
        }
    }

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
