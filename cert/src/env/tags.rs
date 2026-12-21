//! Tag groups: the slots a tag carries and the host boundary types.

use super::*;

verus! {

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

} // verus!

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

/// The prelude's `tag Lookup = Missing | Found(_)`: a bare tag, then a tag with one slot of code 6.
fn lookup_group(w: &Gdecl) -> bool {
    w.tags == [vec![], vec![6]]
}

/// `var a` as the body's quantified variable.
fn is_var(t: &Typ, a: Atom) -> bool {
    matches!(t, Typ::Var(b) if *b == a)
}

/// `a -> Unit`.
fn consumer(t: &Typ, a: Atom) -> bool {
    matches!(t, Typ::Arrow(p, r) if is_var(p, a) && **r == Typ::Unit)
}

/// `h -> a`.
fn receive_ty(t: &Typ, a: Atom, h: Atom) -> bool {
    matches!(t, Typ::Arrow(p, r) if is_var(p, h) && is_var(r, a))
}

/// `h -> a -> Unit`.
fn send_ty(t: &Typ, a: Atom, h: Atom) -> bool {
    matches!(t, Typ::Arrow(p, r) if is_var(p, h) && consumer(r, a))
}

/// `h -> Lookup(a -> Unit)`.
fn try_receive_ty(t: &Typ, a: Atom, h: Atom) -> bool {
    matches!(t, Typ::Arrow(p, r) if is_var(p, h)
        && matches!(&**r, Typ::Grp(w, arg) if lookup_group(w) && consumer(arg, a)))
}

/// `{ receive: h -> a, try_receive: h -> Lookup(a -> Unit) }`, the labels distinct.
fn task_handle(r: &Row, a: Atom, h: Atom) -> bool {
    matches!(r, Row::Ext(lr, receive, rest) if receive_ty(receive, a, h)
        && matches!(&**rest, Row::Ext(lt, try_receive, end)
            if lr != lt && try_receive_ty(try_receive, a, h) && **end == Row::Empty))
}

/// Whether the row labels a field `l`.
fn row_labels(r: &Row, l: Label) -> bool {
    matches!(r, Row::Ext(m, _, rest) if *m == l || row_labels(rest, l))
}

/// The task handle with `send: h -> a -> Unit` in front, the three labels distinct.
fn channel_handle(r: &Row, a: Atom, h: Atom) -> bool {
    matches!(r, Row::Ext(ls, send, rest)
        if send_ty(send, a, h) && task_handle(rest, a, h) && !row_labels(rest, *ls))
}

/// `Unit -> channel`, `Int -> channel`, or `(Unit -> a) -> task`, over the variables `a` and `h`.
fn builtin_body(t: &Typ, a: Atom, h: Atom) -> bool {
    let Typ::Arrow(param, ret) = t else {
        return false;
    };
    let Typ::Record(handle) = &**ret else {
        return false;
    };
    match &**param {
        Typ::Unit | Typ::Int => channel_handle(handle, a, h),
        Typ::Arrow(unit, result) => {
            **unit == Typ::Unit && is_var(result, a) && task_handle(handle, a, h)
        }
        _ => false,
    }
}

/// `host_poly`: exactly the three built-in schemes `forall a h.` over `channel`, `bounded_channel`
/// and `spawn`, with every quantified variable unconstrained.
fn builtin_scheme(s: &Scheme) -> bool {
    let mut quantified = s.tq.iter();
    let (Some(&p), Some(&q), None) = (quantified.next(), quantified.next(), quantified.next())
    else {
        return false;
    };
    s.rq.is_empty()
        && s.sk.iter().all(|(_, k)| *k == Sort::Any)
        && s.rk
            .iter()
            .all(|(_, k)| k.sort == Sort::Any && k.lacks.is_empty())
        && (builtin_body(&s.body, p, q) || builtin_body(&s.body, q, p))
}

/// A host entry is a monomorphic `host_ty`, or one of the built-in schemes.
pub fn host_scheme(s: &Scheme) -> bool {
    if s.tq.is_empty() && s.rq.is_empty() && s.sk.is_empty() && s.rk.is_empty() {
        host_ty(&s.body)
    } else {
        builtin_scheme(s)
    }
}
