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
