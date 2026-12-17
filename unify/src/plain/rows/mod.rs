//! Row unification: following a row to where it ends, finding an entry, and unifying the entries
//! and tails of two rows. The constructors below are trusted: each says in its `ensures` what
//! row it builds.

mod entries;
mod ext;
mod push;
#[cfg(verus_keep_ghost)]
mod steps;
mod surface;
mod tail;

pub(in crate::plain) use entries::*;
pub(in crate::plain) use ext::*;
pub(in crate::plain) use push::*;
#[cfg(verus_keep_ghost)]
pub(in crate::plain) use steps::*;
pub(in crate::plain) use surface::*;
pub use tail::*;

use super::*;
use crate::types::kinds::is_list_tag;
use vstd::prelude::*;

verus! {

/// A copy of `r`, which reads as `r` does.
#[verifier::external_body]
pub(in crate::plain) fn copy_row(r: &Row) -> (c: Row)
    ensures
        rw_of(c) == rw_of(*r),
{
    r.clone()
}

/// A row that reads as `r`, with the entry kept.
#[verifier::external_body]
#[allow(clippy::ptr_arg)]
pub(in crate::plain) fn kept_entry(label: &String, field: &Ty, method: &Ty, at: &Origin, rest: Row) -> (r: Row)
    ensures
        rw_of(r) == Rw::Ext(
            label@,
            Box::new(typ_of(*field)),
            Box::new(typ_of(*method)),
            Box::new(rw_of(rest)),
        ),
{
    Row::Extend {
        label: label.clone(),
        field: std::sync::Arc::new(field.clone()),
        method: std::sync::Arc::new(method.clone()),
        at: *at,
        rest: std::sync::Arc::new(rest),
    }
}

/// A row that reads as `r`, with the entry of uncertain presence kept.
#[verifier::external_body]
#[allow(clippy::ptr_arg)]
pub(in crate::plain) fn kept_maybe(label: &String, pres: TypeVar, field: &Ty, method: &Ty, rest: Row) -> (r: Row)
    ensures
        rw_of(r) == Rw::Maybe(
            label@,
            Box::new(Typ::Var(pres)),
            Box::new(typ_of(*field)),
            Box::new(typ_of(*method)),
            Box::new(rw_of(rest)),
        ),
{
    Row::Maybe {
        label: label.clone(),
        pres,
        field: std::sync::Arc::new(field.clone()),
        method: std::sync::Arc::new(method.clone()),
        rest: std::sync::Arc::new(rest),
    }
}

/// The row a row variable is bound to when `surface` grows it: the new entry's field and flag
/// are the variables `first` and `first + 2`, and what follows is the row variable `first + 1`.
#[verifier::external_body]
#[allow(clippy::ptr_arg)]
pub(in crate::plain) fn grown_row(label: &String, first: TypeVar) -> (r: Row)
    requires
        first + 2 < u32::MAX,
    ensures
        rw_of(r) == Rw::Ext(
            label@,
            Box::new(Typ::Var(first)),
            Box::new(Typ::Var((first + 2) as u32)),
            Box::new(Rw::Var((first + 1) as u32)),
        ),
{
    Row::Extend {
        label: label.clone(),
        field: std::sync::Arc::new(Ty::Var(first)),
        method: std::sync::Arc::new(Ty::Var(first + 2)),
        at: Origin::default(),
        rest: std::sync::Arc::new(Row::Var(first + 1)),
    }
}

#[verifier::external_body]
pub(in crate::plain) fn var_row(v: TypeVar) -> (r: Row)
    ensures
        rw_of(r) == Rw::Var(v),
{
    Row::Var(v)
}

#[verifier::external_body]
pub(in crate::plain) fn same_label(a: &String, b: &String) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    a == b
}

/// Whether `label` is a tag a list is built from.
#[verifier::external_body]
pub(in crate::plain) fn list_tag(label: &str) -> (r: bool) {
    is_list_tag(label)
}

} // verus!
