//! The type language lives in `goat_unify`; this module keeps the checker's paths to it.

use crate::hir::Boundary;
pub use goat_unify::ty::*;

impl From<Boundary> for Ty {
    fn from(boundary: Boundary) -> Ty {
        match boundary {
            Boundary::Number => Ty::Float,
            Boundary::Int => Ty::Int,
            Boundary::Bool => Ty::Bool,
            Boundary::Unit => Ty::Unit,
            Boundary::Str => Ty::Str,
            Boundary::Foreign(name) => Ty::Foreign(name),
        }
    }
}
