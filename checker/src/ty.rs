//! The type language lives in `goat_unify`; this module keeps the checker's paths to it.

use crate::hir::Boundary;
pub use goat_unify::types::ops::*;
pub use goat_unify::types::show::*;
pub use goat_unify::types::ty::*;

/// The goat type of a value crossing the host boundary as `boundary`.
pub fn ty_of(boundary: Boundary) -> Ty {
    match boundary {
        Boundary::Number => Ty::Float,
        Boundary::Int => Ty::Int,
        Boundary::Bool => Ty::Bool,
        Boundary::Unit => Ty::Unit,
        Boundary::Str => Ty::Str,
        Boundary::Foreign(name) => Ty::Foreign(name),
    }
}
