//! The frame encoding lives in `goat_abi::frame`; this adds the one piece that
//! needs the checker's types.

use goat_checker::ty::Ty;

pub use goat_abi::frame::*;

pub fn wire_of(ty: &Ty) -> Option<Wire> {
    match ty {
        Ty::Int => Some(Wire::Int),
        Ty::Float => Some(Wire::Float),
        Ty::Bool => Some(Wire::Bool),
        Ty::Str => Some(Wire::Str),
        _ => None,
    }
}
