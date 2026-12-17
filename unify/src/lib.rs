//! Unification for the checker. The substitution tables (`subst`) and the plain fragment of the
//! unifier (`plain`) sit inside `verus!` blocks and are verified by `proofs/verus/run.sh`; a
//! normal build erases the specifications and proofs. See `proofs/verus/README.md`.
#![forbid(unsafe_code)]

pub mod budget;
pub mod cut;
pub mod env;
#[cfg(verus_keep_ghost)]
pub mod equiv;
pub mod free_vars;
pub mod plain;
pub mod rec;
pub mod scheme;
pub mod span;
pub mod stats;
pub mod subst;
pub mod types;
pub mod unifier;
pub mod widen;

pub use types::kinds;

/// The type language under its old path, for the checker's `ty` module to glob.
pub mod ty {
    pub use crate::types::ops::*;
    pub use crate::types::show::*;
    pub use crate::types::ty::*;
}
