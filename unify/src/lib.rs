//! Unification for the checker. The substitution tables (`table`, `store`) and the plain
//! fragment of the unifier (`plain`) sit inside `verus!` blocks and are verified by
//! `proofs/verus/run.sh`; a normal build erases the specifications and proofs. See
//! `proofs/verus/README.md`.
#![forbid(unsafe_code)]

pub mod budget;
pub mod cycles;
pub mod envindex;
pub mod envtrack;
#[cfg(verus_keep_ghost)]
pub mod equiv;
pub mod flow;
pub mod inst;
pub mod kinds;
pub mod plain;
pub mod quantify;
pub mod rec;
pub mod req;
pub mod resolve;
pub mod span;
pub mod stats;
pub mod store;
pub mod table;
pub mod ty;
pub mod unifier;
