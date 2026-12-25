//! The certificate checker for certified acceptance (ADR 0045). A certificate is a term of the
//! calculus in `proofs/goat_ln.ott` and a derivation of `vtyping` (`proofs/Certificate/VTyping.v`) for
//! it; `check` re-checks the derivation rule for rule. This crate builds for
//! `wasm32-unknown-unknown`: no native dependencies.
//!
//! The checker is verified against `spec/` (ADR 0045): see `docs/design/vtyping-audit.md` for
//! what is proved and what is still pending.
#![forbid(unsafe_code)]
// The verified functions take `&Vec` and `&Exp` owners so their specifications can name the vector
// and the term that holds it, which is also why a field walk carries both owners. Verus does not
// read `?` or `Option::map` on an `Option`, so `open_typ` spells them out.
#![allow(
    clippy::ptr_arg,
    clippy::only_used_in_recursion,
    clippy::too_many_arguments,
    clippy::question_mark,
    clippy::manual_map
)]

#[cfg(verus_keep_ghost)]
mod bridge;
pub mod cert;
mod check;
pub mod env;
#[cfg(verus_keep_ghost)]
mod spec;
pub mod syntax;
pub mod table;
#[cfg(not(verus_keep_ghost))]
mod tree;
mod trusted;
#[cfg(verus_keep_ghost)]
mod view;

pub use cert::{ArmDeriv, Cert, CertError, Deriv, Rule};
pub use check::check;
#[cfg(not(verus_keep_ghost))]
pub use tree::{Mix, MixMap, TreeArm, TreeCert, TreeDeriv};
