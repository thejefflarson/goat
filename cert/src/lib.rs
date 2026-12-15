//! The certificate checker for certified acceptance (ADR 0045). A certificate is a term of the
//! calculus in `proofs/goat_ln.ott` and a derivation of `vtyping` (`proofs/GoatVTyping.v`) for
//! it; `check` re-checks the derivation rule for rule. This crate builds for
//! `wasm32-unknown-unknown`: no native dependencies.
#![forbid(unsafe_code)]

pub mod cert;
pub mod check;
pub mod env;
#[cfg(verus_keep_ghost)]
pub mod spec;
pub mod syntax;

pub use cert::{ArmDeriv, Cert, CertError, Deriv};
pub use check::check;
