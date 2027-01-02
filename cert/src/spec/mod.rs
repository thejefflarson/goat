//! `vtyping` of `proofs/Certificate/VTyping.v` as a Verus specification. The types and terms mirror
//! `syntax.rs` and `env/` one constructor each, with atoms, labels and indices as `nat` and
//! finite maps and sets as `Seq`, `Set` and `Map`. `Deriv`, `FDeriv` and `ADeriv` have one
//! variant per constructor of `vtyping`, `vfield_typing` and `varms`, under the same names; a
//! variant's fields are the constructor's variables that its conclusion does not fix, and `valid`
//! states its premises against a judgement passed down. The audit table in
//! `docs/design/vtyping-audit.md` sets each variant beside its Coq constructor.
//!
//! `syntax` holds the types, rows and terms, `env` the sorts, contexts and decidable side
//! conditions, and `vtyping` the relation itself.

mod env;
mod syntax;
mod table;
mod vtyping;

pub use env::*;
pub use syntax::*;
pub use table::*;
pub use vtyping::*;
