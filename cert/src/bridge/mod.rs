//! What the executable checker's proofs say about the specification, apart from `spec/` itself:
//! the atoms a list holds, a term closed under its binders, a binder's stack of atoms read as
//! the term opened at them (`opening`), and what it is for a judgement to have some derivation
//! (`rules`).

mod opening;
mod rules;

pub use opening::*;
pub use rules::*;
