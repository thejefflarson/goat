//! The checker test helpers every test crate shares. Each takes the prelude a
//! test runs under and the program's source, and panics, naming the source,
//! when the program does not check the way the helper expects.

mod check;
mod diagnostics;
mod lower;

pub use check::{
    accepted, checks, exact_type_of, exact_type_or_error, shown_type_of, type_of, type_or_error,
    warnings_of,
};
pub use diagnostics::{blame, covered, errors_of, first_error, spanned_error};
pub use lower::lowered_root;

/// The prelude of a test that wants nothing in scope but the host's tags.
pub const NO_PRELUDE: &str = "";

/// The list's declaration and a `print` that takes anything and does nothing,
/// for tests that count nodes, type variables and warnings, which the
/// standard prelude would add to.
pub const LISTS_AND_PRINT: &str = "tag List = Empty | Link(_, List)\nprint = program(x) do done";
