use std::fmt;

use crate::{FuncId, Local};

/// A backend that rejects a program, named in its diagnostics.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Backend {
    Wasm,
    Native,
}

/// Why a backend could not emit a program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EmitError {
    Unsupported(Backend, &'static str),
    UnknownFunc(FuncId),
    UnboundLocal(Local),
    Malformed(&'static str),
    /// A resource bound, not a fault in the program: it nests deeper than the
    /// emitter's recursion allows.
    /// Carries the source range of the last `Site` emitted before the limit.
    TooComplex(Option<(usize, usize)>),
    /// A resource bound on one function: why, and the source range of the function, when it
    /// has one.
    TooBig(&'static str, Option<(usize, usize)>),
}

impl fmt::Display for EmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EmitError::Unsupported(Backend::Wasm, what) => {
                write!(f, "unsupported by the wasm backend: {what}")
            }
            EmitError::Unsupported(Backend::Native, what) => {
                write!(f, "not yet supported by the native backend: {what}")
            }
            EmitError::UnknownFunc(id) => write!(f, "unknown function {}", id.0),
            EmitError::UnboundLocal(l) => write!(f, "unbound local {}", l.0),
            EmitError::Malformed(what) => write!(f, "malformed MIR: {what}"),
            EmitError::TooComplex(_) => write!(f, "program too complex: it nests too deeply"),
            EmitError::TooBig(why, _) => write!(f, "program too complex: {why}"),
        }
    }
}

impl EmitError {
    /// The source range to blame for a resource limit, when a `Site` was seen.
    pub fn site(&self) -> Option<(usize, usize)> {
        match self {
            EmitError::TooComplex(site) | EmitError::TooBig(_, site) => *site,
            _ => None,
        }
    }

    /// Whether the program hit a resource bound rather than a fault in the compiler.
    pub fn is_resource_limit(&self) -> bool {
        matches!(self, EmitError::TooComplex(_) | EmitError::TooBig(..))
    }
}

impl std::error::Error for EmitError {}
