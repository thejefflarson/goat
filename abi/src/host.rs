//! The host side of `foreign` functions: the types that may cross the
//! boundary, and the functions a host provides. The interpreter, wasmtime and
//! WAMR all call one `Host`, so a differential test can run a program with a
//! foreign call on each backend and compare.

use crate::HostValue;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

/// The types that may cross the host boundary of a `foreign` function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Boundary {
    /// `Number`: a `Float` on this target.
    Number,
    Int,
    Bool,
    Unit,
    Str,
    /// A type the host owns, as `module.name`: an `i32` handle into a table the
    /// host keeps.
    Foreign(String),
}

impl Boundary {
    pub fn named(name: &str) -> Option<Boundary> {
        match name {
            "Number" => Some(Boundary::Number),
            "Int" => Some(Boundary::Int),
            "Bool" => Some(Boundary::Bool),
            "Unit" => Some(Boundary::Unit),
            "String" => Some(Boundary::Str),
            _ => None,
        }
    }

    /// Whether a parameter of this type has a wasm slot. `Unit` carries no
    /// value, so it is erased from the import's wasm type, and a driver pairing
    /// a host signature with wasm values skips it.
    pub fn has_wasm_slot(&self) -> bool {
        *self != Boundary::Unit
    }
}

/// Every `math` and `text` function the compiler implements itself, as
/// `(module, name, parameter types, result type)` in the names a `foreign`
/// signature writes. The checker rejects any other declaration in those
/// modules; `goat_mir` lowers these without a host import.
pub const INTRINSICS: &[(&str, &str, &[&str], &str)] = &[
    ("math", "sqrt", &["Number"], "Number"),
    ("math", "truncate", &["Number"], "Int"),
    ("text", "byte_length", &["String"], "Int"),
    ("text", "byte_at", &["String", "Int"], "Int"),
    ("text", "char_count", &["String"], "Int"),
    ("text", "char_at", &["String", "Int"], "String"),
    ("text", "join_text", &["String", "String"], "String"),
    ("text", "byte_slice", &["String", "Int", "Int"], "String"),
];

/// Whether `module` is one the compiler owns, so a declaration in it must be
/// in [`INTRINSICS`].
pub fn is_intrinsic_module(module: &str) -> bool {
    INTRINSICS.iter().any(|(m, ..)| *m == module)
}

/// Whether `module.name` with this signature is in [`INTRINSICS`].
pub fn is_intrinsic(module: &str, name: &str, params: &[Boundary], ret: &Boundary) -> bool {
    let is = |names: &[&str], types: &[Boundary]| {
        names.len() == types.len()
            && names
                .iter()
                .zip(types)
                .all(|(n, t)| Boundary::named(n).as_ref() == Some(t))
    };
    INTRINSICS.iter().any(|(m, n, p, r)| {
        *m == module && *n == name && is(p, params) && is(&[r], core::slice::from_ref(ret))
    })
}

pub trait Host {
    /// The type of the function `name` in `module`, or `None` if the host
    /// does not provide it. Compiled code only carries wasm value types, so a
    /// wasm host needs this to tell a `Bool` from a `String` pointer.
    fn signature(&self, module: &str, name: &str) -> Option<(Vec<Boundary>, Boundary)>;

    /// Run `module.name` on `args`; an error traps the program.
    fn call(&mut self, module: &str, name: &str, args: &[HostValue]) -> Result<HostValue, String>;

    /// One frame of an interactive program's picture, encoded as
    /// [`crate::frame`] says. A host that draws replays it; the bytes are the
    /// program's, so a malformed frame is an error.
    fn frame(&mut self, _bytes: &[u8]) -> Result<(), String> {
        Err("this host draws no pictures".to_string())
    }
}

/// The host of a program that calls nothing foreign.
pub struct NoHost;

impl Host for NoHost {
    fn signature(&self, _: &str, _: &str) -> Option<(Vec<Boundary>, Boundary)> {
        None
    }

    fn call(&mut self, module: &str, name: &str, _: &[HostValue]) -> Result<HostValue, String> {
        Err(format!("no host function {module}.{name}"))
    }
}

/// A color name or `#hex` code of at most 32 characters, the only text safe to
/// write into an SVG or HTML attribute (ADR 0014's allowlist). Every Rust host
/// validates colors through this one rule.
pub fn check_color(text: &str) -> Result<(), String> {
    let ok = (1..=32).contains(&text.len())
        && text.chars().all(|c| c.is_ascii_alphanumeric() || c == '#');
    if ok {
        Ok(())
    } else {
        Err(format!(
            "color wants a name like \"red\" or a code like \"#ff8800\", not {text:?}"
        ))
    }
}
