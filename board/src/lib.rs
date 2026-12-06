//! What a goat board provides to a compiled module: the one table of imports
//! it links, and the [`Board`] a firmware implements to back them. A module's
//! imports must all appear in [`TABLE`] with the same wasm types, or WAMR leaves
//! them unlinked and the program traps on its first call; `wamr/tests/board.rs`
//! checks every embedded example against it.
#![no_std]

use core::ffi::CStr;

pub mod format;

#[cfg(feature = "wamr")]
pub mod driver;
#[cfg(feature = "wamr")]
pub mod natives;
#[cfg(feature = "wamr")]
pub mod runtime;
#[cfg(feature = "wamr")]
mod stubs;

/// A native the board registers with WAMR. `signature` is WAMR's notation, the
/// parameter letters in parentheses and then the result: `i` i32, `I` i64,
/// `f` f32, `F` f64. A goat `Int` is an `I`, a `Bool` or a `String` an `i`.
pub struct Native {
    pub module: &'static CStr,
    pub name: &'static CStr,
    pub signature: &'static CStr,
}

const fn native(module: &'static CStr, name: &'static CStr, signature: &'static CStr) -> Native {
    Native {
        module,
        name,
        signature,
    }
}

/// Grouped by module, because registration is one call per module.
pub static TABLE: [Native; 13] = [
    native(c"goat", c"print-number", c"(F)"),
    native(c"goat", c"print-bool", c"(i)"),
    native(c"goat", c"print-int", c"(I)"),
    native(c"goat", c"print-string", c"(i)"),
    native(c"goat", c"write-number", c"(F)"),
    native(c"goat", c"write-int", c"(I)"),
    native(c"goat", c"write-string", c"(i)"),
    native(c"goat", c"write-end", c"()"),
    native(c"goat", c"trap", c"(i)"),
    native(c"gpio", c"write", c"(Ii)"),
    native(c"timer", c"delay", c"(I)"),
    native(c"timer", c"millis", c"()I"),
    native(c"serial", c"print", c"(i)"),
];

/// The hardware behind `gpio`, `timer` and `serial`, one implementation per
/// board. Everything the natives need from a chip goes through here.
pub trait Board {
    fn gpio_write(&mut self, pin: u32, on: bool);
    /// Blocks for `ms` milliseconds, keeping the board's serial link alive.
    fn delay_ms(&mut self, ms: u32);
    fn millis(&mut self) -> u32;
    /// Writes to the serial console, which is also where `print` goes.
    fn serial_write(&mut self, bytes: &[u8]);
}
