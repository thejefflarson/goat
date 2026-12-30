//! What a goat board provides to a compiled module: the one table of imports
//! it links, and the [`Board`] a firmware implements to back them. A module's
//! imports must all appear in [`TABLE`] with the same wasm types, or WAMR leaves
//! them unlinked and the program traps on its first call; `wamr/tests/board.rs`
//! checks every embedded example against it.
#![no_std]

#[cfg(test)]
extern crate std;

use goat_abi::imports::{MODULE, RuntimeImport, Val};

#[cfg(any(test, all(feature = "atomic-libcalls", not(target_has_atomic = "32"))))]
mod atomics;
#[cfg(feature = "wamr")]
pub mod driver;
pub mod events;
#[cfg(any(test, feature = "wamr"))]
mod lock;
pub mod native;
#[cfg(feature = "wamr")]
pub mod natives;
pub mod ring;
#[cfg(feature = "wamr")]
pub mod runtime;
pub mod strip;
#[cfg(feature = "wamr")]
mod stubs;

/// A native the board registers with WAMR: the runtime imports every module
/// may have, then the hardware the board backs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Native {
    Runtime(RuntimeImport),
    GpioWrite,
    TimerDelay,
    TimerMillis,
    SerialPrint,
    StripSet,
    StripShow,
}

/// The chips goat has firmware for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Chip {
    C3,
    C6,
    Rp2040,
}

impl Native {
    pub const fn module(self) -> &'static str {
        match self {
            Native::Runtime(_) => MODULE,
            Native::GpioWrite => "gpio",
            Native::TimerDelay | Native::TimerMillis => "timer",
            Native::SerialPrint => "serial",
            Native::StripSet | Native::StripShow => "strip",
        }
    }

    /// Whether a board on `chip` backs this native.
    pub const fn on(self, chip: Chip) -> bool {
        match self {
            Native::Runtime(_)
            | Native::GpioWrite
            | Native::TimerDelay
            | Native::TimerMillis
            | Native::SerialPrint => true,
            Native::StripSet | Native::StripShow => matches!(chip, Chip::C3),
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Native::Runtime(import) => import.name(),
            Native::GpioWrite => "write",
            Native::TimerDelay => "delay",
            Native::TimerMillis => "millis",
            Native::SerialPrint => "print",
            Native::StripSet => "set",
            Native::StripShow => "show",
        }
    }

    /// The signature a `foreign` declaration of this hardware native writes, as
    /// `(parameter types, result type)`; `None` for a runtime import.
    pub const fn declared(self) -> Option<(&'static [&'static str], &'static str)> {
        match self {
            Native::Runtime(_) => None,
            Native::GpioWrite => Some((&["Int", "Bool"], "Unit")),
            Native::TimerDelay => Some((&["Int"], "Unit")),
            Native::TimerMillis => Some((&[], "Int")),
            Native::SerialPrint => Some((&["String"], "Unit")),
            Native::StripSet => Some((&["Int", "Int", "Int", "Int"], "Unit")),
            Native::StripShow => Some((&["Int"], "Unit")),
        }
    }

    /// A goat `Int` is an `i64`, a `Bool` or a `String` an `i32`.
    pub const fn params(self) -> &'static [Val] {
        match self {
            Native::Runtime(import) => import.params(),
            Native::GpioWrite => &[Val::I64, Val::I32],
            Native::TimerDelay => &[Val::I64],
            Native::TimerMillis => &[],
            Native::SerialPrint => &[Val::I32],
            Native::StripSet => &[Val::I64; 4],
            Native::StripShow => &[Val::I64],
        }
    }

    pub const fn result(self) -> Option<Val> {
        match self {
            Native::TimerMillis => Some(Val::I64),
            _ => None,
        }
    }

    /// The type in WAMR's notation: the parameter letters in parentheses and
    /// then the result (`i` i32, `I` i64, `F` f64), as in `(Ii)`.
    pub fn signature(self, out: &mut impl core::fmt::Write) -> core::fmt::Result {
        let letter = |ty: &Val| match ty {
            Val::I32 => 'i',
            Val::I64 => 'I',
            Val::F64 => 'F',
        };
        out.write_char('(')?;
        for ty in self.params() {
            out.write_char(letter(ty))?;
        }
        out.write_char(')')?;
        self.result()
            .iter()
            .try_for_each(|ty| out.write_char(letter(ty)))
    }
}

/// What `chip`'s firmware registers, which is all a module for it may import.
pub fn natives(chip: Chip) -> impl Iterator<Item = Native> {
    TABLE.into_iter().filter(move |native| native.on(chip))
}

/// Grouped by module, because registration is one call per module.
pub static TABLE: [Native; 15] = [
    Native::Runtime(RuntimeImport::PrintNumber),
    Native::Runtime(RuntimeImport::PrintBool),
    Native::Runtime(RuntimeImport::PrintInt),
    Native::Runtime(RuntimeImport::PrintString),
    Native::Runtime(RuntimeImport::WriteNumber),
    Native::Runtime(RuntimeImport::WriteInt),
    Native::Runtime(RuntimeImport::WriteString),
    Native::Runtime(RuntimeImport::WriteEnd),
    Native::Runtime(RuntimeImport::Trap),
    Native::GpioWrite,
    Native::TimerDelay,
    Native::TimerMillis,
    Native::SerialPrint,
    Native::StripSet,
    Native::StripShow,
];

/// The hardware behind `gpio`, `timer`, `serial` and `strip`, one implementation per
/// board. Everything the natives need from a chip goes through here.
pub trait Board {
    fn gpio_write(&mut self, pin: u32, on: bool);
    /// Blocks for `ms` milliseconds, keeping the board's serial link alive.
    fn delay_ms(&mut self, ms: u32);
    fn millis(&mut self) -> u32;
    /// Writes to the serial console, which is also where `print` goes.
    fn serial_write(&mut self, bytes: &[u8]);
    /// `None` on a board without the hardware that times a strip's pulses.
    fn strip(&mut self) -> Option<&mut dyn strip::Strip>;
    /// Turns on the interrupts that push the events a program handles into
    /// [`events::RING`].
    fn listen(&mut self, handled: events::Handled);
    /// Waits until an interrupt may have pushed a record; `pending` says
    /// whether one already has. `false` ends the program.
    fn sleep(&mut self, pending: &dyn Fn() -> bool) -> bool;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_the_c3_has_a_strip() {
        for native in TABLE {
            let strip = native.module() == "strip";
            assert!(native.on(Chip::C3), "{native:?}");
            assert_eq!(native.on(Chip::C6), !strip, "{native:?}");
            assert_eq!(native.on(Chip::Rp2040), !strip, "{native:?}");
        }
    }

    /// Without this, a declaration could type-check and still not link.
    #[test]
    fn each_declared_signature_has_the_natives_wasm_types() {
        let val = |name: &str| match name {
            "Int" => Some(Val::I64),
            "Bool" | "String" => Some(Val::I32),
            "Unit" => None,
            other => panic!("no board type {other}"),
        };
        for native in TABLE {
            let Some((params, ret)) = native.declared() else {
                assert!(matches!(native, Native::Runtime(_)));
                continue;
            };
            assert!(
                params
                    .iter()
                    .filter_map(|p| val(p))
                    .eq(native.params().iter().copied())
            );
            assert_eq!(val(ret), native.result());
        }
    }
}
