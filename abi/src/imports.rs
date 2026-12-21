//! The `goat` imports every compiled module may have, with their wasm types.

/// The module name the runtime imports live under.
pub const MODULE: &str = "goat";

/// The host import a program with a `draw` hands each frame's bytes to, as the
/// `(i32, i32)` pointer and length of a buffer in the module's memory (ADR
/// 0015). It lives beside, not among, [`RuntimeImport`]: the host provides it,
/// and only when the program draws, so its signature varies with the host's
/// `Host::frame` and the module carries it as a declaration, not a name here.
pub mod scene_frame {
    pub const MODULE: &str = "scene";
    pub const NAME: &str = "frame";
}

/// The host import a threaded module takes fresh heap blocks from, as `(bytes: i32) -> i32`:
/// the host hands out blocks of the one shared memory under a lock, so threads never take the
/// same one (ADR 0048). Like `scene_frame`, it is outside [`RuntimeImport`] because it returns
/// a value and only a threaded module declares it.
pub mod refill {
    pub const MODULE: &str = "goat";
    pub const NAME: &str = "refill";
}

/// The host imports a module for the Pulley interpreter counts references through, each under a
/// mutex the host takes (ADR 0048): Pulley has no wasm atomics, so a host that ever ran its code
/// from more than one thread would otherwise race on a count. `ADD` and `SUB` are
/// `(object: i32, by: i32) -> i32` and return the count they replaced; `LOAD` is
/// `(object: i32) -> i32`. All three read and write the count word of `object` in the module's
/// exported `memory`.
pub mod rc {
    pub const MODULE: &str = "goat";
    pub const ADD: &str = "rc-add";
    pub const SUB: &str = "rc-sub";
    pub const LOAD: &str = "rc-load";
}

/// What a threaded module exports for its host.
pub mod threads {
    /// Copies the module's static data into its shared memory; the host calls it once, on the
    /// first instance.
    pub const LOAD_DATA: &str = "goat_load_data";
    /// The mutable global holding the address of an instance's free-list heads. It starts at
    /// the first instance's table; the host points every later instance at a table of its own.
    pub const TABLE: &str = "goat_table";
    /// `(job: i32) -> ()`: runs a task's closure, whose reference the caller retained.
    pub const TASK_MAIN: &str = "goat_task_main";
}

/// A wasm value type at the boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Val {
    I32,
    I64,
    F64,
}

/// A runtime import. Numbers cross as `f64` and `Int` as `i64` whatever the
/// program's profile; a `Bool` or a string object is an `i32`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuntimeImport {
    PrintNumber,
    PrintBool,
    PrintInt,
    PrintString,
    WriteNumber,
    WriteInt,
    WriteString,
    WriteEnd,
    Trap,
}

impl RuntimeImport {
    pub const ALL: [RuntimeImport; 9] = [
        RuntimeImport::PrintNumber,
        RuntimeImport::PrintBool,
        RuntimeImport::PrintInt,
        RuntimeImport::PrintString,
        RuntimeImport::WriteNumber,
        RuntimeImport::WriteInt,
        RuntimeImport::WriteString,
        RuntimeImport::WriteEnd,
        RuntimeImport::Trap,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            RuntimeImport::PrintNumber => "print-number",
            RuntimeImport::PrintBool => "print-bool",
            RuntimeImport::PrintInt => "print-int",
            RuntimeImport::PrintString => "print-string",
            RuntimeImport::WriteNumber => "write-number",
            RuntimeImport::WriteInt => "write-int",
            RuntimeImport::WriteString => "write-string",
            RuntimeImport::WriteEnd => "write-end",
            RuntimeImport::Trap => "trap",
        }
    }

    /// The parameter types; every runtime import returns nothing.
    pub const fn params(self) -> &'static [Val] {
        match self {
            RuntimeImport::PrintNumber | RuntimeImport::WriteNumber => &[Val::F64],
            RuntimeImport::PrintInt | RuntimeImport::WriteInt => &[Val::I64],
            RuntimeImport::PrintBool
            | RuntimeImport::PrintString
            | RuntimeImport::WriteString
            | RuntimeImport::Trap => &[Val::I32],
            RuntimeImport::WriteEnd => &[],
        }
    }

    pub fn from_name(name: &str) -> Option<RuntimeImport> {
        RuntimeImport::ALL.into_iter().find(|i| i.name() == name)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_round_trip_and_are_distinct() {
        for import in RuntimeImport::ALL {
            assert_eq!(RuntimeImport::from_name(import.name()), Some(import));
        }
        assert_eq!(RuntimeImport::from_name("frame"), None);
    }
}
