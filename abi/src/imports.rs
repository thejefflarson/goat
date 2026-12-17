//! The `goat` imports every compiled module may have, with their wasm types.

/// The module name the runtime imports live under.
pub const MODULE: &str = "goat";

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
