//! A value crossing the host boundary. A string is copied: the host never
//! keeps goat's pointer.

use alloc::string::String;

#[derive(Debug, Clone, PartialEq)]
pub enum HostValue {
    Number(f64),
    Int(i64),
    Bool(bool),
    Unit,
    Str(String),
    /// The host's own handle to a value of a foreign type: the `i32` it
    /// returned, handed back unchanged.
    Foreign(i32),
}
