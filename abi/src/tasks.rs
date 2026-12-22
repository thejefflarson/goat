//! What a program's tasks say and how many may run (ADR 0048). Every runtime that
//! runs a task on a thread of its own, and the compiler that words a stuck program's
//! trap, read these from here.

/// What a `receive` that nothing can answer, and a `send` that nothing can make room
/// for, stop the root with. A host that runs a task to the end when it is spawned
/// says it for a task as well.
pub const WAITING_FOR_A_MESSAGE: &str = "waiting for a message nobody can send";

/// What a host call from a task, which has no turtle or window of its own, stops it with, up to
/// the name of the call.
pub const CANNOT_USE: &str = "a task can compute and print, but it can't use ";

/// What a host call from a task, which has no turtle or window of its own, stops it with.
#[cfg(feature = "alloc")]
pub fn cannot_use(module: &str, name: &str) -> alloc::string::String {
    alloc::format!("{CANNOT_USE}{module}.{name}")
}
