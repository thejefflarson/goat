//! What a program's tasks say and how many may run (ADR 0048). Every runtime that
//! runs a task on a thread of its own, and the compiler that words a stuck program's
//! trap, read these from here.

/// What a `receive` that nothing can answer, and a `send` that nothing can make room
/// for, stop the root with. A host that runs a task to the end when it is spawned
/// says it for a task as well.
pub const WAITING_FOR_A_MESSAGE: &str = "waiting for a message nobody can send";

/// The most tasks one program may have running at once; a `spawn` past it is a
/// resource trap.
pub const MAX_TASKS: usize = 256;

/// The trap of a `spawn` made while [`MAX_TASKS`] tasks are running.
pub const TOO_MANY_TASKS: &str = "too many tasks are running at once (the most is 256)";

/// What a host call from a task, which has no turtle or window of its own, stops it with, up to
/// the name of the call.
pub const CANNOT_USE: &str = "a task can compute and print, but it can't use ";

/// What a host call from a task, which has no turtle or window of its own, stops it with.
#[cfg(feature = "alloc")]
pub fn cannot_use(module: &str, name: &str) -> alloc::string::String {
    alloc::format!("{CANNOT_USE}{module}.{name}")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_resource_trap_names_the_limit() {
        assert_eq!(MAX_TASKS, 256);
        assert!(TOO_MANY_TASKS.ends_with("(the most is 256)"));
    }
}
