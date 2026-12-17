//! What a run leaves behind, the same whichever runtime ran the module.

use alloc::string::String;
use alloc::vec::Vec;

/// What a program traps with when calls (a deeply nested comparison included)
/// nest past what the runtime can hold, on every backend.
pub const STACK_OVERFLOW: &str = "the program called itself too deeply";

/// What a finished program left behind.
pub struct Run {
    pub printed: Vec<String>,
    /// Heap blocks still allocated after `goat_entry`; a correct program leaves none.
    pub live_allocs: u32,
}

/// Why a program halted: the message it gave, and the user's source range
/// (byte offsets) to blame when the trap came from code the user wrote.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stopped {
    pub message: String,
    pub site: Option<(usize, usize)>,
}

/// A program that has run to its end or halted, with everything it printed
/// either way.
pub struct Finished<H> {
    pub printed: Vec<String>,
    pub host: H,
    /// The heap blocks still allocated after a clean finish, or why it halted.
    pub result: Result<u32, Stopped>,
}
