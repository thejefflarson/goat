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

/// Why a thread of a program stopped. Whatever raises a stop says which this is: the message
/// can't, since `trap` takes any text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Stop {
    /// The program's own code: `trap`, arithmetic, or a pattern that doesn't fit.
    Program = 0,
    /// A call to the host failed.
    HostCall = 1,
    OutOfMemory = 2,
    StackOverflow = 3,
    /// The user's Stop.
    Interrupted = 4,
    /// A wait for a message that nothing will end.
    Waiting = 5,
    /// The runtime or the engine found the program's memory or code unfit to go on.
    Fault = 6,
}

impl Stop {
    pub const ALL: [Stop; 7] = [
        Stop::Program,
        Stop::HostCall,
        Stop::OutOfMemory,
        Stop::StackOverflow,
        Stop::Interrupted,
        Stop::Waiting,
        Stop::Fault,
    ];

    /// Whether a task that stops this way hands `Err` to whoever receives from it, on a host
    /// that can contain a failure (ADR 0050). Any other stop ends the program.
    pub const fn contained(self) -> bool {
        match self {
            Stop::Program | Stop::HostCall => true,
            Stop::OutOfMemory
            | Stop::StackOverflow
            | Stop::Interrupted
            | Stop::Waiting
            | Stop::Fault => false,
        }
    }

    /// The name a host that isn't written in Rust knows the stop by.
    pub const fn name(self) -> &'static str {
        match self {
            Stop::Program => "program",
            Stop::HostCall => "host",
            Stop::OutOfMemory => "memory",
            Stop::StackOverflow => "stack",
            Stop::Interrupted => "interrupted",
            Stop::Waiting => "waiting",
            Stop::Fault => "fault",
        }
    }

    /// The stop `code` stands for, as generated code writes it in its instance.
    pub fn from_code(code: u32) -> Stop {
        Stop::ALL
            .into_iter()
            .find(|&stop| stop as u32 == code)
            .unwrap_or(Stop::Fault)
    }
}
