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

/// The tasks a host keeps when it runs each one to the end inside `spawn` and contains its
/// failure (ADR 0050). `F` is what the host keeps of a failure.
#[cfg(feature = "alloc")]
pub struct Caught<F> {
    tasks: alloc::vec::Vec<Option<CaughtTask<F>>>,
    /// Slots of tasks no handle names any more.
    free: alloc::vec::Vec<usize>,
    /// A failure nobody can hear any more has ended the program.
    over: bool,
}

#[cfg(feature = "alloc")]
struct CaughtTask<F> {
    failure: Option<F>,
    heard: bool,
}

#[cfg(feature = "alloc")]
impl<F> CaughtTask<F> {
    fn unheard(&self) -> Option<&F> {
        self.failure.as_ref().filter(|_| !self.heard)
    }
}

#[cfg(feature = "alloc")]
impl<F> Default for Caught<F> {
    fn default() -> Caught<F> {
        Caught {
            tasks: alloc::vec::Vec::new(),
            free: alloc::vec::Vec::new(),
            over: false,
        }
    }
}

#[cfg(feature = "alloc")]
impl<F> Caught<F> {
    /// The id of a new task, or `None` once ids run out.
    pub fn start(&mut self) -> Option<i32> {
        let task = Some(CaughtTask {
            failure: None,
            heard: false,
        });
        let at = match self.free.pop() {
            Some(at) => {
                self.tasks[at] = task;
                at
            }
            None => {
                self.tasks.push(task);
                self.tasks.len() - 1
            }
        };
        i32::try_from(at).ok()
    }

    fn task(&mut self, id: i32) -> Option<&mut CaughtTask<F>> {
        self.tasks.get_mut(usize::try_from(id).ok()?)?.as_mut()
    }

    /// Whether a failure may still be contained: not once one has ended the program.
    pub fn containing(&self) -> bool {
        !self.over
    }

    /// A new call into a program that is still running: one refused by a failure nobody could
    /// hear, as a reload's `init` can be, contains failures again.
    pub fn resume(&mut self) {
        self.over = false;
    }

    /// Keeps `failure` for whoever receives from task `id`. `None` for an unknown task.
    pub fn fail(&mut self, id: i32, failure: F) -> Option<()> {
        self.task(id)?.failure = Some(failure);
        Some(())
    }

    /// Task `id`'s handle has asked for its outcome. `None` for an unknown task.
    pub fn hear(&mut self, id: i32) -> Option<()> {
        self.task(id)?.heard = true;
        Some(())
    }

    /// What task `id` failed with, if it did.
    pub fn failure(&mut self, id: i32) -> Option<&F> {
        self.task(id)?.failure.as_ref()
    }

    /// The last holder of task `id` has let go: the failure nobody heard, which ends the
    /// program. `None` for an unknown task.
    pub fn drop_handle(&mut self, id: i32) -> Option<Option<F>> {
        let at = usize::try_from(id).ok()?;
        let task = self.tasks.get_mut(at)?.take()?;
        self.free.push(at);
        let unheard = task.failure.filter(|_| !task.heard);
        self.over |= unheard.is_some();
        Some(unheard)
    }

    /// What the first failed task that no receive answered for failed with.
    pub fn unheard(&self) -> Option<&F> {
        self.tasks.iter().flatten().find_map(CaughtTask::unheard)
    }
}
