//! Tasks and channels on platform threads (ADR 0048). Generated code reaches this through
//! `goat.*` foreign calls: `spawn` starts an OS thread over the program's shared heap, and a
//! channel is a lock and a count the program's own queue is guarded by. What a channel and a task
//! mean (waiting, stuck programs, traps, the deterministic baton) is `goat_tasks`, shared with
//! every other host that runs tasks on threads; this module starts the threads.

use crate::abi::{Ctx, GoatValue, Heap, Instance, VALUE_BOOL, VALUE_FOREIGN};
use crate::adapter::Adapter;
use crate::leave;
use crate::thread::{Finished, Handoff, Thunk, spawn_with};
use goat_abi::tasks::Stop;
use goat_abi::{Boundary, Host, HostValue};
use goat_tasks::{Failure, Reply};
pub use goat_tasks::{Halt, Role};
use std::ops::Deref;
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering};

/// Stack for a task's thread: address space, not memory. A task that recurses past it ends in
/// goat's stack-overflow trap, as the root does on its larger one.
pub const TASK_STACK_BYTES: usize = 64 << 20;

/// What a task's thread may do besides compute: print. It has no turtle or window of its own.
pub struct TaskHost;

impl Host for TaskHost {
    fn signature(&self, _: &str, _: &str) -> Option<(Vec<Boundary>, Boundary)> {
        None
    }

    fn call(&mut self, module: &str, name: &str, _: &[HostValue]) -> Result<HostValue, String> {
        Err(goat_abi::tasks::cannot_use(module, name))
    }
}

/// What an adapter holds to reach the program's tasks.
pub struct TaskLink {
    pub shared: Arc<Tasks>,
    pub role: Role,
}

type Core = goat_tasks::Tasks<Instance>;

/// What a `goat.*` call answers a program with.
pub enum Answer {
    Value(GoatValue),
    /// Text the caller keeps alive until the program has copied it.
    Text(String),
}

/// The state of a program's tasks and channels, shared by all its threads.
pub struct Tasks {
    core: Core,
    heap: Heap,
    version: u32,
    thunk: Option<Thunk>,
    stack_bytes: usize,
    /// The blocks failed tasks still counted when their threads stopped for good: what their
    /// unreturned calls held can't be released.
    stranded: AtomicU32,
}

impl Deref for Tasks {
    type Target = Core;

    fn deref(&self) -> &Core {
        &self.core
    }
}

impl Tasks {
    /// The tasks of a program whose root runs in `root`. `thunk` is the program's
    /// `goat_task_main` export, absent for a host that cannot start threads.
    pub fn new(root: &Instance, thunk: Option<Thunk>) -> Tasks {
        Tasks {
            core: Core::new(),
            heap: root.heap(),
            version: root.version(),
            thunk,
            stack_bytes: TASK_STACK_BYTES,
            stranded: AtomicU32::new(0),
        }
    }

    /// Prints each line a task finishes to stdout, as the root's adapter does.
    pub fn echoing(mut self) -> Tasks {
        self.core = self.core.echoing();
        self
    }

    /// Calls `hook` on the thread of a task nobody held when it traps, with the trap's message,
    /// for a host that must end the process or report the stop at once.
    pub fn on_stop(mut self, hook: impl Fn(&str) + Send + Sync + 'static) -> Tasks {
        self.core = self.core.on_stop(hook);
        self
    }

    /// Runs one thread at a time, in a fixed order, so the program's output and traps repeat.
    pub fn deterministic(mut self) -> Tasks {
        self.core = self.core.deterministic();
        self
    }

    pub fn deterministic_requested() -> bool {
        Core::deterministic_requested()
    }

    /// Lets at most `limit` threads (at least one) compute at once; the rest wait for a permit.
    pub fn thread_limit(mut self, limit: usize) -> Tasks {
        self.core = self.core.thread_limit(limit);
        self
    }

    pub fn threads_requested() -> Option<usize> {
        Core::threads_requested()
    }

    /// The heap blocks still allocated across the root's instance and every idle task's, once the
    /// program has settled.
    pub fn live_blocks(&self, root: &Instance) -> u32 {
        self.with_idle(|idle| {
            let all: Vec<&Instance> = std::iter::once(root).chain(idle.iter()).collect();
            Instance::live_across(&all)
        })
        .wrapping_add(self.stranded.load(Ordering::Relaxed))
    }

    /// One `goat.<name>` foreign call.
    pub fn call(
        self: &Arc<Self>,
        role: Role,
        name: &[u8],
        args: &[GoatValue],
    ) -> Result<Answer, Halt> {
        let words: Vec<u64> = args.iter().map(|value| value.a).collect();
        let reply = self.core.call(role, name, &words, |id, job, cell| {
            self.start(id, job, cell)
        })?;
        Ok(Answer::Value(match reply {
            Reply::Text(text) => return Ok(Answer::Text(text)),
            Reply::Unit => GoatValue::default(),
            Reply::Bool(on) => GoatValue {
                tag: VALUE_BOOL,
                a: u64::from(on),
                b: 0,
            },
            Reply::Handle(id) => GoatValue {
                tag: VALUE_FOREIGN,
                a: u64::from(id),
                b: 0,
            },
        }))
    }

    /// Starts task `id` on a thread of its own, running `job`, a closure the caller still holds.
    /// The thread waits for a permit under a thread budget, and for the baton under the
    /// deterministic scheduler, before it runs.
    fn start(self: &Arc<Self>, id: u32, job: usize, cell: usize) -> Result<(), Halt> {
        let (job, cell) = (self.heap.address(job), self.heap.address(cell));
        let Some(thunk) = self.thunk else {
            return Err(Halt::refused(
                "this host can't run a task on a thread yet".to_string(),
            ));
        };
        let reused = self.core.begin(id, cell)?;
        let mut instance = reused.unwrap_or_else(|| self.heap.instance(self.version));
        // The caller keeps its own reference through this call; the thread's is released when the
        // job returns.
        // SAFETY: `job` is a live closure the caller holds a reference to through this call.
        unsafe { goat_tasks::retain(job) };
        let mut adapter = Adapter::new(TaskHost, task_trap).with_tasks(TaskLink {
            shared: self.clone(),
            role: Role::Task(id),
        });
        if self.echoes() {
            adapter = adapter.echoing();
        }
        *adapter.instance.get_mut() = instance.as_ptr();
        let (before, after) = (self.clone(), self.clone());
        let started = spawn_with(
            self.stack_bytes,
            (instance, adapter),
            thunk,
            Handoff(job as *mut u8),
            move || {
                if before.enter_task(id).is_err() {
                    before.park_counted(Role::Task(id));
                }
            },
            move |mut finished: Finished<TaskHost>| match finished.adapter.failure.take() {
                Some(failure) => after.trapped(id, failure, Some(finished.instance)),
                None => after.finish(id, finished.instance),
            },
        );
        match started {
            Ok(_) => Ok(()),
            Err(error) => {
                self.unbegin(id);
                Err(Halt::refused(format!(
                    "the computer wouldn't start a task: {error}"
                )))
            }
        }
    }

    /// What a call that halted does to the thread that made it. The root traps; a task ends.
    /// Never returns for a task.
    pub fn halted(&self, role: Role, halt: Halt) -> Failure {
        Core::halted(role, halt).unwrap_or_else(|| self.park_counted(role))
    }
}

/// A task trapped: it ends here, for good. It has already left the running count, so
/// [`goat_tasks::Tasks::quiesce`] does not wait for it.
pub(crate) fn park_forever() -> ! {
    loop {
        std::thread::park();
    }
}

/// A trap in a task's thread. A contained one leaves the allocator between operations, so the
/// thread jumps out of the program, ends, and hands its instance on. Any other may not, and
/// there the thread stays for good.
unsafe extern "C" fn task_trap(ctx: Ctx, message: *const u8, len: u64) -> ! {
    // SAFETY: `ctx` is the adapter the task's thread passed to its export; a raw projection
    // avoids a reference beside the `&mut` the host call holds.
    let adapter = ctx.cast::<Adapter<TaskHost>>();
    let link = unsafe { &*std::ptr::addr_of!((*adapter).tasks) };
    // SAFETY: `start` points the adapter at the instance this thread runs on, which the thread
    // keeps alive, and nothing else touches it.
    let (raised, instance) = unsafe {
        let at = (*std::ptr::addr_of!((*adapter).instance)).load(Ordering::Relaxed);
        ((*adapter).stop, &*at)
    };
    let stop = match instance.stop {
        0 => raised,
        code => Stop::from_code(code),
    };
    let message = match len {
        0 => std::borrow::Cow::Borrowed(""),
        // SAFETY: the table's contract: `len` bytes at `message`.
        _ => String::from_utf8_lossy(unsafe { std::slice::from_raw_parts(message, len as usize) }),
    };
    if let Some(TaskLink {
        shared,
        role: Role::Task(id),
    }) = link
    {
        let failure = Failure {
            stop,
            message: message.into_owned(),
        };
        if stop.contained() && leave::CAN_LEAVE {
            // SAFETY: the adapter is this thread's alone, and `start` runs the program inside
            // `guarded`; `failure` has moved out and nothing here is left to drop.
            unsafe {
                std::ptr::addr_of_mut!((*adapter).failure).write(Some(failure));
                leave::leave()
            }
        }
        shared.stranded.fetch_add(instance.live, Ordering::Relaxed);
        shared.trapped(*id, failure, None);
    }
    park_forever()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tasks() -> Arc<Tasks> {
        let root = Instance::new(1 << 12);
        let tasks = Arc::new(Tasks::new(&root, None));
        tasks.enter_root();
        tasks
    }

    fn new_task(tasks: &Arc<Tasks>) -> u64 {
        tasks
            .call(Role::Root, b"task-new", &[])
            .map(|answer| match answer {
                Answer::Value(value) => value.a,
                Answer::Text(_) => panic!("a task is a handle"),
            })
            .expect("a task is made")
    }

    unsafe extern "C" fn never_runs(
        _: *const crate::abi::GoatHost,
        _: Ctx,
        _: *mut crate::abi::GoatInstance,
        _: *mut u8,
    ) -> *mut u8 {
        std::ptr::null_mut()
    }

    #[test]
    fn a_thread_the_system_refuses_is_the_programs_trap() {
        let root = Instance::new(1 << 12);
        let mut tasks = Tasks::new(&root, Some(never_runs));
        // No machine has this much address space, so the spawn itself fails.
        tasks.stack_bytes = 1 << 60;
        let tasks = Arc::new(tasks);
        let task = new_task(&tasks) as u32;
        match tasks.start(task, 64, 0) {
            Err(Halt::Trap(failure)) => assert!(
                failure
                    .message
                    .starts_with("the computer wouldn't start a task: "),
                "{failure:?}"
            ),
            _ => panic!("the spawn should be refused"),
        }
        assert_eq!(tasks.running(), 0);
    }

    #[test]
    fn a_host_without_threads_says_so() {
        let tasks = tasks();
        let task = new_task(&tasks);
        assert!(matches!(
            tasks.start(task as u32, 0, 0),
            Err(Halt::Trap(failure)) if failure.message.contains("on a thread")
        ));
    }
}
