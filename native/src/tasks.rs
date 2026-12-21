//! Tasks and channels on platform threads (ADR 0048). Generated code reaches this through
//! `goat.*` foreign calls: `spawn` starts an OS thread over the program's shared heap, and a
//! channel is a lock and a count the program's own queue is guarded by.
//!
//! One mutex, [`Tasks::world`], guards all of the state here, and one condition variable wakes
//! every waiter. Nothing blocks while it is held except the condition variable's own wait, and
//! no call into generated code happens under it. The only other lock is the heap's refill mutex
//! (`abi.rs`), which is taken for one comparison and one store and never while this one is waited
//! on, so there is no lock order to get wrong.
//!
//! A stuck program is found by counting. `live` threads can still make progress or wait; a
//! thread that finds nothing to do registers as `waiting`. Every change that could let a waiter
//! go (a message, a lock handed back, a task ending) bumps `version` and zeroes `waiting`, so a
//! registration always means "blocked, and nothing has changed since". When the last live thread
//! registers, no wakeup is coming and the program is stuck.
//!
//! The deterministic scheduler ([`Tasks::deterministic`], `GOAT_DETERMINISTIC=1`) runs one thread
//! at a time. A baton names the thread that may run; it moves to the next live thread in spawn
//! order (the root first) only when the holder waits, polls with `try_receive`, or ends, so a
//! program's output and traps repeat run for run. A new task starts when the baton first reaches
//! it, and `spawn` itself never hands the baton over.
//!
//! A thread budget ([`Tasks::thread_limit`], `GOAT_THREADS=n`) lets at most `n` threads compute at
//! once. A thread holds one of `n` permits while it runs and gives it up while it waits, so a
//! program whose tasks wait on each other never needs more threads than it has permits for. A
//! thread that polls hands its permit to the longest waiter, so a poller cannot starve a task.

use crate::abi::{Ctx, GoatValue, Heap, Instance, VALUE_BOOL, VALUE_FOREIGN};
use crate::adapter::Adapter;
use crate::thread::{Finished, Handoff, Thunk, spawn_with};
use goat_abi::layout::{IMMORTAL, RC};
use goat_abi::tasks::{MAX_TASKS, TOO_MANY_TASKS, WAITING_FOR_A_MESSAGE};
use goat_abi::{Boundary, Host, HostValue};
use std::collections::VecDeque;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};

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
        Err(format!(
            "a task can compute and print, but it can't use {module}.{name}"
        ))
    }
}

/// Which thread of the program is calling.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    Root,
    Task(u32),
}

/// Why a call into the tasks did not return a value.
pub enum Halt {
    /// Every live thread waits: the root reports it, a task ends.
    Stuck,
    /// A task nobody held trapped, or the root did: the program is over.
    Stopped(String),
    /// A trap raised in the caller: a spawn past the limit, or a task's trap re-raised in the
    /// thread that received from it.
    Trap(String),
}

/// What an adapter holds to reach the program's tasks.
pub struct TaskLink {
    pub shared: Arc<Tasks>,
    pub role: Role,
}

struct Slab<T> {
    items: Vec<Option<T>>,
    free: Vec<u32>,
}

impl<T> Slab<T> {
    fn new() -> Slab<T> {
        Slab {
            items: Vec::new(),
            free: Vec::new(),
        }
    }

    fn insert(&mut self, item: T) -> u32 {
        match self.free.pop() {
            Some(at) => {
                self.items[at as usize] = Some(item);
                at
            }
            None => {
                self.items.push(Some(item));
                self.items.len() as u32 - 1
            }
        }
    }

    fn get(&mut self, at: u32) -> Option<&mut T> {
        self.items.get_mut(at as usize)?.as_mut()
    }

    fn remove(&mut self, at: u32) {
        if let Some(slot) = self.items.get_mut(at as usize)
            && slot.take().is_some()
        {
            self.free.push(at);
        }
    }
}

struct Channel {
    /// The most messages it holds, or negative for no limit.
    limit: i64,
    len: i64,
    /// Whether a thread is changing the queue between `send`, `receive` or `poll` and `done`.
    held: bool,
}

struct Task {
    done: bool,
    /// What the task trapped with, when someone held its handle to hear it.
    trapped: Option<String>,
    /// A receive has raised `trapped` again, so it is no longer the program's to report.
    heard: bool,
    /// The handle went away before the task ended.
    dropped: bool,
    /// The address of the cell the handle's closures share, whose count says whether any hold it.
    cell: usize,
}

/// Which thread may run, in the deterministic scheduler.
struct Turns {
    holder: Option<Role>,
    /// The live threads in spawn order, the root first.
    order: Vec<Role>,
}

impl Turns {
    fn position(&self, role: Role) -> Option<usize> {
        self.order.iter().position(|&r| r == role)
    }

    /// Hands the baton from `role` to the next live thread, wrapping round.
    fn pass(&mut self, role: Role) {
        if let Some(at) = self.position(role) {
            self.holder = self.order.get((at + 1) % self.order.len()).copied();
        }
    }

    /// `role` ends; the baton goes to the thread after it if `role` held it.
    fn leave(&mut self, role: Role) {
        let Some(at) = self.position(role) else {
            return;
        };
        let held = self.holder == Some(role);
        self.order.remove(at);
        if held {
            self.holder = if self.order.is_empty() {
                None
            } else {
                Some(self.order[at % self.order.len()])
            };
        }
    }
}

/// Who may compute, under a thread budget.
struct Permits {
    limit: usize,
    holders: Vec<Role>,
    /// The threads waiting for a permit, longest first.
    queue: VecDeque<Role>,
}

struct World {
    /// The baton, when the program runs deterministically.
    turns: Option<Turns>,
    /// The thread budget, when the program runs with one.
    permits: Option<Permits>,
    /// The threads that can still make progress or are waiting: the root, until it ends, and
    /// every task that has started and not ended.
    live: usize,
    waiting: usize,
    version: u64,
    stuck: bool,
    stopped: Option<String>,
    channels: Slab<Channel>,
    tasks: Slab<Task>,
    running: usize,
    /// How many of the running tasks have parked for good, because the program stopped or got
    /// stuck. A parked thread never runs the program's code again.
    parked: usize,
    /// The instances of finished tasks, ready for the next one: their free lists keep the blocks
    /// other threads released into them.
    idle: Vec<Instance>,
    /// Each running task's thread, for the watchdog to park.
    threads: Vec<(u32, libc::pthread_t)>,
}

type StopHook = Box<dyn Fn(&str) + Send + Sync>;

/// The state of a program's tasks and channels, shared by all its threads.
pub struct Tasks {
    world: Mutex<World>,
    wake: Condvar,
    heap: Heap,
    version: u32,
    thunk: Option<Thunk>,
    echo: bool,
    lines: Mutex<Vec<String>>,
    on_stop: Option<StopHook>,
}

/// Whether a wait can proceed.
enum Poll<T> {
    Ready(T),
    /// The thing waited for has not happened, and nothing running will make it.
    Blocked,
    /// A thread that is running holds it, and will let go.
    Busy,
}

impl Tasks {
    /// The tasks of a program whose root runs in `root`. `thunk` is the program's
    /// `goat_task_main` export, absent for a host that cannot start threads.
    pub fn new(root: &Instance, thunk: Option<Thunk>) -> Tasks {
        Tasks {
            world: Mutex::new(World {
                turns: None,
                permits: None,
                live: 0,
                waiting: 0,
                version: 0,
                stuck: false,
                stopped: None,
                channels: Slab::new(),
                tasks: Slab::new(),
                running: 0,
                parked: 0,
                idle: Vec::new(),
                threads: Vec::new(),
            }),
            wake: Condvar::new(),
            heap: root.heap(),
            version: root.version(),
            thunk,
            echo: false,
            lines: Mutex::new(Vec::new()),
            on_stop: None,
        }
    }

    /// Prints each line a task finishes to stdout, as the root's adapter does.
    pub fn echoing(mut self) -> Tasks {
        self.echo = true;
        self
    }

    /// Calls `hook` on the thread of a task nobody held when it traps, with the trap's message,
    /// for a host that must end the process or report the stop at once.
    pub fn on_stop(mut self, hook: impl Fn(&str) + Send + Sync + 'static) -> Tasks {
        self.on_stop = Some(Box::new(hook));
        self
    }

    /// Runs one thread at a time, in a fixed order, so the program's output and traps repeat.
    pub fn deterministic(self) -> Tasks {
        self.lock().turns = Some(Turns {
            holder: None,
            order: Vec::new(),
        });
        self
    }

    /// Lets at most `limit` threads (at least one) compute at once; the rest wait for a permit.
    pub fn thread_limit(self, limit: usize) -> Tasks {
        self.lock().permits = Some(Permits {
            limit: limit.max(1),
            holders: Vec::new(),
            queue: VecDeque::new(),
        });
        self
    }

    /// The budget `GOAT_THREADS` asks for: a whole number above zero. Anything else leaves the
    /// threads unlimited.
    pub fn threads_requested() -> Option<usize> {
        std::env::var("GOAT_THREADS")
            .ok()?
            .parse()
            .ok()
            .filter(|&limit| limit > 0)
    }

    /// Whether `GOAT_DETERMINISTIC` asks for the deterministic scheduler: set to anything but
    /// empty or `0`.
    pub fn deterministic_requested() -> bool {
        std::env::var_os("GOAT_DETERMINISTIC")
            .is_some_and(|value| !value.is_empty() && value != "0")
    }

    pub(crate) fn echoes(&self) -> bool {
        self.echo
    }

    fn lock(&self) -> MutexGuard<'_, World> {
        // Every section leaves the counts consistent before it can panic, so a poisoned lock
        // still guards a usable world.
        self.world.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Records a finished line from any thread, in the order they finish.
    pub(crate) fn push_line(&self, line: String) {
        self.lines
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(line);
    }

    /// The lines printed since the last call.
    pub fn take_lines(&self) -> Vec<String> {
        std::mem::take(&mut *self.lines.lock().unwrap_or_else(PoisonError::into_inner))
    }

    /// Takes a permit for `role`, waiting its turn in the queue, when there is a thread budget.
    /// Once the program is over no permit is handed out: the waiter leaves the queue and parks.
    fn acquire<'a>(
        &'a self,
        mut world: MutexGuard<'a, World>,
        role: Role,
    ) -> Result<MutexGuard<'a, World>, Halt> {
        match &mut world.permits {
            Some(permits) if !permits.holders.contains(&role) => permits.queue.push_back(role),
            _ => return Ok(world),
        }
        loop {
            let over = match &world.stopped {
                Some(message) => Some(Halt::Stopped(message.clone())),
                None if world.stuck => Some(Halt::Stuck),
                None => None,
            };
            if let Some(halt) = over {
                if let Some(permits) = &mut world.permits {
                    permits.queue.retain(|&queued| queued != role);
                }
                self.wake.notify_all();
                return Err(halt);
            }
            if let Some(permits) = &mut world.permits
                && permits.queue.front() == Some(&role)
                && permits.holders.len() < permits.limit
            {
                permits.queue.pop_front();
                permits.holders.push(role);
                // The next in line may fit as well.
                self.wake.notify_all();
                return Ok(world);
            }
            world = self
                .wake
                .wait(world)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// Gives up `role`'s permit, if it holds one.
    fn release_permit(&self, world: &mut World, role: Role) {
        if let Some(permits) = &mut world.permits
            && let Some(at) = permits.holders.iter().position(|&held| held == role)
        {
            permits.holders.swap_remove(at);
            self.wake.notify_all();
        }
    }

    /// Something a waiter might be waiting for happened.
    fn changed(&self, world: &mut World) {
        world.version += 1;
        world.waiting = 0;
        self.wake.notify_all();
    }

    /// The root starts running.
    pub fn enter_root(&self) {
        let mut world = self.lock();
        world.live += 1;
        if let Some(turns) = &mut world.turns {
            turns.order.push(Role::Root);
            turns.holder = Some(Role::Root);
        }
        if let Some(permits) = &mut world.permits {
            permits.holders.push(Role::Root);
        }
    }

    /// The root has finished: what is left is tasks, which may be waiting on each other.
    pub fn leave_root(&self) {
        let mut world = self.lock();
        world.live = world.live.saturating_sub(1);
        if let Some(turns) = &mut world.turns {
            turns.leave(Role::Root);
        }
        self.release_permit(&mut world, Role::Root);
        self.changed(&mut world);
    }

    /// The root trapped: every other thread stops at its next wait.
    pub fn abandon(&self, message: &str) {
        let mut world = self.lock();
        world.stopped.get_or_insert_with(|| message.to_string());
        self.release_permit(&mut world, Role::Root);
        self.changed(&mut world);
    }

    /// Waits until the tasks the root left behind have ended, or are stuck on each other, and
    /// returns what stopped the program, if a task nobody held trapped.
    pub fn settle(&self) -> Option<String> {
        let mut world = self.lock();
        while world.live > 0 && !world.stuck && world.stopped.is_none() {
            world = self
                .wake
                .wait(world)
                .unwrap_or_else(PoisonError::into_inner);
        }
        world.stopped.clone()
    }

    /// What stopped the program, if a task nobody held trapped.
    pub fn stopped(&self) -> Option<String> {
        self.lock().stopped.clone()
    }

    /// How many tasks have started and not ended.
    pub fn running(&self) -> usize {
        self.lock().running
    }

    /// Waits until every task still running has parked, so none is executing the program's code.
    /// A host that unloads the program's library must call this first once the program has
    /// stopped (the root trapped, or the tasks got stuck): a thread still between two waits
    /// would otherwise run on into unmapped code. It waits only for the running threads to
    /// reach their next wait or host call, where they park.
    pub fn quiesce(&self) {
        let mut world = self.lock();
        while world.parked < world.running {
            world = self
                .wake
                .wait(world)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// The heap blocks still allocated across the root's instance and every idle task's, once the
    /// program has settled.
    pub fn live_blocks(&self, root: &Instance) -> u32 {
        let world = self.lock();
        let all: Vec<&Instance> = std::iter::once(root).chain(world.idle.iter()).collect();
        Instance::live_across(&all)
    }

    /// Parks every task's thread for good, wherever it is: the watchdog's answer to a program
    /// that outlived its budget (ADR 0021).
    pub fn park_all(&self) {
        let world = self.lock();
        for &(_, thread) in &world.threads {
            crate::session::park(thread);
        }
    }

    /// Blocks until `poll` says ready, counting the caller as waiting while it is blocked.
    fn wait_for<T>(
        &self,
        role: Role,
        mut poll: impl FnMut(&mut World) -> Result<Poll<T>, Halt>,
    ) -> Result<T, Halt> {
        let mut world = self.lock();
        let mut registered = None;
        let mut released = false;
        let unregister = |world: &mut World, at: Option<u64>| {
            if at == Some(world.version) {
                world.waiting -= 1;
            }
        };
        loop {
            if let Some(message) = world.stopped.clone() {
                unregister(&mut world, registered);
                return Err(Halt::Stopped(message));
            }
            if world.stuck {
                unregister(&mut world, registered);
                return Err(Halt::Stuck);
            }
            let my_turn = world
                .turns
                .as_ref()
                .is_none_or(|turns| turns.holder == Some(role));
            if my_turn {
                match poll(&mut world)? {
                    Poll::Ready(value) => {
                        unregister(&mut world, registered);
                        if released {
                            drop(self.acquire(world, role)?);
                        }
                        return Ok(value);
                    }
                    Poll::Busy => {}
                    Poll::Blocked if registered == Some(world.version) => {}
                    Poll::Blocked => {
                        world.waiting += 1;
                        registered = Some(world.version);
                        if world.waiting >= world.live {
                            world.stuck = true;
                            self.wake.notify_all();
                            return Err(Halt::Stuck);
                        }
                    }
                }
                if let Some(turns) = &mut world.turns {
                    turns.pass(role);
                    self.wake.notify_all();
                }
            }
            if !released {
                self.release_permit(&mut world, role);
                released = true;
            }
            world = self
                .wake
                .wait(world)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// A new task's thread starts: it waits for a permit, then for the baton.
    fn begin(&self, role: Role) -> Result<(), Halt> {
        drop(self.acquire(self.lock(), role)?);
        self.await_turn(role)
    }

    /// Waits until the baton is `role`'s, or the program is over. Without the deterministic
    /// scheduler every thread may always run.
    fn await_turn(&self, role: Role) -> Result<(), Halt> {
        let mut world = self.lock();
        loop {
            if let Some(message) = world.stopped.clone() {
                return Err(Halt::Stopped(message));
            }
            if world.stuck {
                return Err(Halt::Stuck);
            }
            if world.turns.as_ref().is_none_or(|t| t.holder == Some(role)) {
                return Ok(());
            }
            world = self
                .wake
                .wait(world)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// Hands the baton to the next thread and waits for it to come back: how a thread that only
    /// polls lets the others run.
    fn yield_turn(&self, role: Role) -> Result<(), Halt> {
        {
            let mut world = self.lock();
            let Some(turns) = &mut world.turns else {
                // Giving the permit up and queueing for it again lets whoever waited longest run.
                self.release_permit(&mut world, role);
                drop(self.acquire(world, role)?);
                return Ok(());
            };
            turns.pass(role);
            self.wake.notify_all();
        }
        self.await_turn(role)
    }

    /// One `goat.<name>` foreign call.
    pub fn call(
        self: &Arc<Self>,
        role: Role,
        name: &[u8],
        args: &[GoatValue],
    ) -> Result<GoatValue, Halt> {
        let word = |i: usize| args.get(i).map_or(0, |value| value.a);
        let handle = word(0) as u32;
        let gone = || Halt::Trap("this channel or task is gone".to_string());
        let unit = GoatValue::default();
        let flag = |on: bool| GoatValue {
            tag: VALUE_BOOL,
            a: u64::from(on),
            b: 0,
        };
        match name {
            b"channel-new" => {
                let id = self.lock().channels.insert(Channel {
                    limit: word(0) as i64,
                    len: 0,
                    held: false,
                });
                Ok(foreign(id))
            }
            b"channel-send" => self
                .hold(role, handle, |c| c.limit < 0 || c.len < c.limit)
                .map(|()| unit),
            b"channel-receive" => self.hold(role, handle, |c| c.len > 0).map(|()| unit),
            b"channel-poll" => {
                self.yield_turn(role)?;
                self.wait_for(role, |world| {
                    let channel = world.channels.get(handle).ok_or_else(gone)?;
                    if channel.held {
                        return Ok(Poll::Busy);
                    }
                    channel.held = true;
                    Ok(Poll::Ready(channel.len > 0))
                })
                .map(flag)
            }
            b"channel-done" => {
                let mut world = self.lock();
                let channel = world.channels.get(handle).ok_or_else(gone)?;
                channel.len += word(1) as i64;
                channel.held = false;
                self.changed(&mut world);
                Ok(unit)
            }
            b"channel-drop" => {
                self.lock().channels.remove(handle);
                Ok(unit)
            }
            b"task-new" => {
                let id = self.lock().tasks.insert(Task {
                    done: false,
                    trapped: None,
                    heard: false,
                    dropped: false,
                    cell: 0,
                });
                Ok(foreign(id))
            }
            b"task-start" => self
                .start(handle, word(1) as usize, word(2) as usize)
                .map(|()| unit),
            b"task-wait" => {
                let trapped = self.wait_for(role, |world| {
                    let task = world.tasks.get(handle).ok_or_else(gone)?;
                    Ok(if task.done {
                        task.heard = true;
                        Poll::Ready(task.trapped.clone())
                    } else {
                        Poll::Blocked
                    })
                })?;
                trapped.map_or(Ok(unit), |message| Err(Halt::Trap(message)))
            }
            b"task-ready" => {
                self.yield_turn(role)?;
                let mut world = self.lock();
                let task = world.tasks.get(handle).ok_or_else(gone)?;
                if task.done && task.trapped.is_some() {
                    task.heard = true;
                    return Err(Halt::Trap(task.trapped.clone().unwrap_or_default()));
                }
                Ok(flag(task.done))
            }
            b"task-drop" => {
                let mut world = self.lock();
                let Some(task) = world.tasks.get(handle) else {
                    return Ok(unit);
                };
                if !task.done {
                    task.dropped = true;
                    return Ok(unit);
                }
                // The last holder let go of a handle whose task trapped and was never received
                // from: nobody can hear it now, so it stops the program.
                let unheard = task.trapped.clone().filter(|_| !task.heard);
                world.tasks.remove(handle);
                if let Some(message) = unheard {
                    world.stopped.get_or_insert(message);
                    self.changed(&mut world);
                }
                Ok(unit)
            }
            other => Err(Halt::Trap(format!(
                "this program asked the runtime for goat.{}, which it does not have",
                String::from_utf8_lossy(other)
            ))),
        }
    }

    /// Waits until channel `id` is free and `ready`, then takes its lock.
    fn hold(&self, role: Role, id: u32, ready: impl Fn(&Channel) -> bool) -> Result<(), Halt> {
        self.wait_for(role, |world| {
            let channel = world
                .channels
                .get(id)
                .ok_or_else(|| Halt::Trap("this channel or task is gone".to_string()))?;
            Ok(if channel.held {
                Poll::Busy
            } else if ready(channel) {
                channel.held = true;
                Poll::Ready(())
            } else {
                Poll::Blocked
            })
        })
    }

    /// Starts task `id` on a thread of its own, running `job`, a closure the caller still holds.
    /// Under the deterministic scheduler the thread waits for the baton before it runs.
    fn start(self: &Arc<Self>, id: u32, job: usize, cell: usize) -> Result<(), Halt> {
        let (job, cell) = (self.heap.address(job), self.heap.address(cell));
        let Some(thunk) = self.thunk else {
            return Err(Halt::Trap(
                "this host can't run a task on a thread yet".to_string(),
            ));
        };
        let reused = {
            let mut world = self.lock();
            if let Some(message) = &world.stopped {
                return Err(Halt::Stopped(message.clone()));
            }
            if world.running >= MAX_TASKS {
                return Err(Halt::Trap(TOO_MANY_TASKS.to_string()));
            }
            world.running += 1;
            world.live += 1;
            if let Some(turns) = &mut world.turns {
                turns.order.push(Role::Task(id));
            }
            if let Some(task) = world.tasks.get(id) {
                task.cell = cell;
            }
            world.idle.pop()
        };
        let instance = reused.unwrap_or_else(|| self.heap.instance(self.version));
        // The caller keeps its own reference through this call; the thread's is released when the
        // job returns.
        retain(job);
        let mut adapter = Adapter::new(TaskHost, task_trap).with_tasks(TaskLink {
            shared: self.clone(),
            role: Role::Task(id),
        });
        if self.echo {
            adapter = adapter.echoing();
        }
        let (before, after) = (self.clone(), self.clone());
        let started = spawn_with(
            TASK_STACK_BYTES,
            (instance, adapter),
            thunk,
            Handoff(job as *mut u8),
            move || {
                if before.begin(Role::Task(id)).is_err() {
                    before.park_counted(Role::Task(id));
                }
            },
            move |finished| after.finish(id, finished),
        );
        match started {
            Ok(thread) => {
                use std::os::unix::thread::JoinHandleExt;
                let mut world = self.lock();
                let still_running = world.tasks.get(id).is_some_and(|task| !task.done);
                if still_running {
                    world.threads.push((id, thread.as_pthread_t()));
                }
                Ok(())
            }
            Err(error) => {
                let mut world = self.lock();
                world.running -= 1;
                world.live -= 1;
                if let Some(turns) = &mut world.turns {
                    turns.leave(Role::Task(id));
                }
                Err(Halt::Trap(format!(
                    "the computer wouldn't start a task: {error}"
                )))
            }
        }
    }

    /// A task's thunk returned.
    fn finish(&self, id: u32, finished: Finished<TaskHost>) {
        let mut world = self.lock();
        world.running -= 1;
        world.live -= 1;
        world.threads.retain(|&(task, _)| task != id);
        if let Some(turns) = &mut world.turns {
            turns.leave(Role::Task(id));
        }
        self.release_permit(&mut world, Role::Task(id));
        match world.tasks.get(id) {
            Some(task) if task.dropped => world.tasks.remove(id),
            Some(task) => task.done = true,
            None => {}
        }
        world.idle.push(finished.instance);
        self.changed(&mut world);
    }

    /// A task trapped. Its job's reference to the cell is released here, since the thread will
    /// not run again; if that was the last reference nobody holds the handle, so nothing could
    /// ever report the trap and it stops the program. Otherwise the trap waits in the task for
    /// whoever receives, and stops the program if the last holder lets go without receiving.
    fn trapped(&self, id: u32, message: &str) {
        let hook = {
            let mut world = self.lock();
            world.running -= 1;
            world.live -= 1;
            world.threads.retain(|&(task, _)| task != id);
            if let Some(turns) = &mut world.turns {
                turns.leave(Role::Task(id));
            }
            self.release_permit(&mut world, Role::Task(id));
            let held = world
                .tasks
                .get(id)
                .is_some_and(|task| task.cell != 0 && release(task.cell) > 1);
            if let Some(task) = world.tasks.get(id) {
                task.done = true;
                if held {
                    task.trapped = Some(message.to_string());
                }
            }
            let stops = !held && world.stopped.is_none();
            if stops {
                world.stopped = Some(message.to_string());
            }
            self.changed(&mut world);
            stops
        };
        if hook && let Some(on_stop) = &self.on_stop {
            on_stop(message);
        }
    }

    /// A running task found itself stuck or the program over: it gives up any permit, counts
    /// itself parked, which [`Tasks::quiesce`] waits for, and ends here for good.
    fn park_counted(&self, role: Role) -> ! {
        let mut world = self.lock();
        world.parked += 1;
        self.release_permit(&mut world, role);
        self.wake.notify_all();
        drop(world);
        Tasks::park_forever()
    }

    /// Ends this thread for good.
    fn park_forever() -> ! {
        loop {
            std::thread::park();
        }
    }

    /// What a call that halted does to the thread that made it. The root traps; a task ends.
    /// Never returns for a task.
    pub fn halted(&self, role: Role, halt: Halt) -> String {
        match (role, halt) {
            (_, Halt::Trap(message)) => message,
            (Role::Root, Halt::Stuck) => WAITING_FOR_A_MESSAGE.to_string(),
            (Role::Root, Halt::Stopped(message)) => message,
            (role @ Role::Task(_), Halt::Stuck | Halt::Stopped(_)) => self.park_counted(role),
        }
    }
}

fn foreign(id: u32) -> GoatValue {
    GoatValue {
        tag: VALUE_FOREIGN,
        a: u64::from(id),
        b: 0,
    }
}

/// Gives up one reference to the heap object at `address` and returns how many there were
/// before. The caller never touches the object again through that reference.
fn release(address: usize) -> u32 {
    // SAFETY: `address` is a live heap object: the cell a task's job still holds a reference to.
    unsafe { &*(address as *const AtomicU32) }.fetch_sub(1, Ordering::AcqRel)
}

/// A new reference to the heap object at `address`, counted as generated code counts: a
/// `monotonic` increment, which is enough because the caller holds a reference through the call.
fn retain(address: usize) {
    // SAFETY: `address` is a live heap object the caller holds a reference to.
    let count = unsafe { &*(address as *const AtomicU32).byte_add(RC as usize) };
    if count.load(Ordering::Relaxed) != IMMORTAL {
        count.fetch_add(1, Ordering::Relaxed);
    }
}

/// A trap in a task's thread: report it to the tasks, then end this thread for good, since
/// generated code cannot be returned into.
unsafe extern "C" fn task_trap(ctx: Ctx, message: *const u8, len: u64) -> ! {
    // SAFETY: `ctx` is the adapter the task's thread passed to its export; a raw projection
    // avoids a reference beside the `&mut` the host call holds.
    let link = unsafe { &*std::ptr::addr_of!((*ctx.cast::<Adapter<TaskHost>>()).tasks) };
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
        shared.trapped(*id, &message);
    }
    Tasks::park_forever()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::VALUE_UNIT;

    fn tasks() -> Arc<Tasks> {
        let root = Instance::new(1 << 12);
        let tasks = Arc::new(Tasks::new(&root, None));
        tasks.enter_root();
        tasks
    }

    fn value(a: u64) -> GoatValue {
        GoatValue {
            tag: VALUE_UNIT,
            a,
            b: 0,
        }
    }

    fn call(tasks: &Arc<Tasks>, name: &str, args: &[u64]) -> Result<GoatValue, Halt> {
        let args: Vec<GoatValue> = args.iter().map(|&a| value(a)).collect();
        tasks.call(Role::Root, name.as_bytes(), &args)
    }

    fn new_channel(tasks: &Arc<Tasks>, limit: i64) -> u64 {
        match call(tasks, "channel-new", &[limit as u64]) {
            Ok(handle) => handle.a,
            Err(_) => panic!("a channel is made"),
        }
    }

    #[test]
    fn the_baton_goes_round_the_live_threads_in_order_and_skips_one_that_ends() {
        let mut turns = Turns {
            holder: Some(Role::Root),
            order: vec![Role::Root, Role::Task(1), Role::Task(2)],
        };
        turns.pass(Role::Root);
        assert_eq!(turns.holder, Some(Role::Task(1)));
        turns.pass(Role::Task(1));
        turns.pass(Role::Task(2));
        assert_eq!(turns.holder, Some(Role::Root));
        turns.pass(Role::Root);
        turns.leave(Role::Task(1));
        assert_eq!(turns.holder, Some(Role::Task(2)));
        turns.leave(Role::Task(2));
        assert_eq!(turns.holder, Some(Role::Root));
        turns.leave(Role::Root);
        assert_eq!(turns.holder, None);
    }

    #[test]
    fn a_thread_that_is_not_the_holder_ending_leaves_the_baton_where_it_is() {
        let mut turns = Turns {
            holder: Some(Role::Root),
            order: vec![Role::Root, Role::Task(1)],
        };
        turns.leave(Role::Task(1));
        assert_eq!(turns.holder, Some(Role::Root));
    }

    #[test]
    fn a_receive_nobody_can_answer_is_stuck() {
        let tasks = tasks();
        let channel = new_channel(&tasks, -1);
        assert!(matches!(
            call(&tasks, "channel-receive", &[channel]),
            Err(Halt::Stuck)
        ));
    }

    #[test]
    fn a_send_on_a_full_channel_nobody_reads_is_stuck() {
        let tasks = tasks();
        let channel = new_channel(&tasks, 1);
        assert!(call(&tasks, "channel-send", &[channel]).is_ok());
        assert!(call(&tasks, "channel-done", &[channel, 1]).is_ok());
        assert!(matches!(
            call(&tasks, "channel-send", &[channel]),
            Err(Halt::Stuck)
        ));
    }

    #[test]
    fn a_message_sent_by_another_thread_wakes_a_receive() {
        let tasks = tasks();
        tasks.lock().live += 1;
        let channel = new_channel(&tasks, -1);
        let sender = {
            let tasks = tasks.clone();
            std::thread::spawn(move || {
                call(&tasks, "channel-send", &[channel]).ok().unwrap();
                call(&tasks, "channel-done", &[channel, 1]).ok().unwrap();
            })
        };
        assert!(call(&tasks, "channel-receive", &[channel]).is_ok());
        assert!(call(&tasks, "channel-done", &[channel, (-1i64) as u64]).is_ok());
        sender.join().unwrap();
    }

    #[test]
    fn a_trap_in_an_unheld_task_stops_the_program_and_a_held_one_waits_for_its_receiver() {
        let tasks = tasks();
        for (held, stops) in [(false, true), (true, false)] {
            let tasks = if stops { tasks.clone() } else { self::tasks() };
            let cell = AtomicU32::new(if held { 2 } else { 1 });
            let task = call(&tasks, "task-new", &[]).ok().unwrap().a as u32;
            tasks.lock().tasks.get(task).unwrap().cell = cell.as_ptr() as usize;
            tasks.lock().running += 1;
            tasks.lock().live += 1;
            tasks.trapped(task, "boom");
            assert_eq!(tasks.stopped().is_some(), stops);
            if held {
                match call(&tasks, "task-wait", &[u64::from(task)]) {
                    Err(Halt::Trap(message)) => assert_eq!(message, "boom"),
                    _ => panic!("the receiver hears the trap"),
                }
            }
        }
    }

    #[test]
    fn a_thread_budget_holds_a_waiter_back_until_a_permit_is_given_up() {
        let root = Instance::new(1 << 12);
        let tasks = Arc::new(Tasks::new(&root, None).thread_limit(1));
        tasks.enter_root();
        let (started, running) = std::sync::mpsc::channel();
        let waiter = {
            let tasks = tasks.clone();
            std::thread::spawn(move || {
                drop(tasks.acquire(tasks.lock(), Role::Task(1)).ok().unwrap());
                started.send(()).unwrap();
            })
        };
        assert!(running.try_recv().is_err());
        tasks.release_permit(&mut tasks.lock(), Role::Root);
        running.recv().unwrap();
        waiter.join().unwrap();
        let world = tasks.lock();
        let permits = world.permits.as_ref().unwrap();
        assert_eq!(permits.holders, [Role::Task(1)]);
        assert!(permits.queue.is_empty());
    }

    #[test]
    fn a_waiting_thread_gives_up_its_permit_and_takes_one_back_when_it_is_answered() {
        let root = Instance::new(1 << 12);
        let tasks = Arc::new(Tasks::new(&root, None).thread_limit(1));
        tasks.enter_root();
        tasks.lock().live += 1;
        let channel = new_channel(&tasks, -1);
        let sender = {
            let tasks = tasks.clone();
            std::thread::spawn(move || {
                drop(tasks.acquire(tasks.lock(), Role::Task(1)).ok().unwrap());
                call(&tasks, "channel-send", &[channel]).ok().unwrap();
                call(&tasks, "channel-done", &[channel, 1]).ok().unwrap();
                tasks.release_permit(&mut tasks.lock(), Role::Task(1));
            })
        };
        assert!(call(&tasks, "channel-receive", &[channel]).is_ok());
        sender.join().unwrap();
        let world = tasks.lock();
        let permits = world.permits.as_ref().unwrap();
        assert_eq!(permits.holders, [Role::Root]);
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
    fn a_task_past_the_limit_is_a_resource_trap() {
        let root = Instance::new(1 << 12);
        let tasks = Arc::new(Tasks::new(&root, Some(never_runs)));
        tasks.lock().running = MAX_TASKS;
        let task = call(&tasks, "task-new", &[]).ok().unwrap().a;
        match tasks.start(task as u32, 0, 0) {
            Err(Halt::Trap(message)) => assert_eq!(message, TOO_MANY_TASKS),
            _ => panic!("the 257th task traps"),
        }
    }

    #[test]
    fn a_host_without_threads_says_so() {
        let tasks = tasks();
        let task = call(&tasks, "task-new", &[]).ok().unwrap().a;
        assert!(matches!(
            tasks.start(task as u32, 0, 0),
            Err(Halt::Trap(message)) if message.contains("on a thread")
        ));
    }

    #[test]
    fn a_receive_from_a_task_that_trapped_raises_the_trap_for_try_receive_too() {
        let tasks = tasks();
        let task = call(&tasks, "task-new", &[]).ok().unwrap().a as u32;
        let cell = AtomicU32::new(2);
        tasks.lock().tasks.get(task).unwrap().cell = cell.as_ptr() as usize;
        tasks.lock().running += 1;
        tasks.lock().live += 1;
        tasks.trapped(task, "boom");
        assert!(matches!(
            call(&tasks, "task-ready", &[u64::from(task)]),
            Err(Halt::Trap(message)) if message == "boom"
        ));
        // Heard, so letting go of the handle does not stop the program.
        call(&tasks, "task-drop", &[u64::from(task)]).ok().unwrap();
        assert_eq!(tasks.stopped(), None);
    }

    #[test]
    fn letting_go_of_a_trapped_handle_unheard_stops_the_program() {
        let tasks = tasks();
        let task = call(&tasks, "task-new", &[]).ok().unwrap().a as u32;
        let cell = AtomicU32::new(2);
        tasks.lock().tasks.get(task).unwrap().cell = cell.as_ptr() as usize;
        tasks.lock().running += 1;
        tasks.lock().live += 1;
        tasks.trapped(task, "boom");
        assert_eq!(tasks.stopped(), None, "someone still holds the handle");
        call(&tasks, "task-drop", &[u64::from(task)]).ok().unwrap();
        assert_eq!(tasks.stopped().as_deref(), Some("boom"));
    }

    #[test]
    fn the_watchdog_parks_a_running_tasks_thread() {
        use std::sync::atomic::AtomicBool;
        let tasks = tasks();
        let (ticks, up) = (
            Arc::new(AtomicU32::new(0)),
            Arc::new(AtomicBool::new(false)),
        );
        let (counter, flag) = (ticks.clone(), up.clone());
        // Never joined: the thread is parked for good, as a stuck task's is.
        let worker = std::thread::spawn(move || {
            flag.store(true, Ordering::Release);
            loop {
                counter.fetch_add(1, Ordering::Relaxed);
                std::thread::yield_now();
            }
        });
        while !up.load(Ordering::Acquire) {
            std::thread::yield_now();
        }
        {
            use std::os::unix::thread::JoinHandleExt;
            tasks.lock().threads.push((0, worker.as_pthread_t()));
        }
        tasks.park_all();
        let mut last = u32::MAX;
        for _ in 0..10_000 {
            let now = ticks.load(Ordering::Relaxed);
            if now == last {
                return;
            }
            last = now;
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        panic!("the thread kept running after the watchdog parked it");
    }

    #[test]
    fn a_stopped_program_hands_out_no_permits_and_its_waiters_park() {
        let root = Instance::new(1 << 12);
        let tasks = Arc::new(Tasks::new(&root, None).thread_limit(1));
        tasks.enter_root();
        tasks.lock().running = 2;
        let waiters: Vec<_> = [1, 2]
            .map(|id| {
                let tasks = tasks.clone();
                // Never joined: a parked thread ends here for good.
                std::thread::spawn(move || {
                    if tasks.begin(Role::Task(id)).is_err() {
                        tasks.park_counted(Role::Task(id));
                    }
                })
            })
            .into();
        while tasks.lock().permits.as_ref().unwrap().queue.len() < 2 {
            std::thread::yield_now();
        }
        tasks.abandon("the root trapped");
        tasks.quiesce();
        let world = tasks.lock();
        let permits = world.permits.as_ref().unwrap();
        assert!(permits.holders.is_empty() && permits.queue.is_empty());
        drop(waiters);
    }

    #[test]
    fn a_task_that_parks_gives_up_its_permit() {
        let root = Instance::new(1 << 12);
        let tasks = Arc::new(Tasks::new(&root, None).thread_limit(2));
        tasks.enter_root();
        tasks.lock().running = 1;
        drop(tasks.acquire(tasks.lock(), Role::Task(1)).ok().unwrap());
        tasks.abandon("the root trapped");
        let parker = {
            let tasks = tasks.clone();
            std::thread::spawn(move || {
                let _ = tasks.halted(Role::Task(1), Halt::Stopped(String::new()));
            })
        };
        tasks.quiesce();
        assert!(tasks.lock().permits.as_ref().unwrap().holders.is_empty());
        drop(parker);
    }

    #[test]
    fn quiesce_waits_for_every_running_task_to_park() {
        let tasks = tasks();
        tasks.lock().running = 2;
        let threads: Vec<_> = (0..2)
            .map(|_| {
                let tasks = tasks.clone();
                // Never joined: a parked thread ends here for good.
                std::thread::spawn(move || {
                    let _ = tasks.halted(Role::Task(0), Halt::Stopped(String::new()));
                })
            })
            .collect();
        tasks.quiesce();
        assert_eq!(tasks.lock().parked, 2);
        drop(threads);
    }
}
