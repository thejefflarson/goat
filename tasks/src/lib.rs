//! Tasks and channels on platform threads (ADR 0048), apart from the threads themselves. A host
//! that runs each `spawn` on a thread of its own (the native runtime, wasmtime) starts the
//! thread and gives each `goat.*` foreign call to [`Tasks::call`]; what a channel and a task
//! mean lives here once, so the hosts cannot drift apart.
//!
//! One mutex guards all of the state here, and one condition variable wakes every waiter. Nothing
//! blocks while it is held except the condition variable's own wait, and no call into generated
//! code happens under it, so there is no lock order to get wrong. The host's other locks (the
//! heap's refill mutex) are leaves: taken for one comparison and one store, and never while this
//! one is waited on.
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
//!
//! `I` is what the host keeps of a finished task to reuse for the next (its free lists hold the
//! blocks other threads released into it); `T` is the host's handle on a running thread.

use goat_abi::layout::{IMMORTAL, RC};
use goat_abi::tasks::{MAX_TASKS, TOO_MANY_TASKS, WAITING_FOR_A_MESSAGE};
use std::collections::VecDeque;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Condvar, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

/// Which thread of the program is calling.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    Root,
    Task(u32),
}

/// Why a call into the tasks did not return a value.
#[derive(Debug)]
pub enum Halt {
    /// Every live thread waits: the root reports it, a task ends.
    Stuck,
    /// A task nobody held trapped, or the root did: the program is over.
    Stopped(String),
    /// A trap raised in the caller: a spawn past the limit, or a task's trap re-raised in the
    /// thread that received from it.
    Trap(String),
}

/// What a `goat.*` call answers with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reply {
    Unit,
    Bool(bool),
    /// The id of a new channel or task, which the program holds as a handle.
    Handle(u32),
}

/// How a program's threads take turns.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Schedule {
    /// Every thread may compute at once.
    #[default]
    Free,
    /// At most this many threads compute at once.
    Threads(usize),
    /// One thread at a time, in a fixed order.
    Deterministic,
}

impl Schedule {
    /// What `GOAT_DETERMINISTIC` and `GOAT_THREADS` ask for; the deterministic scheduler, which
    /// runs one thread at a time, takes precedence.
    pub fn requested() -> Schedule {
        if deterministic_requested() {
            Schedule::Deterministic
        } else {
            threads_requested().map_or(Schedule::Free, Schedule::Threads)
        }
    }
}

/// The budget `GOAT_THREADS` asks for: a whole number above zero. Anything else leaves the threads
/// unlimited.
fn threads_requested() -> Option<usize> {
    std::env::var("GOAT_THREADS")
        .ok()?
        .parse()
        .ok()
        .filter(|&limit| limit > 0)
}

/// Whether `GOAT_DETERMINISTIC` asks for the deterministic scheduler: set to anything but empty or
/// `0`.
fn deterministic_requested() -> bool {
    std::env::var_os("GOAT_DETERMINISTIC").is_some_and(|value| !value.is_empty() && value != "0")
}

/// Words a call takes: a handle, a count, or the address of an object.
pub type Word = u64;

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

struct World<I, T> {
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
    /// The instances of finished tasks, ready for the next one.
    idle: Vec<I>,
    /// Each running task's thread, for a watchdog to park.
    threads: Vec<(u32, T)>,
}

type StopHook = Box<dyn Fn(&str) + Send + Sync>;

/// The state of a program's tasks and channels, shared by all its threads.
pub struct Tasks<I, T> {
    world: Mutex<World<I, T>>,
    wake: Condvar,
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

impl<I, T> Default for Tasks<I, T> {
    fn default() -> Self {
        Tasks::new()
    }
}

impl<I, T> Tasks<I, T> {
    pub fn new() -> Tasks<I, T> {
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
            echo: false,
            lines: Mutex::new(Vec::new()),
            on_stop: None,
        }
    }

    /// Prints each line a task finishes to stdout, as the root's adapter does.
    pub fn echoing(mut self) -> Tasks<I, T> {
        self.echo = true;
        self
    }

    /// Calls `hook` on the thread of a task nobody held when it traps, with the trap's message,
    /// for a host that must end the process or report the stop at once.
    pub fn on_stop(mut self, hook: impl Fn(&str) + Send + Sync + 'static) -> Tasks<I, T> {
        self.on_stop = Some(Box::new(hook));
        self
    }

    /// Runs one thread at a time, in a fixed order, so the program's output and traps repeat.
    pub fn deterministic(self) -> Tasks<I, T> {
        self.lock().turns = Some(Turns {
            holder: None,
            order: Vec::new(),
        });
        self
    }

    /// Lets at most `limit` threads (at least one) compute at once; the rest wait for a permit.
    pub fn thread_limit(self, limit: usize) -> Tasks<I, T> {
        self.lock().permits = Some(Permits {
            limit: limit.max(1),
            holders: Vec::new(),
            queue: VecDeque::new(),
        });
        self
    }

    /// Takes turns as `schedule` says.
    pub fn scheduled(self, schedule: Schedule) -> Tasks<I, T> {
        match schedule {
            Schedule::Free => self,
            Schedule::Threads(limit) => self.thread_limit(limit),
            Schedule::Deterministic => self.deterministic(),
        }
    }

    pub fn threads_requested() -> Option<usize> {
        threads_requested()
    }

    pub fn deterministic_requested() -> bool {
        deterministic_requested()
    }

    pub fn echoes(&self) -> bool {
        self.echo
    }

    fn lock(&self) -> MutexGuard<'_, World<I, T>> {
        // Every section leaves the counts consistent before it can panic, so a poisoned lock
        // still guards a usable world.
        self.world.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn pause<'a>(&self, world: MutexGuard<'a, World<I, T>>) -> MutexGuard<'a, World<I, T>> {
        self.wake
            .wait(world)
            .unwrap_or_else(PoisonError::into_inner)
    }

    /// Records a finished line from any thread, in the order they finish.
    pub fn push_line(&self, line: String) {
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
        mut world: MutexGuard<'a, World<I, T>>,
        role: Role,
    ) -> Result<MutexGuard<'a, World<I, T>>, Halt> {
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
            world = self.pause(world);
        }
    }

    /// Gives up `role`'s permit, if it holds one.
    fn release_permit(&self, world: &mut World<I, T>, role: Role) {
        if let Some(permits) = &mut world.permits
            && let Some(at) = permits.holders.iter().position(|&held| held == role)
        {
            permits.holders.swap_remove(at);
            self.wake.notify_all();
        }
    }

    /// Something a waiter might be waiting for happened.
    fn changed(&self, world: &mut World<I, T>) {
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
            world = self.pause(world);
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

    /// Waits up to `bound` for every task still running to park, so none is executing the
    /// program's code, and says whether they all did. A host that unloads the program's code must
    /// call this first once the program has stopped (the root trapped, or the tasks got stuck): a
    /// thread still between two waits would otherwise run on into unmapped code. A task parks at
    /// its next wait or host call, so one spinning in pure compute outlasts the bound; the host
    /// then keeps the code mapped.
    pub fn quiesce_for(&self, bound: Duration) -> bool {
        let limit = Instant::now() + bound;
        let mut world = self.lock();
        while world.parked < world.running {
            let Some(left) = limit.checked_duration_since(Instant::now()) else {
                return false;
            };
            world = self
                .wake
                .wait_timeout(world, left)
                .unwrap_or_else(PoisonError::into_inner)
                .0;
        }
        true
    }

    /// A running task found itself stuck or the program over: it gives up any permit, counts
    /// itself parked, which [`Tasks::quiesce_for`] waits for, and ends here for good.
    pub fn park_counted(&self, role: Role) -> ! {
        let mut world = self.lock();
        world.parked += 1;
        self.release_permit(&mut world, role);
        self.wake.notify_all();
        drop(world);
        loop {
            std::thread::park();
        }
    }

    /// Runs `read` over the instances of finished tasks, once the program has settled.
    pub fn with_idle<R>(&self, read: impl FnOnce(&[I]) -> R) -> R {
        read(&self.lock().idle)
    }

    /// Calls `visit` on each running task's thread handle, for the watchdog to park them
    /// wherever they are (ADR 0021).
    pub fn each_thread(&self, mut visit: impl FnMut(&T)) {
        for (_, thread) in &self.lock().threads {
            visit(thread);
        }
    }

    /// Blocks until `poll` says ready, counting the caller as waiting while it is blocked.
    fn wait_for<R>(
        &self,
        role: Role,
        mut poll: impl FnMut(&mut World<I, T>) -> Result<Poll<R>, Halt>,
    ) -> Result<R, Halt> {
        let mut world = self.lock();
        let mut registered = None;
        let mut released = false;
        let unregister = |world: &mut World<I, T>, at: Option<u64>| {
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
            world = self.pause(world);
        }
    }

    /// Task `id`'s new thread starts: it waits for a permit, then for the baton.
    pub fn enter_task(&self, id: u32) -> Result<(), Halt> {
        let role = Role::Task(id);
        drop(self.acquire(self.lock(), role)?);
        self.await_turn(role)
    }

    /// Waits until the baton is `role`'s, or the program is over. Without the deterministic
    /// scheduler every thread may always run.
    pub fn await_turn(&self, role: Role) -> Result<(), Halt> {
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
            world = self.pause(world);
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

    /// One `goat.<name>` foreign call. `start` runs the thread of `task-start`, given the task's
    /// id, the address of its job and the address of its cell; both are addresses in this
    /// process, which the host has translated from the program's.
    pub fn call(
        &self,
        role: Role,
        name: &[u8],
        args: &[Word],
        start: impl FnOnce(u32, usize, usize) -> Result<(), Halt>,
    ) -> Result<Reply, Halt> {
        let word = |i: usize| args.get(i).copied().unwrap_or(0);
        let handle = word(0) as u32;
        let gone = || Halt::Trap("this channel or task is gone".to_string());
        match name {
            b"channel-new" => {
                let id = self.lock().channels.insert(Channel {
                    limit: word(0) as i64,
                    len: 0,
                    held: false,
                });
                Ok(Reply::Handle(id))
            }
            b"channel-send" => self
                .hold(role, handle, |c| c.limit < 0 || c.len < c.limit)
                .map(|()| Reply::Unit),
            b"channel-receive" => self.hold(role, handle, |c| c.len > 0).map(|()| Reply::Unit),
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
                .map(Reply::Bool)
            }
            b"channel-done" => {
                let mut world = self.lock();
                let channel = world.channels.get(handle).ok_or_else(gone)?;
                channel.len += word(1) as i64;
                channel.held = false;
                self.changed(&mut world);
                Ok(Reply::Unit)
            }
            b"channel-drop" => {
                self.lock().channels.remove(handle);
                Ok(Reply::Unit)
            }
            b"task-new" => {
                let id = self.lock().tasks.insert(Task {
                    done: false,
                    trapped: None,
                    heard: false,
                    dropped: false,
                    cell: 0,
                });
                Ok(Reply::Handle(id))
            }
            b"task-start" => {
                start(handle, word(1) as usize, word(2) as usize).map(|()| Reply::Unit)
            }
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
                trapped.map_or(Ok(Reply::Unit), |message| Err(Halt::Trap(message)))
            }
            b"task-ready" => {
                self.yield_turn(role)?;
                let mut world = self.lock();
                let task = world.tasks.get(handle).ok_or_else(gone)?;
                if task.done && task.trapped.is_some() {
                    task.heard = true;
                    return Err(Halt::Trap(task.trapped.clone().unwrap_or_default()));
                }
                Ok(Reply::Bool(task.done))
            }
            b"task-drop" => {
                let stops = {
                    let mut world = self.lock();
                    let Some(task) = world.tasks.get(handle) else {
                        return Ok(Reply::Unit);
                    };
                    if !task.done {
                        task.dropped = true;
                        return Ok(Reply::Unit);
                    }
                    // The last holder let go of a handle whose task trapped and was never
                    // received from: nobody can hear it now, so it stops the program.
                    let unheard = task.trapped.clone().filter(|_| !task.heard);
                    world.tasks.remove(handle);
                    unheard
                        .filter(|_| world.stopped.is_none())
                        .inspect(|message| {
                            world.stopped = Some(message.clone());
                            self.changed(&mut world);
                        })
                };
                if let Some(message) = stops {
                    self.stop_hook(&message);
                }
                Ok(Reply::Unit)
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

    /// Reserves a thread for task `id`, whose cell is at `cell`: `Err` if the program has
    /// stopped or `MAX_TASKS` tasks are running, otherwise the instance of a finished task for
    /// the new thread to reuse, if there is one. The host then starts the thread and calls
    /// [`Tasks::began`], or [`Tasks::unbegin`] if it could not.
    pub fn begin(&self, id: u32, cell: usize) -> Result<Option<I>, Halt> {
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
        Ok(world.idle.pop())
    }

    /// The thread for task `id` started; `thread` is the host's handle on it. A task that has
    /// already ended keeps no handle.
    pub fn began(&self, id: u32, thread: T) {
        let mut world = self.lock();
        if world.tasks.get(id).is_some_and(|task| !task.done) {
            world.threads.push((id, thread));
        }
    }

    /// The thread for task `id` could not start.
    pub fn unbegin(&self, id: u32) {
        let mut world = self.lock();
        world.running -= 1;
        world.live -= 1;
        if let Some(turns) = &mut world.turns {
            turns.leave(Role::Task(id));
        }
    }

    /// Task `id`'s thread returned, leaving `instance` for the next task.
    pub fn finish(&self, id: u32, instance: I) {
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
        world.idle.push(instance);
        self.changed(&mut world);
    }

    /// A task trapped. Its job's reference to the cell is released here, since the thread will
    /// not run again; if that was the last reference nobody holds the handle, so nothing could
    /// ever report the trap and it stops the program. Otherwise the trap waits in the task for
    /// whoever receives, and stops the program if the last holder lets go without receiving.
    pub fn trapped(&self, id: u32, message: &str) {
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
        if hook {
            self.stop_hook(message);
        }
    }

    /// Tells the host the program is over, off the lock. Whichever thread ends the program
    /// calls this: the task that trapped unheld, or the one that let go of an unheard trap.
    fn stop_hook(&self, message: &str) {
        if let Some(on_stop) = &self.on_stop {
            on_stop(message);
        }
    }

    /// What a call that halted does to the thread that made it: the message it traps with, or
    /// `None` for a task that is stuck or finds the program over, which ends where it is.
    pub fn halted(role: Role, halt: Halt) -> Option<String> {
        match (role, halt) {
            (_, Halt::Trap(message)) => Some(message),
            (Role::Root, Halt::Stuck) => Some(WAITING_FOR_A_MESSAGE.to_string()),
            (Role::Root, Halt::Stopped(message)) => Some(message),
            (Role::Task(_), Halt::Stuck | Halt::Stopped(_)) => None,
        }
    }

    #[cfg(test)]
    fn insert_task(&self, cell: usize) -> u32 {
        let mut world = self.lock();
        let id = world.tasks.insert(Task {
            done: false,
            trapped: None,
            heard: false,
            dropped: false,
            cell,
        });
        world.running += 1;
        world.live += 1;
        id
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
///
/// # Safety
///
/// `address` is a live heap object the caller holds a reference to.
pub unsafe fn retain(address: usize) {
    // SAFETY: the caller's contract.
    let count = unsafe { &*(address as *const AtomicU32).byte_add(RC as usize) };
    if count.load(Ordering::Relaxed) != IMMORTAL {
        count.fetch_add(1, Ordering::Relaxed);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type Plain = Tasks<(), ()>;

    fn tasks() -> Plain {
        let tasks = Plain::new();
        tasks.enter_root();
        tasks
    }

    fn call(tasks: &Plain, name: &str, args: &[Word]) -> Result<Reply, Halt> {
        tasks.call(Role::Root, name.as_bytes(), args, |_, _, _| Ok(()))
    }

    fn new_channel(tasks: &Plain, limit: i64) -> Word {
        match call(tasks, "channel-new", &[limit as Word]) {
            Ok(Reply::Handle(id)) => Word::from(id),
            _ => panic!("a channel is made"),
        }
    }

    fn new_task(tasks: &Plain) -> u32 {
        match call(tasks, "task-new", &[]) {
            Ok(Reply::Handle(id)) => id,
            _ => panic!("a task is made"),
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
        let tasks = std::sync::Arc::new(tasks());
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
        assert!(call(&tasks, "channel-done", &[channel, (-1i64) as Word]).is_ok());
        sender.join().unwrap();
    }

    #[test]
    fn a_trap_in_an_unheld_task_stops_the_program_and_a_held_one_waits_for_its_receiver() {
        for (held, stops) in [(false, true), (true, false)] {
            let tasks = tasks();
            let cell = AtomicU32::new(if held { 2 } else { 1 });
            let task = tasks.insert_task(cell.as_ptr() as usize);
            tasks.trapped(task, "boom");
            assert_eq!(tasks.stopped().is_some(), stops);
            if held {
                match call(&tasks, "task-wait", &[Word::from(task)]) {
                    Err(Halt::Trap(message)) => assert_eq!(message, "boom"),
                    _ => panic!("the receiver hears the trap"),
                }
            }
        }
    }

    #[test]
    fn a_task_past_the_limit_is_a_resource_trap() {
        let tasks = tasks();
        tasks.lock().running = MAX_TASKS;
        let task = new_task(&tasks);
        match tasks.begin(task, 0) {
            Err(Halt::Trap(message)) => assert_eq!(message, TOO_MANY_TASKS),
            _ => panic!("the 257th task traps"),
        }
    }

    #[test]
    fn a_receive_from_a_task_that_trapped_raises_the_trap_for_try_receive_too() {
        let tasks = tasks();
        let cell = AtomicU32::new(2);
        let task = tasks.insert_task(cell.as_ptr() as usize);
        tasks.trapped(task, "boom");
        assert!(matches!(
            call(&tasks, "task-ready", &[Word::from(task)]),
            Err(Halt::Trap(message)) if message == "boom"
        ));
        // Heard, so letting go of the handle does not stop the program.
        call(&tasks, "task-drop", &[Word::from(task)]).ok().unwrap();
        assert_eq!(tasks.stopped(), None);
    }

    #[test]
    fn letting_go_of_a_trapped_handle_unheard_stops_the_program() {
        let tasks = tasks();
        let cell = AtomicU32::new(2);
        let task = tasks.insert_task(cell.as_ptr() as usize);
        tasks.trapped(task, "boom");
        assert_eq!(tasks.stopped(), None, "someone still holds the handle");
        call(&tasks, "task-drop", &[Word::from(task)]).ok().unwrap();
        assert_eq!(tasks.stopped().as_deref(), Some("boom"));
    }

    #[test]
    fn letting_go_of_an_unheard_trap_calls_the_stop_hook_once() {
        let stops = std::sync::Arc::new(Mutex::new(Vec::<String>::new()));
        let seen = stops.clone();
        let tasks = Plain::new().on_stop(move |message| seen.lock().unwrap().push(message.into()));
        tasks.enter_root();
        let cell = AtomicU32::new(2);
        let task = tasks.insert_task(cell.as_ptr() as usize);
        tasks.trapped(task, "boom");
        assert!(stops.lock().unwrap().is_empty(), "the handle is still held");
        call(&tasks, "task-drop", &[Word::from(task)]).ok().unwrap();
        assert_eq!(*stops.lock().unwrap(), ["boom".to_string()]);
    }

    #[test]
    fn a_task_that_ends_hands_its_instance_to_the_next_one() {
        let tasks: Tasks<u32, ()> = Tasks::new();
        tasks.enter_root();
        let task = match tasks.call(Role::Root, b"task-new", &[], |_, _, _| Ok(())) {
            Ok(Reply::Handle(id)) => id,
            _ => panic!("a task is made"),
        };
        assert_eq!(tasks.begin(task, 0).ok().flatten(), None);
        tasks.began(task, ());
        tasks.finish(task, 7);
        assert_eq!(tasks.with_idle(<[u32]>::to_vec), vec![7]);
        let next = match tasks.call(Role::Root, b"task-new", &[], |_, _, _| Ok(())) {
            Ok(Reply::Handle(id)) => id,
            _ => panic!("a task is made"),
        };
        assert_eq!(tasks.begin(next, 0).ok().flatten(), Some(7));
    }

    #[test]
    fn a_thread_budget_holds_a_waiter_back_until_a_permit_is_given_up() {
        let tasks = std::sync::Arc::new(Plain::new().thread_limit(1));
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
        let tasks = std::sync::Arc::new(Plain::new().thread_limit(1));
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

    #[test]
    fn a_stopped_program_hands_out_no_permits_and_its_waiters_park() {
        let tasks = std::sync::Arc::new(Plain::new().thread_limit(1));
        tasks.enter_root();
        tasks.lock().running = 2;
        let waiters: Vec<_> = [1, 2]
            .map(|id| {
                let tasks = tasks.clone();
                // Never joined: a parked thread ends here for good.
                std::thread::spawn(move || {
                    if tasks.enter_task(id).is_err() {
                        tasks.park_counted(Role::Task(id));
                    }
                })
            })
            .into();
        while tasks.lock().permits.as_ref().unwrap().queue.len() < 2 {
            std::thread::yield_now();
        }
        tasks.abandon("the root trapped");
        assert!(tasks.quiesce_for(Duration::from_secs(60)));
        let world = tasks.lock();
        let permits = world.permits.as_ref().unwrap();
        assert!(permits.holders.is_empty() && permits.queue.is_empty());
        drop(waiters);
    }

    #[test]
    fn a_task_that_parks_gives_up_its_permit() {
        let tasks = std::sync::Arc::new(Plain::new().thread_limit(2));
        tasks.enter_root();
        tasks.lock().running = 1;
        drop(tasks.acquire(tasks.lock(), Role::Task(1)).ok().unwrap());
        tasks.abandon("the root trapped");
        let parker = {
            let tasks = tasks.clone();
            std::thread::spawn(move || tasks.park_counted(Role::Task(1)))
        };
        assert!(tasks.quiesce_for(Duration::from_secs(60)));
        assert!(tasks.lock().permits.as_ref().unwrap().holders.is_empty());
        drop(parker);
    }

    #[test]
    fn quiesce_waits_for_every_running_task_to_park() {
        let tasks = std::sync::Arc::new(tasks());
        tasks.lock().running = 2;
        let threads: Vec<_> = (0..2)
            .map(|_| {
                let tasks = tasks.clone();
                // Never joined: a parked thread ends here for good.
                std::thread::spawn(move || tasks.park_counted(Role::Task(0)))
            })
            .collect();
        assert!(tasks.quiesce_for(Duration::from_secs(60)));
        assert_eq!(tasks.lock().parked, 2);
        drop(threads);
    }

    #[test]
    fn quiesce_gives_up_on_a_task_that_never_parks() {
        let tasks = tasks();
        tasks.lock().running = 1;
        let started = Instant::now();
        assert!(!tasks.quiesce_for(Duration::from_millis(50)));
        assert!(started.elapsed() >= Duration::from_millis(50));
    }

    #[test]
    fn a_stuck_task_ends_where_it_is_and_the_root_traps() {
        assert_eq!(Plain::halted(Role::Task(1), Halt::Stuck), None);
        assert_eq!(
            Plain::halted(Role::Task(1), Halt::Stopped("x".into())),
            None
        );
        assert_eq!(
            Plain::halted(Role::Root, Halt::Stuck).as_deref(),
            Some(WAITING_FOR_A_MESSAGE)
        );
        assert_eq!(
            Plain::halted(Role::Task(1), Halt::Trap("y".into())).as_deref(),
            Some("y")
        );
    }
}
