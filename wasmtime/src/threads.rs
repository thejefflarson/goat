//! A threaded module (`goat::Target::WasmThreads`) under wasmtime's Cranelift engine: each `spawn`
//! runs on an OS thread with an instance of its own, all over one shared memory (ADR 0048).
//!
//! - The module imports the shared memory and `goat.refill`. Every instance keeps its free
//!   lists at its own table (its `goat_table` global), and `refill` hands out fresh blocks from
//!   the one bump pointer under a mutex held for a comparison, a `grow` and a store.
//! - Channels and tasks are `goat_tasks`, as in the native runtime: this module answers the
//!   program's `goat.channel-*` and `goat.task-*` imports from it and starts the threads.
//! - Every thread holds an `Arc<Shared>`, which owns the memory, the module and the engine, so
//!   nothing a blocked or late thread touches can be freed by the root finishing or trapping.

use crate::{Deadline, Output, State, link, link_runtime, stop, stopped_by};
use goat::Host;
use goat_abi as abi;
use goat_abi::imports::threads as exports;
use goat_tasks::{Halt, Reply, Role, Schedule, Tasks, Word};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::Duration;
use wasmtime::{
    Caller, Engine, Extern, ExternType, Instance, Linker, Module, SharedMemory, Store, Trap,
    UpdateDeadline, Val,
};

use crate::{Finished, HeapLimit, Stopped};

/// A task thread's stack: address space, not memory. Wasmtime's own limit on wasm stack depth
/// ends a runaway recursion in goat's stack-overflow trap long before this fills.
const TASK_STACK_BYTES: usize = 16 << 20;

const PAGE_BYTES: u64 = 65536;

/// What a finished task leaves for the next: the address of its free-list heads, whose blocks
/// other threads released into it, and the allocations it counted (a wrapping count, since it
/// also counts frees of blocks other instances allocated).
pub(crate) struct Seat {
    table: i32,
    live: u32,
}

/// The bump pointer of the one heap, and the byte limit on it the host set.
struct Bump {
    top: u64,
    limit: Option<u64>,
}

/// What every thread of one run shares.
pub(crate) struct Shared {
    module: Module,
    memory: SharedMemory,
    tasks: Tasks<Seat, ()>,
    heap: Mutex<Bump>,
    sites: Vec<(usize, usize)>,
    /// What each thread's epoch deadline allows, and what a thread interrupted by it says.
    ticks: Option<u64>,
    stuck: Option<String>,
    /// Ticks the epoch for as long as a task thread holds this, so a task still running when the
    /// root stops sees the program is over at its next tick.
    _epochs: Deadline,
}

/// What a store holds to reach the program's tasks.
#[derive(Clone)]
pub(crate) struct Link {
    shared: Arc<Shared>,
    role: Role,
}

/// A host a task's thread has: it can compute and print, nothing more.
struct TaskHost;

impl Host for TaskHost {
    fn signature(&self, _: &str, _: &str) -> Option<(Vec<goat::Boundary>, goat::Boundary)> {
        None
    }

    fn call(
        &mut self,
        module: &str,
        name: &str,
        _: &[goat::HostValue],
    ) -> Result<goat::HostValue, String> {
        Err(abi::tasks::cannot_use(module, name))
    }
}

/// Whether `module` is one `Target::WasmThreads` emitted: it imports a shared memory.
pub(crate) fn is_threaded(module: &Module) -> bool {
    module.imports().any(|import| {
        matches!(import.ty(), ExternType::Memory(memory) if memory.is_shared())
            && import.module() == "goat"
    })
}

fn is_task_call(name: &str) -> bool {
    name.starts_with("channel-") || name.starts_with("task-")
}

impl Shared {
    fn base(&self) -> usize {
        self.memory.data().as_ptr() as usize
    }

    /// A block of `bytes` from the bump pointer, growing the memory to hold it.
    fn take(&self, bytes: u64) -> Result<u32, String> {
        let mut heap = self.heap.lock().unwrap_or_else(PoisonError::into_inner);
        let at = heap.top;
        let end = at
            .checked_add(bytes)
            .filter(|&end| end <= PAGE_BYTES * 65536);
        let end = end.ok_or("the heap is full")?;
        if heap.limit.is_some_and(|limit| end > limit) {
            return Err("the heap limit".to_string());
        }
        let size = self.memory.data_size() as u64;
        if end > size {
            let pages = (end - size).div_ceil(PAGE_BYTES);
            self.memory.grow(pages).map_err(|e| e.to_string())?;
        }
        heap.top = end;
        Ok(at as u32)
    }

    fn new_seat(&self) -> Result<Seat, String> {
        let table = self.take(u64::from(goat_wasm::TABLE_BYTES))?;
        Ok(Seat {
            table: table as i32,
            live: 0,
        })
    }

    /// Starts task `id` on a thread of its own, running `job`, a closure the caller still holds,
    /// whose cell is at `cell`. Both are addresses in this process.
    fn start(self: &Arc<Self>, id: u32, job: usize, cell: usize) -> Result<(), Halt> {
        let seat = self.tasks.begin(id, cell)?;
        let offset = job - self.base();
        // SAFETY: `job` is a live closure the caller holds a reference to through this call; the
        // thread's own reference is released when its job returns.
        unsafe { goat_tasks::retain(job) };
        let shared = self.clone();
        let spawned = std::thread::Builder::new()
            .stack_size(TASK_STACK_BYTES)
            .spawn(move || shared.run_task(id, offset as i32, seat));
        match spawned {
            Ok(_) => Ok(()),
            Err(error) => {
                self.tasks.unbegin(id);
                Err(Halt::Trap(format!(
                    "the computer wouldn't start a task: {error}"
                )))
            }
        }
    }

    fn print_to_shared(self: &Arc<Self>) -> Output {
        let shared = self.clone();
        Output {
            sink: Some(Arc::new(move |line| shared.tasks.push_line(line))),
            ..Output::default()
        }
    }

    /// The thread of task `id`: instantiates the module over the shared memory, runs the job,
    /// and tells the tasks how it ended. A thread that finds the program over, or stuck, just
    /// returns.
    fn run_task(self: Arc<Self>, id: u32, job: i32, seat: Option<Seat>) {
        let role = Role::Task(id);
        if self.tasks.enter_task(id).is_err() {
            return;
        }
        let mut store = Store::new(
            self.module.engine(),
            State {
                output: self.print_to_shared(),
                host: TaskHost,
                sites: self.sites.clone(),
                stopped: None,
                heap: HeapLimit::new(None),
                link: Some(Link {
                    shared: self.clone(),
                    role,
                }),
                silent: false,
            },
        );
        store.limiter(|state| &mut state.heap);
        self.stop_at_each_tick(&mut store);
        let outcome = self.run_job(&mut store, job, seat);
        match outcome {
            Ok(seat) => self.tasks.finish(id, seat),
            Err(_) if store.data().silent => {}
            Err(stopped) => self.tasks.trapped(id, &stopped.message),
        }
    }

    /// Makes `store` check at every epoch tick whether the program is over, and trap once the
    /// timeout's ticks have passed.
    fn stop_at_each_tick(self: &Arc<Self>, store: &mut Store<State<TaskHost>>) {
        let (shared, mut left) = (self.clone(), self.ticks.unwrap_or(u64::MAX));
        store.set_epoch_deadline(1);
        store.epoch_deadline_callback(move |_| {
            if shared.tasks.stopped().is_some() {
                return Err(wasmtime::Error::msg("the program is over"));
            }
            left -= 1;
            if left == 0 {
                return Err(Trap::Interrupt.into());
            }
            Ok(UpdateDeadline::Continue(1))
        });
    }

    fn run_job(
        &self,
        store: &mut Store<State<TaskHost>>,
        job: i32,
        seat: Option<Seat>,
    ) -> Result<Seat, Stopped> {
        let fail = |message: String| Stopped {
            message,
            site: None,
        };
        let seat = match seat {
            Some(seat) => seat,
            None => self.new_seat().map_err(fail)?,
        };
        let mut linker = link_runtime::<TaskHost>(self.module.engine()).map_err(fail)?;
        self.define_shared(&mut linker, store, true).map_err(fail)?;
        let instance = linker
            .instantiate(&mut *store, &self.module)
            .map_err(|e| fail(format!("instantiate: {e}")))?;
        set_table(store, &instance, seat.table).map_err(fail)?;
        let main = instance
            .get_typed_func::<i32, ()>(&mut *store, exports::TASK_MAIN)
            .map_err(|e| fail(format!("{}: {e}", exports::TASK_MAIN)))?;
        match main.call(&mut *store, job) {
            Ok(()) => {
                let live = live_allocs(store, &instance).map_err(fail)?;
                Ok(Seat {
                    table: seat.table,
                    live: seat.live.wrapping_add(live),
                })
            }
            Err(error) => Err(stopped_by(store, &instance, &error, self.stuck.clone())),
        }
    }

    /// Defines the shared memory, `goat.refill` and the task calls for a module over `linker`.
    /// A task's other host imports answer that a task cannot use them.
    fn define_shared<H: 'static>(
        &self,
        linker: &mut Linker<State<H>>,
        store: &Store<State<H>>,
        stubs: bool,
    ) -> Result<(), String> {
        linker
            .define(
                store,
                "goat",
                "memory",
                Extern::SharedMemory(self.memory.clone()),
            )
            .map_err(|e| e.to_string())?;
        linker
            .func_wrap(
                abi::imports::refill::MODULE,
                abi::imports::refill::NAME,
                |mut caller: Caller<'_, State<H>>, bytes: i32| -> wasmtime::Result<i32> {
                    let link = caller.data().link.clone().ok_or_else(no_tasks)?;
                    link.shared
                        .take(u64::from(bytes as u32))
                        .map(|at| at as i32)
                        .map_err(|why| {
                            caller.data_mut().heap.exhausted = true;
                            wasmtime::Error::msg(why)
                        })
                },
            )
            .map_err(|e| e.to_string())?;
        for import in self.module.imports() {
            let (module, name) = (import.module(), import.name());
            let ExternType::Func(ty) = import.ty() else {
                continue;
            };
            if module == "goat" && is_task_call(name) {
                let call = name.to_string();
                linker
                    .func_new(module, name, ty, move |mut caller, args, results| {
                        task_call(&mut caller, &call, args, results)
                    })
                    .map_err(|e| e.to_string())?;
            } else if stubs && module != "goat" {
                let (module_name, fn_name) = (module.to_string(), name.to_string());
                linker
                    .func_new(module, name, ty, move |_, _, _| {
                        Err(wasmtime::Error::msg(abi::tasks::cannot_use(
                            &module_name,
                            &fn_name,
                        )))
                    })
                    .map_err(|e| e.to_string())?;
            }
        }
        Ok(())
    }
}

fn no_tasks() -> wasmtime::Error {
    wasmtime::Error::msg("this module needs its tasks, and has none")
}

fn set_table<T>(store: &mut Store<T>, instance: &Instance, table: i32) -> Result<(), String> {
    instance
        .get_global(&mut *store, exports::TABLE)
        .ok_or_else(|| format!("module exports no {}", exports::TABLE))?
        .set(&mut *store, Val::I32(table))
        .map_err(|e| e.to_string())
}

fn live_allocs<T>(store: &mut Store<T>, instance: &Instance) -> Result<u32, String> {
    instance
        .get_typed_func::<(), u32>(&mut *store, "goat_live_allocs")
        .and_then(|live| live.call(&mut *store, ()))
        .map_err(|e| format!("goat_live_allocs: {e}"))
}

/// One `goat.channel-*` or `goat.task-*` call from a program.
fn task_call<H>(
    caller: &mut Caller<'_, State<H>>,
    name: &str,
    args: &[Val],
    results: &mut [Val],
) -> wasmtime::Result<()> {
    let Link { shared, role } = caller.data().link.clone().ok_or_else(no_tasks)?;
    let mut words: Vec<Word> = args
        .iter()
        .map(|value| match value {
            Val::I32(n) => Word::from(*n as u32),
            Val::I64(n) => *n as Word,
            _ => 0,
        })
        .collect();
    if name == "task-start" {
        // The job and the cell are offsets in the shared memory, from a module the host does
        // not trust: each must name an aligned word inside it before the host touches it.
        let size = shared.memory.data_size() as Word;
        for word in words.iter_mut().skip(1) {
            if *word % 4 != 0 || word.saturating_add(8) > size {
                return Err(wasmtime::Error::msg(
                    "task-start was given an address outside the memory",
                ));
            }
            *word += shared.base() as Word;
        }
    }
    let reply = shared
        .tasks
        .call(role, name.as_bytes(), &words, |id, job, cell| {
            shared.start(id, job, cell)
        });
    match reply {
        Ok(Reply::Unit) => {}
        Ok(Reply::Bool(on)) => results[0] = Val::I32(i32::from(on)),
        Ok(Reply::Handle(id)) => results[0] = Val::I32(id as i32),
        Err(halt) => return Err(halted(caller, role, halt)),
    }
    Ok(())
}

/// What a call that halted does to the thread that made it: the root and a trapping call stop
/// with a message; a task that finds itself stuck or the program over unwinds without one.
fn halted<H>(caller: &mut Caller<'_, State<H>>, role: Role, halt: Halt) -> wasmtime::Error {
    match Tasks::<Seat, ()>::halted(role, halt) {
        Some(message) => stop(caller, message),
        None => {
            caller.data_mut().silent = true;
            wasmtime::Error::msg("this task ended: the program is over or stuck")
        }
    }
}

/// Runs a threaded module's `goat_entry` on this thread, with every `spawn` on a thread of its
/// own, and waits for the tasks the root left behind.
pub(crate) fn run<H: Host + 'static>(
    engine: &Engine,
    module: &Module,
    wasm: &[u8],
    host: H,
    (timeout, heap_limit): (Option<Duration>, Option<usize>),
    schedule: Schedule,
) -> Result<Finished<H>, String> {
    let memory_ty = module
        .imports()
        .find_map(|import| match import.ty() {
            ExternType::Memory(memory) if import.module() == "goat" => Some(memory),
            _ => None,
        })
        .ok_or("a threaded module imports its memory")?;
    let shared_ty = wasmtime::MemoryType::shared(
        u32::try_from(memory_ty.minimum()).map_err(|e| e.to_string())?,
        memory_ty
            .maximum()
            .and_then(|pages| u32::try_from(pages).ok())
            .ok_or("a threaded module's memory has a maximum")?,
    )
    .map_err(|e| e.to_string())?;
    let memory = SharedMemory::new(engine, shared_ty).map_err(|e| e.to_string())?;
    let tasks = Tasks::new().scheduled(schedule);
    let epochs = Deadline::start(engine, timeout.unwrap_or(Duration::MAX));
    let (ticks, stuck) = timeout.map(|_| (epochs.ticks, epochs.stuck())).unzip();
    let shared = Arc::new(Shared {
        module: module.clone(),
        memory,
        tasks,
        heap: Mutex::new(Bump {
            top: 0,
            limit: heap_limit.map(|bytes| bytes as u64),
        }),
        sites: abi::sites::in_module(wasm),
        ticks,
        stuck,
        _epochs: epochs,
    });
    let mut store = Store::new(
        engine,
        State {
            output: shared.print_to_shared(),
            host,
            sites: shared.sites.clone(),
            stopped: None,
            heap: HeapLimit::new(None),
            link: Some(Link {
                shared: shared.clone(),
                role: Role::Root,
            }),
            silent: false,
        },
    );
    store.limiter(|state| &mut state.heap);
    store.set_epoch_deadline(ticks.unwrap_or(u64::MAX));
    let mut linker = link(engine, module, &store.data().host)?;
    shared.define_shared(&mut linker, &store, false)?;
    let instance = linker
        .instantiate(&mut store, module)
        .map_err(|e| format!("instantiate: {e}"))?;
    let root_table = instance
        .get_global(&mut store, exports::TABLE)
        .and_then(|table| table.get(&mut store).i32())
        .ok_or_else(|| format!("module exports no {}", exports::TABLE))?;
    shared
        .heap
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .top = root_table as u32 as u64 + u64::from(goat_wasm::TABLE_BYTES);
    let load = instance
        .get_typed_func::<(), ()>(&mut store, exports::LOAD_DATA)
        .map_err(|e| format!("{}: {e}", exports::LOAD_DATA))?;
    load.call(&mut store, ())
        .map_err(|e| format!("{}: {e}", exports::LOAD_DATA))?;
    let entry = instance
        .get_typed_func::<(), ()>(&mut store, "goat_entry")
        .map_err(|e| format!("missing entry point: {e}"))?;

    shared.tasks.enter_root();
    let ran = entry.call(&mut store, ());
    let result = match ran {
        Ok(()) => {
            // The tasks the root left running finish, or end stuck on each other, before the
            // leftovers are counted; a task nobody held that trapped stops a run that finished.
            shared.tasks.leave_root();
            match shared.tasks.settle() {
                Some(message) => Err(Stopped {
                    message,
                    site: None,
                }),
                None => {
                    store.set_epoch_deadline(ticks.unwrap_or(u64::MAX));
                    let root = live_allocs(&mut store, &instance)?;
                    let tasks = shared.tasks.with_idle(|idle| {
                        idle.iter()
                            .fold(0u32, |sum, seat| sum.wrapping_add(seat.live))
                    });
                    Ok(root.wrapping_add(tasks))
                }
            }
        }
        Err(error) => {
            let stopped = stopped_by(&mut store, &instance, &error, shared.stuck.clone());
            shared.tasks.abandon(&stopped.message);
            Err(stopped)
        }
    };
    let State {
        mut output, host, ..
    } = store.into_data();
    if result.is_err() && !output.line.is_empty() {
        output.finish();
    }
    Ok(Finished {
        printed: shared.tasks.take_lines(),
        host,
        result,
    })
}
