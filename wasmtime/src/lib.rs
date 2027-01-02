//! Run compiled goat modules under wasmtime. This crate is native only; the
//! `goat` driver stays free of wasmtime so the compiler crates build for wasm32.
//!
//! - [`run_to_end`] runs a run-once program (`goat_entry`) against a [`Host`].
//! - [`Interactive`] drives the ADR 0015 export contract, streaming each frame
//!   to a [`SceneSink`].
//!   Its events are the host's own: an [`EventValue`] any vocabulary builds, such as the turtle's [`Event`].
//!   [`Interactive::reload`] swaps in a recompiled program over the same heap.
//! - [`Guest`] is the raw instance both are built on.

use goat::{Boundary, Host, HostValue, NoHost};
use goat_abi as abi;
use goat_abi::imports::{RuntimeImport, scene_frame};
use goat_abi::tasks::{Caught, Stop};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::Duration;
use wasmtime::{
    Caller, Config, Engine, ExternType, Instance, Linker, Module, ResourceLimiter, Store,
    StoreLimits, StoreLimitsBuilder, Trap, UpdateDeadline, Val,
};

mod at_spawn;
pub mod canvas;
pub mod format;
mod interactive;
mod threads;
mod window;

pub use goat_abi::{Finished, Run, Stopped};
pub use goat_tasks::Schedule;

pub use interactive::{Event, EventValue, Interactive, Leaf, Payload, Reloaded, ResetReason};
pub use window::{Headless, run_headless};

/// The lines the program has printed, and the one it is still writing: `write_*`
/// extends `line`, `write_end` (and every `print_*`) finishes it.
#[derive(Default)]
struct Output {
    lines: Vec<String>,
    line: String,
    /// Where a finished line goes when the program's threads print to one place, in the order
    /// they finish, instead of into `lines`.
    sink: Option<Arc<dyn Fn(String) + Send + Sync>>,
}

impl Output {
    fn finish(&mut self) {
        let line = std::mem::take(&mut self.line);
        match &self.sink {
            Some(sink) => sink(line),
            None => self.lines.push(line),
        }
    }

    fn write_line(&mut self, text: &str) {
        self.line.push_str(text);
        self.finish();
    }
}

struct State<H> {
    output: Output,
    host: H,
    /// The source range of each site number, from the module's `goat.sites`.
    sites: Vec<(usize, usize)>,
    stopped: Option<Stopped>,
    /// Why `stopped` stops the thread.
    raised: Stop,
    heap: HeapLimit,
    /// The tasks of a module that runs each one inside `spawn` ([`at_spawn`]).
    tasks: Caught<Stopped>,
    /// The program's tasks and which thread this store runs, when the module is threaded.
    link: Option<threads::Link>,
    /// This task's thread ended because the program was over or stuck, not because it trapped.
    silent: bool,
}

/// What a program says when the host's heap limit stops its growth.
pub const OUT_OF_MEMORY: &str = "the program used more memory than it may";

/// A byte limit on every memory the guest grows, which remembers refusing
/// one: the program then traps on its own failed `memory.grow`, with nothing
/// in the trap to say why.
struct HeapLimit {
    limits: StoreLimits,
    exhausted: bool,
}

impl HeapLimit {
    fn new(bytes: Option<usize>) -> HeapLimit {
        let mut limits = StoreLimitsBuilder::new();
        if let Some(bytes) = bytes {
            limits = limits.memory_size(bytes);
        }
        HeapLimit {
            limits: limits.build(),
            exhausted: false,
        }
    }
}

impl ResourceLimiter for HeapLimit {
    fn memory_growing(
        &mut self,
        current: usize,
        desired: usize,
        maximum: Option<usize>,
    ) -> wasmtime::Result<bool> {
        let allowed = self.limits.memory_growing(current, desired, maximum)?;
        self.exhausted |= !allowed;
        Ok(allowed)
    }

    fn table_growing(
        &mut self,
        current: usize,
        desired: usize,
        maximum: Option<usize>,
    ) -> wasmtime::Result<bool> {
        self.limits.table_growing(current, desired, maximum)
    }
}

/// Instantiate `wasm` under wasmtime, run its entry export, and return the
/// lines the program printed. A trap becomes an error.
pub fn execute(wasm: &[u8]) -> Result<Vec<String>, String> {
    run(wasm).map(|run| run.printed)
}

const STR_LEN: usize = abi::layout::STR_LEN as usize;
const STR_RC: usize = abi::layout::RC as usize;
const STR_BYTES: usize = abi::layout::STR_BYTES as usize;

fn memory<T>(caller: &mut Caller<'_, T>) -> wasmtime::Result<wasmtime::Memory> {
    caller
        .get_export("memory")
        .and_then(|e| e.into_memory())
        .ok_or_else(|| wasmtime::Error::msg("module exports no memory"))
}

/// The module's memory, which a threaded module shares with its other instances.
enum Mem {
    Own(wasmtime::Memory),
    Shared(wasmtime::SharedMemory),
}

fn any_memory<T>(caller: &mut Caller<'_, T>) -> wasmtime::Result<Mem> {
    match caller.get_export("memory") {
        Some(wasmtime::Extern::Memory(memory)) => Ok(Mem::Own(memory)),
        Some(wasmtime::Extern::SharedMemory(memory)) => Ok(Mem::Shared(memory)),
        _ => Err(wasmtime::Error::msg("module exports no memory")),
    }
}

impl Mem {
    fn read<T>(&self, caller: &Caller<'_, T>, at: usize, len: usize) -> wasmtime::Result<Vec<u8>> {
        let oob = || wasmtime::Error::msg("string out of bounds");
        let end = at.checked_add(len).ok_or_else(oob)?;
        match self {
            Mem::Own(memory) => Ok(memory.data(caller).get(at..end).ok_or_else(oob)?.to_vec()),
            Mem::Shared(memory) => {
                let cells = memory.data().get(at..end).ok_or_else(oob)?;
                // The bytes of an object this thread holds a reference to: no thread writes
                // them while it does, so a plain copy reads what was last written.
                let mut bytes = vec![0; len];
                for (byte, cell) in bytes.iter_mut().zip(cells) {
                    // SAFETY: `cell` is a byte of the shared memory, in bounds.
                    *byte = unsafe { *cell.get() };
                }
                Ok(bytes)
            }
        }
    }

    fn write<T>(
        &self,
        caller: &mut Caller<'_, T>,
        at: usize,
        bytes: &[u8],
    ) -> wasmtime::Result<()> {
        match self {
            Mem::Own(memory) => Ok(memory.write(&mut *caller, at, bytes)?),
            Mem::Shared(memory) => {
                let cells = at
                    .checked_add(bytes.len())
                    .and_then(|end| memory.data().get(at..end))
                    .ok_or_else(|| wasmtime::Error::msg("write out of bounds"))?;
                for (cell, byte) in cells.iter().zip(bytes) {
                    // SAFETY: `cell` is in bounds, and the block being filled belongs to the
                    // calling thread alone until it is handed to the program.
                    unsafe { *cell.get() = *byte };
                }
                Ok(())
            }
        }
    }
}

/// The text of the goat string at `ptr` in the module's memory.
fn read_string<T>(caller: &mut Caller<'_, T>, ptr: i32) -> wasmtime::Result<String> {
    let memory = any_memory(caller)?;
    let ptr = ptr as u32 as usize;
    let len_bytes = memory.read(caller, ptr + STR_LEN, 4)?;
    let len = u32::from_le_bytes(len_bytes.try_into().unwrap()) as usize;
    let bytes = memory.read(caller, ptr + STR_BYTES, len)?;
    Ok(String::from_utf8_lossy(&bytes).into_owned())
}

/// A string object holding `text`, made in the module's own heap through its
/// exported `goat_alloc`, which hands it over with count 1: goat owns it.
fn alloc_string<T>(caller: &mut Caller<'_, T>, text: &str) -> wasmtime::Result<i32> {
    let too_long = || wasmtime::Error::msg("string too long");
    let len = u32::try_from(text.len()).map_err(|_| too_long())?;
    let size = u32::try_from(STR_BYTES + text.len()).map_err(|_| too_long())?;
    let alloc = caller
        .get_export("goat_alloc")
        .and_then(|e| e.into_func())
        .ok_or_else(|| wasmtime::Error::msg("module exports no goat_alloc"))?
        .typed::<u32, u32>(&*caller)?;
    let ptr = alloc.call(&mut *caller, size)?;
    let memory = any_memory(caller)?;
    memory.write(caller, ptr as usize + STR_LEN, &len.to_le_bytes())?;
    memory.write(caller, ptr as usize + STR_BYTES, text.as_bytes())?;
    Ok(ptr as i32)
}

/// Make `module.name` callable from the program as the host function `host`
/// describes: wasm values in, `HostValue`s to the host, its result back out.
fn link_foreign<H: Host + 'static>(
    linker: &mut Linker<State<H>>,
    host: &H,
    module: &str,
    name: &str,
    ty: wasmtime::FuncType,
) -> Result<(), String> {
    let (params, ret) = host
        .signature(module, name)
        .ok_or_else(|| format!("the host provides no function {module}.{name}"))?;
    let (module_name, fn_name) = (module.to_string(), name.to_string());
    linker
        .func_new(
            module,
            name,
            ty,
            move |mut caller: Caller<'_, State<H>>, args, results| {
                let mut raw = args.iter();
                let mut values = Vec::with_capacity(params.len());
                for param in &params {
                    values.push(match param {
                        Boundary::Number => HostValue::Number(next(&mut raw)?.unwrap_f64()),
                        Boundary::Int => HostValue::Int(next(&mut raw)?.unwrap_i64()),
                        Boundary::Bool => HostValue::Bool(next(&mut raw)?.unwrap_i32() != 0),
                        Boundary::Unit => HostValue::Unit,
                        Boundary::Str => {
                            let ptr = next(&mut raw)?.unwrap_i32();
                            HostValue::Str(read_string(&mut caller, ptr)?)
                        }
                        Boundary::Foreign(_) => HostValue::Foreign(next(&mut raw)?.unwrap_i32()),
                    });
                }
                let state = caller.data_mut();
                let returned = state
                    .host
                    .call(&module_name, &fn_name, &values)
                    .map_err(|why| {
                        state.raised = Stop::HostCall;
                        wasmtime::Error::msg(why)
                    })?;
                match (&ret, returned) {
                    (&Boundary::Number, HostValue::Number(x)) => results[0] = Val::F64(x.to_bits()),
                    (&Boundary::Int, HostValue::Int(n)) => results[0] = Val::I64(n),
                    (&Boundary::Bool, HostValue::Bool(b)) => results[0] = Val::I32(b as i32),
                    (&Boundary::Unit, HostValue::Unit) => {}
                    (&Boundary::Foreign(_), HostValue::Foreign(n)) => results[0] = Val::I32(n),
                    (&Boundary::Str, HostValue::Str(text)) => {
                        results[0] = Val::I32(alloc_string(&mut caller, &text)?);
                    }
                    _ => {
                        return Err(wasmtime::Error::msg(format!(
                            "{module_name}.{fn_name} returned a value of the wrong type"
                        )));
                    }
                }
                Ok(())
            },
        )
        .map_err(|e| e.to_string())?;
    Ok(())
}

/// `scene.frame(ptr, len)`: the bytes of the module's memory a frame was
/// encoded into, handed to the host without a copy. A range outside the memory
/// is the program's error, not a panic.
fn link_frame<H: Host + 'static>(linker: &mut Linker<State<H>>, host: &H) -> Result<(), String> {
    host.signature(scene_frame::MODULE, scene_frame::NAME)
        .ok_or("the host provides no function scene.frame")?;
    linker
        .func_wrap(
            scene_frame::MODULE,
            scene_frame::NAME,
            |mut caller: Caller<'_, State<H>>, ptr: i32, len: i32| -> wasmtime::Result<()> {
                let memory = memory(&mut caller)?;
                let (data, state) = memory.data_and_store_mut(&mut caller);
                let (ptr, len) = (ptr as u32 as usize, len as u32 as usize);
                let bytes = ptr
                    .checked_add(len)
                    .and_then(|end| data.get(ptr..end))
                    .ok_or_else(|| wasmtime::Error::msg("frame out of bounds"))?;
                state.host.frame(bytes).map_err(|why| {
                    state.raised = Stop::HostCall;
                    wasmtime::Error::msg(why)
                })
            },
        )
        .map_err(|e| e.to_string())?;
    Ok(())
}

fn next<'a>(args: &mut impl Iterator<Item = &'a Val>) -> wasmtime::Result<&'a Val> {
    args.next()
        .ok_or_else(|| wasmtime::Error::msg("host call with too few arguments"))
}

/// Like `execute`, but also reads the allocator's live-allocation count.
pub fn run(wasm: &[u8]) -> Result<Run, String> {
    run_with_host(wasm, NoHost).map(|(run, _)| run)
}

/// How often a budget's ticker advances the epoch.
const EPOCH_TICK: Duration = Duration::from_millis(5);

/// Says whether the user has asked for the running call to end: a Stop, a newer program or a
/// close. The host changes what this reads and then calls [`Engine::increment_epoch`], and the
/// call traps at its next function entry or loop back-edge.
pub type Interrupted = Arc<dyn Fn() -> bool + Send + Sync>;

/// What may end a call into a guest before it returns. Anything but `Never` needs an
/// [`interruptible`] engine.
#[derive(Clone)]
pub enum Cutoff {
    Never,
    /// A time budget for each call, for goat's own helper programs and never a user's.
    Budget(Duration),
    Request(Interrupted),
}

/// A [`Cutoff`] as a running store holds it.
enum Armed {
    Never,
    Budget(Deadline),
    Request(Interrupted),
}

/// A wall-clock bound on each call into a guest: a thread advances the engine's epoch every
/// [`EPOCH_TICK`] and a call that outlives its ticks traps.
struct Deadline {
    timeout: Duration,
    ticks: u64,
    stop: Arc<AtomicBool>,
}

impl Deadline {
    fn start(engine: &Engine, timeout: Duration) -> Deadline {
        let stop = Arc::new(AtomicBool::new(false));
        let (ticker, halt) = (engine.clone(), Arc::clone(&stop));
        std::thread::spawn(move || {
            // Ticks follow the clock, not a chain of sleeps: each sleep
            // overshoots, and chained overshoots would stretch a deadline of
            // many ticks well past its timeout.
            let started = std::time::Instant::now();
            let mut ticked = 0u32;
            while !halt.load(Ordering::Relaxed) {
                std::thread::sleep(EPOCH_TICK);
                let due = u32::try_from(started.elapsed().as_nanos() / EPOCH_TICK.as_nanos())
                    .unwrap_or(u32::MAX);
                for _ in ticked..due {
                    ticker.increment_epoch();
                }
                ticked = ticked.max(due);
            }
        });
        Deadline {
            timeout,
            ticks: Self::ticks_for(timeout),
            stop,
        }
    }

    /// One extra tick, because the first falls anywhere in the first interval.
    fn ticks_for(timeout: Duration) -> u64 {
        u64::try_from(timeout.as_nanos().div_ceil(EPOCH_TICK.as_nanos()))
            .unwrap_or(u64::MAX)
            .saturating_add(1)
    }

    fn overran(&self) -> String {
        format!(
            "the program ran for more than {} ms",
            self.timeout.as_millis()
        )
    }
}

impl Drop for Deadline {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
    }
}

/// Set what ends the next call. A store on an interruptible engine traps at once until this is
/// set.
fn arm<T>(store: &mut Store<T>, armed: &Armed) {
    match armed {
        Armed::Never => store.set_epoch_deadline(u64::MAX),
        Armed::Budget(deadline) => store.set_epoch_deadline(deadline.ticks),
        Armed::Request(asked) => {
            // In this order, a request made after the check still finds a deadline to pass.
            store.set_epoch_deadline(1);
            if asked() {
                store.set_epoch_deadline(0);
            }
        }
    }
}

fn interrupted(error: &wasmtime::Error) -> bool {
    error.downcast_ref::<Trap>() == Some(&Trap::Interrupt)
}

fn out_of_stack(error: &wasmtime::Error) -> bool {
    error.downcast_ref::<Trap>() == Some(&Trap::StackOverflow)
}

/// The user's source range the module last blamed, from its `goat_site` global.
fn blamed_site<T>(store: &mut Store<State<T>>, instance: &Instance) -> Option<(usize, usize)> {
    let number = instance
        .get_global(&mut *store, "goat_site")?
        .get(&mut *store)
        .i32()?;
    let index = usize::try_from(number).ok()?.checked_sub(1)?;
    store.data().sites.get(index).copied()
}

/// The settings every goat engine needs: tail calls. A host that wants a different runtime, as
/// [`pulley`] does, changes the config before building its engine.
pub fn engine_config() -> Config {
    let mut config = Config::new();
    config.wasm_tail_call(true);
    config.wasm_threads(false);
    config
}

/// Lets a [`Cutoff`] end calls on engines built from `config`.
pub fn interruptible(config: &mut Config) {
    config.epoch_interruption(true);
}

/// [`engine_config`] with wasm threads and shared memories, on Cranelift only: what a module
/// from `goat::Target::WasmThreads` needs to run. Pulley stays unthreaded ([`pulley`]).
pub fn threaded_config() -> Config {
    let mut config = engine_config();
    config.wasm_threads(true).shared_memory(true);
    config
}

/// Whether `GOAT_RUNTIME` picks Pulley, which runs a task to the end when it is spawned.
fn pulley_requested() -> bool {
    std::env::var("GOAT_RUNTIME").as_deref() == Ok("pulley")
}

/// Whether `GOAT_RUNTIME` picks Pulley: a driver compiles for it with `goat::Target::Pulley`.
pub fn pulley_selected() -> bool {
    pulley_requested()
}

/// Whether the engine a default run uses has wasm threads, so a driver can compile a program
/// for it with `goat::Target::WasmThreads` and run it with [`run_to_end`].
pub fn threads_available() -> bool {
    !pulley_requested()
}

fn default_config() -> Result<Config, String> {
    if pulley_requested() {
        let mut config = engine_config();
        pulley(&mut config).map_err(|e| format!("pulley: {e}"))?;
        return Ok(config);
    }
    Ok(threaded_config())
}

fn engine() -> Result<Engine, String> {
    build_engine(&default_config()?)
}

/// An engine built from `config`, which should start from [`engine_config`].
pub fn build_engine(config: &Config) -> Result<Engine, String> {
    Engine::new(config).map_err(|e| format!("engine: {e}"))
}

/// Configure `config` for wasmtime's Pulley interpreter, the way an iOS host
/// must: Pulley needs no executable memory and no signal handlers, so every
/// bounds check is explicit and a 64 MiB reservation with no guard region
/// bounds each memory.
pub fn pulley(config: &mut Config) -> wasmtime::Result<()> {
    config
        .target("pulley64")?
        .signals_based_traps(false)
        .memory_reservation(64 << 20)
        .memory_guard_size(0);
    Ok(())
}

/// The imports every module has: printing and trapping.
fn link_runtime<H: 'static>(engine: &Engine) -> Result<Linker<State<H>>, String> {
    let mut linker: Linker<State<H>> = Linker::new(engine);
    linker
        .func_wrap(
            abi::imports::MODULE,
            RuntimeImport::PrintNumber.name(),
            |mut caller: Caller<'_, State<H>>, x: f64| {
                caller.data_mut().output.write_line(&goat::format_number(x));
            },
        )
        .map_err(|e| e.to_string())?;
    linker
        .func_wrap(
            abi::imports::MODULE,
            RuntimeImport::PrintBool.name(),
            |mut caller: Caller<'_, State<H>>, b: i32| {
                caller
                    .data_mut()
                    .output
                    .write_line(goat::format_bool(b != 0));
            },
        )
        .map_err(|e| e.to_string())?;
    linker
        .func_wrap(
            abi::imports::MODULE,
            RuntimeImport::PrintInt.name(),
            |mut caller: Caller<'_, State<H>>, n: i64| {
                caller.data_mut().output.write_line(&n.to_string());
            },
        )
        .map_err(|e| e.to_string())?;
    linker
        .func_wrap(
            abi::imports::MODULE,
            RuntimeImport::PrintString.name(),
            |mut caller: Caller<'_, State<H>>, ptr: i32| -> wasmtime::Result<()> {
                let text = read_string(&mut caller, ptr)?;
                caller.data_mut().output.write_line(&text);
                Ok(())
            },
        )
        .map_err(|e| e.to_string())?;
    linker
        .func_wrap(
            abi::imports::MODULE,
            RuntimeImport::WriteNumber.name(),
            |mut caller: Caller<'_, State<H>>, x: f64| {
                caller
                    .data_mut()
                    .output
                    .line
                    .push_str(&goat::format_number(x));
            },
        )
        .map_err(|e| e.to_string())?;
    linker
        .func_wrap(
            abi::imports::MODULE,
            RuntimeImport::WriteInt.name(),
            |mut caller: Caller<'_, State<H>>, n: i64| {
                caller.data_mut().output.line.push_str(&n.to_string());
            },
        )
        .map_err(|e| e.to_string())?;
    linker
        .func_wrap(
            abi::imports::MODULE,
            RuntimeImport::WriteString.name(),
            |mut caller: Caller<'_, State<H>>, ptr: i32| -> wasmtime::Result<()> {
                let text = read_string(&mut caller, ptr)?;
                caller.data_mut().output.line.push_str(&text);
                Ok(())
            },
        )
        .map_err(|e| e.to_string())?;
    linker
        .func_wrap(
            abi::imports::MODULE,
            RuntimeImport::WriteEnd.name(),
            |mut caller: Caller<'_, State<H>>| {
                caller.data_mut().output.finish();
            },
        )
        .map_err(|e| e.to_string())?;
    linker
        .func_wrap(
            abi::imports::MODULE,
            RuntimeImport::Trap.name(),
            |mut caller: Caller<'_, State<H>>, ptr: i32| -> wasmtime::Result<()> {
                let message = read_string(&mut caller, ptr)?;
                Err(stop(&mut caller, message))
            },
        )
        .map_err(|e| e.to_string())?;
    link_rc(&mut linker)?;
    Ok(linker)
}

/// The one lock every locked count takes. It guards nothing but a single read or read-modify-write
/// of a count word and is never held across another lock or a call into wasm, so it is the leaf of
/// the lock order. A process-wide lock also covers hosts that share a memory between stores.
static RC_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Runs `f` on the count word of `object` in the module's memory, under [`RC_LOCK`].
fn with_count<T, R>(
    caller: &mut Caller<'_, T>,
    memory: wasmtime::Memory,
    object: i32,
    f: impl FnOnce(u32) -> (u32, R),
) -> wasmtime::Result<R> {
    let at = (object as u32 as usize)
        .checked_add(STR_RC)
        .ok_or_else(|| wasmtime::Error::msg("reference count out of range"))?;
    let _held = RC_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let word: &mut [u8; 4] = memory
        .data_mut(&mut *caller)
        .get_mut(at..at + 4)
        .and_then(|b| b.try_into().ok())
        .ok_or_else(|| wasmtime::Error::msg("reference count out of range"))?;
    let (new, result) = f(u32::from_le_bytes(*word));
    *word = new.to_le_bytes();
    Ok(result)
}

/// The mutex-taking count routines a Pulley-profile module imports ([`abi::imports::rc`]).
fn link_rc<H: 'static>(linker: &mut Linker<State<H>>) -> Result<(), String> {
    // A Pulley program makes one of these calls for every count it reads or changes, and looking
    // the memory up by name would be a large part of each. A linker instantiates one module, so
    // the memory found on the first call is the only one these routines will ever see.
    let found = Arc::new(OnceLock::new());
    let find = move |caller: &mut Caller<'_, State<H>>| -> wasmtime::Result<wasmtime::Memory> {
        match found.get() {
            Some(&kept) => Ok(kept),
            None => {
                let first = memory(caller)?;
                Ok(*found.get_or_init(|| first))
            }
        }
    };
    let rmw = |sub: bool| {
        let find = find.clone();
        move |mut caller: Caller<'_, State<H>>, object: i32, by: i32| {
            let memory = find(&mut caller)?;
            with_count(&mut caller, memory, object, |old| {
                let new = if sub {
                    old.wrapping_sub(by as u32)
                } else {
                    old.wrapping_add(by as u32)
                };
                (new, old as i32)
            })
        }
    };
    linker
        .func_wrap(abi::imports::rc::MODULE, abi::imports::rc::ADD, rmw(false))
        .map_err(|e| e.to_string())?;
    linker
        .func_wrap(abi::imports::rc::MODULE, abi::imports::rc::SUB, rmw(true))
        .map_err(|e| e.to_string())?;
    linker
        .func_wrap(
            abi::imports::rc::MODULE,
            abi::imports::rc::LOAD,
            move |mut caller: Caller<'_, State<H>>, object: i32| {
                let memory = find(&mut caller)?;
                with_count(&mut caller, memory, object, |count| (count, count as i32))
            },
        )
        .map_err(|e| e.to_string())?;
    Ok(())
}

/// Records that the program stopped with `message`, blaming the user's call the module last
/// named, and gives the error that unwinds the guest.
fn stop<H>(caller: &mut Caller<'_, State<H>>, message: String) -> wasmtime::Error {
    let site = caller
        .get_export("goat_site")
        .and_then(|e| e.into_global())
        .and_then(|g| g.get(&mut *caller).i32())
        .and_then(|n| usize::try_from(n).ok()?.checked_sub(1))
        .and_then(|n| caller.data().sites.get(n).copied());
    caller.data_mut().raised = Stop::Program;
    caller.data_mut().stopped = Some(Stopped {
        message: message.clone(),
        site,
    });
    wasmtime::Error::msg(message)
}

/// What `module` imports from the host, answered from `host`.
fn link<H: Host + 'static>(
    engine: &Engine,
    module: &Module,
    host: &H,
) -> Result<Linker<State<H>>, String> {
    let mut linker = link_runtime(engine)?;
    for import in module.imports() {
        let (module_name, name) = (import.module(), import.name());
        if let (false, ExternType::Func(ty)) = (module_name == "goat", import.ty()) {
            if (module_name, name) == (scene_frame::MODULE, scene_frame::NAME) {
                link_frame(&mut linker, host)?;
            } else {
                link_foreign(&mut linker, host, module_name, name, ty)?;
            }
        }
    }

    Ok(linker)
}

/// The memory and allocator state a reloadable module imports. Every module
/// run over the same `Hosted` shares one heap, so objects one allocated are
/// valid in the next.
#[derive(Clone, Copy)]
struct Hosted {
    memory: wasmtime::Memory,
    heap: wasmtime::Global,
    live: wasmtime::Global,
}

impl Hosted {
    fn new<T>(store: &mut Store<T>) -> Result<Hosted, String> {
        let ty = wasmtime::MemoryType::new(1, None).map_err(|e| e.to_string())?;
        let memory = wasmtime::Memory::new(&mut *store, ty).map_err(|e| e.to_string())?;
        let mut cell = |init: u32| {
            let ty = wasmtime::GlobalType::new(wasmtime::ValType::I32, wasmtime::Mutability::Var);
            wasmtime::Global::new(&mut *store, ty, Val::I32(init as i32)).map_err(|e| e.to_string())
        };
        Ok(Hosted {
            heap: cell(goat_wasm::HOSTED_HEAP_START)?,
            live: cell(0)?,
            memory,
        })
    }

    fn define<T>(&self, linker: &mut Linker<T>, store: &Store<T>) -> Result<(), String> {
        let mut define = |name: &str, item: wasmtime::Extern| {
            linker
                .define(store, "goat", name, item)
                .map(|_| ())
                .map_err(|e| e.to_string())
        };
        define("memory", self.memory.into())?;
        define("heap", self.heap.into())?;
        define("live", self.live.into())
    }
}

fn imports_memory(module: &Module) -> bool {
    module
        .imports()
        .any(|i| i.module() == "goat" && i.name() == "memory")
}

fn load(engine: &Engine, wasm: &[u8]) -> Result<Module, String> {
    Module::new(engine, wasm).map_err(|e| format!("invalid module: {e}"))
}

/// Instantiate `module` in `store`, over the shared heap in `hosted` if it
/// imports one, which is made on first need.
fn instantiate_in<H: Host + 'static>(
    store: &mut Store<State<H>>,
    module: &Module,
    hosted: &mut Option<Hosted>,
) -> Result<Instance, String> {
    let mut linker = link(store.engine(), module, &store.data().host)?;
    at_spawn::define(&mut linker, module)?;
    if imports_memory(module) {
        let shared = match *hosted {
            Some(shared) => shared,
            None => *hosted.insert(Hosted::new(store)?),
        };
        shared.define(&mut linker, store)?;
    }
    linker
        .instantiate(&mut *store, module)
        .map_err(|e| format!("instantiate: {e}"))
}

/// A module instantiated with its imports answered from `host`.
fn instantiate<H: Host + 'static>(
    engine: &Engine,
    wasm: &[u8],
    host: H,
    cutoff: Cutoff,
    heap_limit: Option<usize>,
) -> Result<Guest<H>, String> {
    let module = load(engine, wasm)?;
    instantiate_loaded(engine, &module, wasm, host, cutoff, heap_limit)
}

fn instantiate_loaded<H: Host + 'static>(
    engine: &Engine,
    module: &Module,
    wasm: &[u8],
    host: H,
    cutoff: Cutoff,
    heap_limit: Option<usize>,
) -> Result<Guest<H>, String> {
    let mut store = Store::new(
        engine,
        State {
            output: Output::default(),
            host,
            sites: abi::sites::in_module(wasm),
            stopped: None,
            raised: Stop::Program,
            heap: HeapLimit::new(heap_limit),
            tasks: Caught::default(),
            link: None,
            silent: false,
        },
    );
    store.limiter(|state| &mut state.heap);
    let armed = match cutoff {
        Cutoff::Never => Armed::Never,
        Cutoff::Budget(timeout) => Armed::Budget(Deadline::start(engine, timeout)),
        Cutoff::Request(asked) => {
            let request = Arc::clone(&asked);
            store.epoch_deadline_callback(move |_| {
                if request() {
                    Err(Trap::Interrupt.into())
                } else {
                    Ok(UpdateDeadline::Continue(1))
                }
            });
            Armed::Request(asked)
        }
    };
    arm(&mut store, &armed);
    let mut hosted = None;
    let instance = instantiate_in(&mut store, module, &mut hosted)?;
    Ok(Guest {
        store,
        instance,
        hosted,
        armed,
        halted: None,
    })
}

/// Like `run`, answering the program's `foreign` calls from `host`, which
/// comes back so a test can read what it recorded.
pub fn run_with_host<H: Host + 'static>(wasm: &[u8], host: H) -> Result<(Run, H), String> {
    let finished = run_to_end(wasm, host)?;
    match finished.result {
        Ok(live_allocs) => Ok((
            Run {
                printed: finished.printed,
                live_allocs,
            },
            finished.host,
        )),
        Err(stopped) => Err(format!("trap: {}", stopped.message)),
    }
}

/// Like `run_with_host`, but a halt keeps what the program printed before it,
/// including a line it had started, and says where the user's code was.
pub fn run_to_end<H: Host + 'static>(wasm: &[u8], host: H) -> Result<Finished<H>, String> {
    run_to_end_in(&engine()?, wasm, host, None, None)
}

/// Like `run_to_end`, on `engine` rather than a default one, ending early once
/// `interrupted` says so (which needs an [`interruptible`] engine and an
/// unthreaded module), and with no memory growing past `heap_limit` bytes.
pub fn run_to_end_in<H: Host + 'static>(
    engine: &Engine,
    wasm: &[u8],
    host: H,
    interrupted: Option<Interrupted>,
    heap_limit: Option<usize>,
) -> Result<Finished<H>, String> {
    run_in(
        engine,
        wasm,
        host,
        (interrupted, heap_limit),
        Schedule::requested(),
    )
}

/// Like [`run_to_end`] for a threaded module (`goat::Target::WasmThreads`) whose tasks run one at
/// a time in a fixed order, as `GOAT_DETERMINISTIC=1` makes them, so what it prints repeats run
/// for run. A module that is not threaded runs as it always does.
pub fn run_to_end_deterministic<H: Host + 'static>(
    wasm: &[u8],
    host: H,
) -> Result<Finished<H>, String> {
    run_to_end_scheduled(wasm, host, Schedule::Deterministic)
}

/// Like [`run_to_end`], with a threaded module's tasks taking turns as `schedule` says rather
/// than as `GOAT_DETERMINISTIC` and `GOAT_THREADS` ask. It runs on the threaded Cranelift engine
/// whatever `GOAT_RUNTIME` says, since Pulley cannot load a threaded module.
pub fn run_to_end_scheduled<H: Host + 'static>(
    wasm: &[u8],
    host: H,
    schedule: Schedule,
) -> Result<Finished<H>, String> {
    let engine = build_engine(&threaded_config())?;
    run_in(&engine, wasm, host, (None, None), schedule)
}

fn run_in<H: Host + 'static>(
    engine: &Engine,
    wasm: &[u8],
    host: H,
    (interrupted, heap_limit): (Option<Interrupted>, Option<usize>),
    schedule: Schedule,
) -> Result<Finished<H>, String> {
    let module = load(engine, wasm)?;
    if threads::is_threaded(&module) {
        if interrupted.is_some() {
            return Err("a threaded module cannot be interrupted".into());
        }
        let stack = threads::TASK_STACK_BYTES;
        return threads::run(engine, &module, wasm, host, heap_limit, schedule, stack);
    }
    let cutoff = interrupted.map_or(Cutoff::Never, Cutoff::Request);
    let Guest {
        mut store,
        instance,
        armed,
        ..
    } = instantiate_loaded(engine, &module, wasm, host, cutoff, heap_limit)?;
    let entry = instance
        .get_typed_func::<(), ()>(&mut store, "goat_entry")
        .map_err(|e| format!("missing entry point: {e}"))?;
    let result = match entry.call(&mut store, ()) {
        Ok(()) => match store.data().tasks.unheard() {
            Some(unheard) => Err(unheard.clone()),
            None => {
                arm(&mut store, &armed);
                Ok(instance
                    .get_typed_func::<(), u32>(&mut store, "goat_live_allocs")
                    .and_then(|live| live.call(&mut store, ()))
                    .map_err(|e| format!("goat_live_allocs: {e}"))?)
            }
        },
        Err(error) => Err(stopped_by(&mut store, &instance, &error)),
    };
    let State {
        mut output, host, ..
    } = store.into_data();
    if result.is_err() && !output.line.is_empty() {
        output.finish();
    }
    Ok(Finished {
        printed: output.lines,
        host,
        result,
    })
}

/// What stopped a call that failed with `error`.
fn stopped_by<H>(
    store: &mut Store<State<H>>,
    instance: &Instance,
    error: &wasmtime::Error,
) -> Stopped {
    match store.data_mut().stopped.take() {
        Some(stopped) => stopped,
        None if store.data().heap.exhausted => Stopped {
            message: OUT_OF_MEMORY.into(),
            site: blamed_site(store, instance),
        },
        None if out_of_stack(error) => Stopped {
            message: goat_wasm::STACK_OVERFLOW.into(),
            site: blamed_site(store, instance),
        },
        None => Stopped {
            message: format!("{error:#}"),
            site: None,
        },
    }
}

/// An interactive module as its host holds it: instantiated once, then driven
/// through its exports.
pub struct Guest<H: Host + 'static> {
    store: Store<State<H>>,
    instance: Instance,
    /// Set when the module imports its heap, which a later module can then
    /// share.
    hosted: Option<Hosted>,
    armed: Armed,
    /// What the last failed call stopped with.
    halted: Option<Stopped>,
}

impl<H: Host + 'static> Guest<H> {
    pub fn new(wasm: &[u8], host: H) -> Result<Guest<H>, String> {
        instantiate(&engine()?, wasm, host, Cutoff::Never, None)
    }

    /// Like `new`, but each call into the guest is stopped with a trap once it
    /// has run longer than `timeout`: a budget for goat's own helper programs.
    pub fn with_timeout(wasm: &[u8], host: H, timeout: Duration) -> Result<Guest<H>, String> {
        let mut config = default_config()?;
        interruptible(&mut config);
        let engine = build_engine(&config)?;
        instantiate(&engine, wasm, host, Cutoff::Budget(timeout), None)
    }

    /// Like `new`, on `engine` rather than a default one, with `cutoff` able to
    /// end each call, and with no memory growing past `heap_limit` bytes. This
    /// is how a host picks the runtime, as [`pulley`] does.
    pub fn in_engine(
        engine: &Engine,
        wasm: &[u8],
        host: H,
        cutoff: Cutoff,
        heap_limit: Option<usize>,
    ) -> Result<Guest<H>, String> {
        instantiate(engine, wasm, host, cutoff, heap_limit)
    }

    /// The lines the program has finished printing since the last call.
    pub fn take_output(&mut self) -> Vec<String> {
        std::mem::take(&mut self.store.data_mut().output.lines)
    }

    /// Instantiate a recompiled `wasm` over this guest's heap without making
    /// it the current instance. Both it and the running module must import
    /// their heap, as `Target::Reloadable` makes them.
    fn spawn(&mut self, wasm: &[u8]) -> Result<Instance, String> {
        let module = load(self.store.engine(), wasm)?;
        if self.hosted.is_none() || !imports_memory(&module) {
            return Err("only modules compiled for Target::Reloadable can be reloaded".into());
        }
        arm(&mut self.store, &self.armed);
        instantiate_in(&mut self.store, &module, &mut self.hosted)
    }

    /// Forget every object in the shared heap: zero the allocator's free
    /// lists, rewind its bump pointer and clear the live count. Only a host
    /// that has abandoned every instance over the heap may call this.
    fn reset_heap(&mut self) -> Result<(), String> {
        let hosted = self.hosted.ok_or("this module owns its heap")?;
        let tables = goat_wasm::DATA_BASE as usize..goat_wasm::HOSTED_HEAP_START as usize;
        hosted.memory.data_mut(&mut self.store)[tables].fill(0);
        let set = |global: wasmtime::Global, store: &mut Store<State<H>>, value: u32| {
            global
                .set(store, Val::I32(value as i32))
                .map_err(|e| e.to_string())
        };
        set(hosted.heap, &mut self.store, goat_wasm::HOSTED_HEAP_START)?;
        set(hosted.live, &mut self.store, 0)
    }

    /// Run `f` with `instance` as the current one, then put the current one
    /// back.
    fn on<R>(&mut self, instance: Instance, f: impl FnOnce(&mut Self) -> R) -> R {
        let current = std::mem::replace(&mut self.instance, instance);
        let result = f(self);
        self.instance = current;
        result
    }

    /// The parts of the reason the last `goat_refresh` gave up, read out of
    /// the module's memory.
    fn reason(&mut self) -> ResetReason {
        let mut parts = Vec::new();
        while let Ok(at) = self.call::<_, u32>("goat_reason_part", parts.len() as u32) {
            let text = self.read_string(at).unwrap_or_default();
            if at == 0 || text.is_empty() {
                break;
            }
            parts.push(text);
        }
        ResetReason::of(parts)
    }

    /// The text of the goat string at `at`.
    fn read_string(&mut self, at: u32) -> Result<String, String> {
        let len = self.read(at as usize + STR_LEN, 4)?;
        let len = u32::from_le_bytes([len[0], len[1], len[2], len[3]]) as usize;
        let bytes = self.read(at as usize + STR_BYTES, len)?;
        Ok(String::from_utf8_lossy(&bytes).into_owned())
    }

    /// Call the export `name`; a trap is an error, and so is the call's
    /// [`Cutoff`] ending it.
    pub fn call<P: wasmtime::WasmParams, R: wasmtime::WasmResults>(
        &mut self,
        name: &str,
        args: P,
    ) -> Result<R, String> {
        let func = self
            .instance
            .get_typed_func::<P, R>(&mut self.store, name)
            .map_err(|e| format!("{name}: {e}"))?;
        arm(&mut self.store, &self.armed);
        self.store.data_mut().tasks.resume();
        func.call(&mut self.store, args)
            .map_err(|error| self.trapped(name, &error))
    }

    /// Call the export `name`, whose one result is an `i32`, with arguments
    /// whose types are only known at run time, as an event constructor's are.
    pub fn call_values(&mut self, name: &str, args: &[Val]) -> Result<i32, String> {
        let func = self
            .instance
            .get_func(&mut self.store, name)
            .ok_or_else(|| format!("{name}: no such export"))?;
        let mut results = [Val::I32(0)];
        arm(&mut self.store, &self.armed);
        self.store.data_mut().tasks.resume();
        func.call(&mut self.store, args, &mut results)
            .map_err(|error| self.trapped(name, &error))?;
        results[0]
            .i32()
            .ok_or_else(|| format!("{name} does not return an i32"))
    }

    /// Why a call to `name` failed.
    fn trapped(&mut self, name: &str, error: &wasmtime::Error) -> String {
        let stopped = stopped_by(&mut self.store, &self.instance, error);
        let report = match &self.armed {
            Armed::Budget(deadline) if interrupted(error) => {
                format!("{name} stopped: {}", deadline.overran())
            }
            _ if self.store.data().heap.exhausted => format!("{name} trapped: {OUT_OF_MEMORY}"),
            _ if out_of_stack(error) => {
                format!("{name} trapped: {}", goat_wasm::STACK_OVERFLOW)
            }
            _ => format!("{name} trapped: {}", stopped.message),
        };
        self.halted = Some(stopped);
        report
    }

    pub fn exports(&mut self) -> Vec<String> {
        self.instance
            .exports(&mut self.store)
            .map(|e| e.name().to_string())
            .collect()
    }

    /// A goat string holding `text`, owned by the caller (count 1), as the
    /// host hands one to an event constructor.
    pub fn string(&mut self, text: &str) -> Result<i32, String> {
        let len = u32::try_from(text.len()).map_err(|_| "string too long".to_string())?;
        let ptr: u32 = self.call("goat_alloc", STR_BYTES as u32 + len)?;
        let memory = self
            .instance
            .get_memory(&mut self.store, "memory")
            .ok_or("module exports no memory")?;
        let at = ptr as usize;
        memory
            .write(&mut self.store, at + STR_LEN, &len.to_le_bytes())
            .and_then(|()| memory.write(&mut self.store, at + STR_BYTES, text.as_bytes()))
            .map_err(|e| e.to_string())?;
        Ok(ptr as i32)
    }

    /// `len` bytes of the module's memory at `at`.
    pub fn read(&mut self, at: usize, len: usize) -> Result<Vec<u8>, String> {
        let memory = self
            .instance
            .get_memory(&mut self.store, "memory")
            .ok_or("module exports no memory")?;
        let mut bytes = vec![0; len];
        memory
            .read(&self.store, at, &mut bytes)
            .map_err(|e| e.to_string())?;
        Ok(bytes)
    }

    pub fn live_allocs(&mut self) -> Result<u32, String> {
        self.call("goat_live_allocs", ())
    }

    /// The allocator's high-water mark: the address the heap has grown to,
    /// which freed blocks never lower. A module that owns its heap has none
    /// the host can read.
    pub fn heap_end(&mut self) -> Result<u32, String> {
        let hosted = self.hosted.ok_or("this module owns its heap")?;
        hosted
            .heap
            .get(&mut self.store)
            .i32()
            .map(|end| end as u32)
            .ok_or_else(|| "the heap pointer is not an i32".to_string())
    }

    pub fn host_mut(&mut self) -> &mut H {
        &mut self.store.data_mut().host
    }

    pub fn into_host(self) -> H {
        self.store.into_data().host
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TAIL_LOOP: &str = r#"(module
        (func $spin (param i64) (return_call $spin (i64.add (local.get 0) (i64.const 1))))
        (func (export "run") (call $spin (i64.const 0))))"#;

    #[test]
    fn an_epoch_stops_a_tail_call_loop_on_the_pulley_interpreter() {
        let mut config = Config::new();
        config.wasm_tail_call(true).epoch_interruption(true);
        pulley(&mut config).unwrap();
        let engine = Engine::new(&config).unwrap();
        assert!(engine.is_pulley());
        let module = Module::new(&engine, wat::parse_str(TAIL_LOOP).unwrap()).unwrap();
        let mut store = Store::new(&engine, ());
        store.set_epoch_deadline(1);
        let instance = Instance::new(&mut store, &module, &[]).unwrap();
        let run = instance
            .get_typed_func::<(), ()>(&mut store, "run")
            .unwrap();
        let ticker = engine.clone();
        std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(100));
            ticker.increment_epoch();
        });
        let started = std::time::Instant::now();
        let error = run.call(&mut store, ()).unwrap_err();
        assert!(interrupted(&error), "{error:#}");
        assert!(started.elapsed() < Duration::from_secs(5));
    }

    #[test]
    fn the_pulley_lane_selects_the_interpreter() {
        let selected = std::env::var("GOAT_RUNTIME").as_deref() == Ok("pulley");
        assert_eq!(engine().unwrap().is_pulley(), selected);
    }
}
