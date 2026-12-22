//! Compiles emitted `.ll` into a shared library with clang, loads it, and runs
//! its `goat_main` against a Rust [`Host`]. Every library is its own `dlopen`
//! scope, so any number can be loaded and run side by side in one process, each
//! call with its own instance and host.
//!
//! A trap must leave generated code without returning into it. This driver
//! links a small C shim whose `goat_shim_trap` is the table's trap entry: it
//! `longjmp`s back to `goat_shim_guard`, which reports the message. Every call
//! into generated code runs under that guard.

use goat::Host;
use goat_native::abi::{
    Ctx, DEFAULT_HEAP_BYTES, GoatHost, GoatInstance, HOST_VERSION, INSTANCE_VERSION, Instance,
};
use goat_native::adapter::Adapter;
use goat_native::tasks::{Role, TaskLink, Tasks};
use goat_native::thread::Thunk;
use libloading::Library as Dylib;
use std::ffi::c_void;
use std::fmt;
use std::mem::ManuallyDrop;
use std::path::Path;
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;
use tempfile::TempDir;

const SHIM: &str = r#"
#include <setjmp.h>
#include <stdint.h>

typedef struct {
    jmp_buf env;
    const uint8_t *message;
    uint64_t len;
} frame;

static _Thread_local frame *current;

void goat_shim_trap(void *ctx, const uint8_t *message, uint64_t len) {
    (void)ctx;
    current->message = message;
    current->len = len;
    longjmp(current->env, 1);
}

typedef void (*body)(void *);

int32_t goat_shim_guard(body run, void *arg, const uint8_t **message, uint64_t *len) {
    frame mine = {.message = 0, .len = 0};
    frame *outer = current;
    current = &mine;
    int32_t trapped = 1;
    if (setjmp(mine.env) == 0) {
        run(arg);
        trapped = 0;
    }
    current = outer;
    *message = mine.message;
    *len = mine.len;
    return trapped;
}
"#;

#[derive(Debug)]
pub enum NativeError {
    /// `clang` is not installed (or `$CLANG` names nothing runnable).
    NoClang(String),
    Clang(String),
    Load(String),
    /// The generated code refused the table or the instance as too old.
    Version {
        what: &'static str,
        found: u32,
        wanted: u32,
    },
    /// The instance trapped on an earlier run and was not reset.
    DeadInstance,
}

impl fmt::Display for NativeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NativeError::NoClang(why) => write!(f, "clang is not available: {why}"),
            NativeError::Clang(stderr) => write!(f, "clang failed:\n{stderr}"),
            NativeError::Load(why) => write!(f, "cannot load the compiled program: {why}"),
            NativeError::Version {
                what,
                found,
                wanted,
            } => write!(
                f,
                "the program needs {what} version {wanted} or later, but was given {found}"
            ),
            NativeError::DeadInstance => write!(
                f,
                "the instance trapped, so it cannot run again until it is reset"
            ),
        }
    }
}

impl std::error::Error for NativeError {}

/// Why a program halted, and the source range to blame when it came from code
/// the user wrote.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stopped {
    pub message: String,
    pub site: Option<(usize, usize)>,
}

impl Stopped {
    /// The report `goat run` prints for a halt in `source`: `trap: 2:1:
    /// message` and the line it names (`goat::render_trap`).
    pub fn render(&self, source: &str) -> String {
        goat::render_trap(source, &self.message, self.site)
    }
}

/// What one run left behind.
pub struct Run<H> {
    pub printed: Vec<String>,
    pub host: H,
    /// The heap blocks still allocated after a clean finish.
    pub live_allocs: u32,
    /// The allocations the program made, freed or not.
    pub allocations: u64,
    pub result: Result<(), Stopped>,
}

/// The table and instance versions a run presents; the defaults are the
/// emitter's own.
#[derive(Clone, Copy)]
pub struct Versions {
    pub host: u32,
    pub instance: u32,
}

impl Default for Versions {
    fn default() -> Versions {
        Versions {
            host: HOST_VERSION,
            instance: INSTANCE_VERSION,
        }
    }
}

type Main = unsafe extern "C" fn(*const GoatHost, Ctx, *mut GoatInstance) -> i32;
type Body = unsafe extern "C" fn(*mut c_void);
type Guard = unsafe extern "C" fn(Body, *mut c_void, *mut *const u8, *mut u64) -> i32;
pub(crate) type Trap = unsafe extern "C" fn(Ctx, *const u8, u64) -> !;

/// A compiled program, loaded.
pub struct Library {
    dylib: ManuallyDrop<Dylib>,
    pinned: Arc<AtomicBool>,
    deterministic: bool,
    threads: Option<usize>,
}

/// How long a stopped program's tasks get to park before the library stays mapped for them.
pub(crate) const QUIESCE_BOUND: Duration = Duration::from_secs(2);

impl Library {
    /// A handle that keeps this library mapped once set, for a task thread still running its code.
    pub(crate) fn pin(&self) -> Arc<AtomicBool> {
        self.pinned.clone()
    }
}

impl Drop for Library {
    fn drop(&mut self) {
        if !self.pinned.load(Ordering::Acquire) {
            // SAFETY: the field is dropped here and nowhere else.
            unsafe { ManuallyDrop::drop(&mut self.dylib) };
        }
    }
}

/// A call to run under the shim's guard, and what it returned.
struct Call<F, R> {
    run: Option<F>,
    result: Option<R>,
}

unsafe extern "C" fn body<F: FnOnce() -> R, R>(arg: *mut c_void) {
    // SAFETY: `arg` is the `Call` that `Library::guarded` holds on its stack
    // for the length of the guarded call.
    let call = unsafe { &mut *arg.cast::<Call<F, R>>() };
    let run = call.run.take().expect("the guarded call runs once");
    call.result = Some(run());
}

/// The clang to run: `$CLANG`, or the one on `PATH`.
pub fn clang() -> String {
    std::env::var("CLANG").unwrap_or_else(|_| "clang".to_string())
}

/// Whether [`Library::build`] can work here.
pub fn clang_available() -> bool {
    Command::new(clang())
        .arg("--version")
        .output()
        .is_ok_and(|out| out.status.success())
}

impl Library {
    /// Compiles `ll`, textual LLVM IR from `goat_llvm`, and loads the result.
    pub fn build(ll: &str) -> Result<Library, NativeError> {
        Self::build_with(ll, &[])
    }

    /// Like [`Library::build`], passing `flags` (such as `-O2`) to clang.
    pub fn build_with(ll: &str, flags: &[&str]) -> Result<Library, NativeError> {
        let dir = TempDir::new().map_err(|e| NativeError::Clang(e.to_string()))?;
        let (ll_path, shim_path) = (dir.path().join("program.ll"), dir.path().join("shim.c"));
        let output = dir.path().join(if cfg!(target_os = "macos") {
            "program.dylib"
        } else {
            "program.so"
        });
        for (path, text) in [(&ll_path, ll), (&shim_path, SHIM)] {
            std::fs::write(path, text).map_err(|e| NativeError::Clang(e.to_string()))?;
        }
        let out = Command::new(clang())
            .args(["-shared", "-fPIC"])
            .args(flags)
            .args(["-x", "ir"])
            .arg(&ll_path)
            .args(["-x", "c"])
            .arg(&shim_path)
            .arg("-lm")
            .arg("-o")
            .arg(&output)
            .output()
            .map_err(|e| NativeError::NoClang(e.to_string()))?;
        if !out.status.success() {
            return Err(NativeError::Clang(
                String::from_utf8_lossy(&out.stderr).into_owned(),
            ));
        }
        Self::load(&output)
    }

    fn load(path: &Path) -> Result<Library, NativeError> {
        // SAFETY: the library is the code this crate just built: it runs no
        // constructor beyond the C runtime's.
        let dylib = unsafe { Dylib::new(path) }.map_err(|e| NativeError::Load(e.to_string()))?;
        Ok(Library {
            dylib: ManuallyDrop::new(dylib),
            pinned: Arc::new(AtomicBool::new(false)),
            deterministic: Tasks::deterministic_requested(),
            threads: Tasks::threads_requested(),
        })
    }

    /// Runs the program's tasks one at a time in a fixed order, as `GOAT_DETERMINISTIC=1` does.
    pub fn deterministic(mut self) -> Library {
        self.deterministic = true;
        self
    }

    /// Lets at most `limit` of the program's threads compute at once, as `GOAT_THREADS=limit`
    /// does. The deterministic scheduler, which runs one at a time, takes precedence.
    pub fn threads(mut self, limit: usize) -> Library {
        self.threads = Some(limit);
        self
    }

    /// Runs `goat_main` against `host`.
    pub fn run<H: Host>(&self, host: H) -> Result<Run<H>, NativeError> {
        self.run_versioned(host, Versions::default())
    }

    /// Like [`run`](Self::run), presenting the versions in `versions`.
    pub fn run_versioned<H: Host>(
        &self,
        host: H,
        versions: Versions,
    ) -> Result<Run<H>, NativeError> {
        let mut instance = Instance::new(DEFAULT_HEAP_BYTES);
        instance.set_version(versions.instance);
        self.run_in(&mut instance, host, versions.host)
    }

    /// Runs `goat_main` in `instance`, which a host may reuse across runs while
    /// it stays alive. A trap kills it ([`Instance::is_dead`]); running a dead
    /// instance is refused with [`NativeError::DeadInstance`] until
    /// [`Instance::reset`].
    pub fn run_in<H: Host>(
        &self,
        instance: &mut Instance,
        host: H,
        host_version: u32,
    ) -> Result<Run<H>, NativeError> {
        if instance.is_dead() {
            return Err(NativeError::DeadInstance);
        }
        let versions = Versions {
            host: host_version,
            instance: instance.version(),
        };
        // SAFETY: the shim and the emitter define these symbols with these
        // types, and the copies die before `self` does.
        let (main, trap): (Main, Trap) =
            unsafe { (self.symbol("goat_main")?, self.symbol("goat_shim_trap")?) };
        // A program that spawns exports the entry a thread starts a task at.
        // SAFETY: the emitter defines `goat_task_main` as a `Thunk`.
        let thunk = unsafe { self.symbol::<Thunk>("goat_task_main") }.ok();
        let mut tasks = Tasks::new(instance, thunk);
        if self.deterministic {
            tasks = tasks.deterministic();
        } else if let Some(limit) = self.threads {
            tasks = tasks.thread_limit(limit);
        }
        let tasks = Arc::new(tasks);
        let mut adapter = Adapter::new(host, trap).with_tasks(TaskLink {
            shared: tasks.clone(),
            role: Role::Root,
        });
        let mut table = adapter.table();
        table.version = versions.host;
        let ctx = adapter.ctx();
        instance.set_stack_limit(goat_native::stack::limit());
        let raw = instance.as_ptr();
        tasks.enter_root();
        // SAFETY: the table, the context and the instance outlive the call, and
        // the guard returns here whether the program finishes or traps.
        let outcome = self.guarded(|| unsafe { main(&table, ctx, raw) })?;
        let result = match outcome {
            Ok(0) => Ok(()),
            Ok(1) => {
                return Err(NativeError::Version {
                    what: "goat_host",
                    found: versions.host,
                    wanted: HOST_VERSION,
                });
            }
            Ok(2) => {
                return Err(NativeError::Version {
                    what: "goat_instance",
                    found: versions.instance,
                    wanted: INSTANCE_VERSION,
                });
            }
            Ok(_) => Ok(()),
            Err(message) => {
                instance.mark_dead();
                let message = String::from_utf8_lossy(&message).into_owned();
                tasks.abandon(&message);
                Err(Stopped {
                    message,
                    site: instance.site(),
                })
            }
        };
        // Tasks the root left running finish, or end stuck on each other, before the run's
        // leftovers are counted; a task nobody held that trapped stops a run that finished.
        let result = if result.is_ok() {
            tasks.leave_root();
            match tasks.settle() {
                Some(message) => Err(Stopped {
                    message,
                    site: None,
                }),
                None => Ok(()),
            }
        } else {
            result
        };
        // The caller may unload the library once this returns, so no task may still be running
        // its code; one that will not park in time keeps the library mapped for good.
        if !tasks.quiesce_for(QUIESCE_BOUND) {
            self.pinned.store(true, Ordering::Release);
        }
        Ok(Run {
            printed: adapter.take_lines(),
            live_allocs: tasks.live_blocks(instance),
            allocations: instance.allocations(),
            host: adapter.host,
            result,
        })
    }

    /// The function exported (or the table of the shim) as `name`.
    ///
    /// # Safety
    ///
    /// `T` must be the type the symbol really has, and the copy must not
    /// outlive this library.
    pub unsafe fn symbol<T: Copy>(&self, name: &str) -> Result<T, NativeError> {
        // SAFETY: the caller upholds this function's contract.
        unsafe { self.dylib.get::<T>(name.as_bytes()) }
            .map(|symbol| *symbol)
            .map_err(|e| NativeError::Load(e.to_string()))
    }

    /// Runs `run` where a trap can leave it: `Ok` with its result, or `Err`
    /// with the message of the trap that ended it.
    pub(crate) fn guarded<F: FnOnce() -> R, R>(
        &self,
        run: F,
    ) -> Result<Result<R, Vec<u8>>, NativeError> {
        // SAFETY: the shim defines `goat_shim_guard` as a `Guard`.
        let guard: Guard = unsafe { self.symbol("goat_shim_guard")? };
        let mut call = Call {
            run: Some(run),
            result: None,
        };
        let (mut message, mut len) = (std::ptr::null(), 0u64);
        // SAFETY: `call` outlives the guard, which runs `body` once and
        // returns here whether it finishes or a trap leaves it.
        let trapped =
            unsafe { guard(body::<F, R>, (&raw mut call).cast(), &mut message, &mut len) };
        if trapped == 0 {
            return Ok(Ok(call.result.take().expect("the call finished")));
        }
        // SAFETY: the shim stored the trap's message, which the library's
        // constants or the host's adapter keep alive until here.
        let bytes = match len {
            0 => &[],
            _ => unsafe { std::slice::from_raw_parts(message, len as usize) },
        };
        Ok(Err(bytes.to_vec()))
    }

    /// The layout of the emitter's structs as clang computes it: see
    /// [`goat_native::abi::expected_layout`].
    pub fn probe_layout(&self) -> Result<Vec<u64>, NativeError> {
        let count = goat_native::abi::expected_layout().len();
        let mut out = vec![0u64; count];
        // SAFETY: the probe writes `count` words, as `goat_llvm` documents.
        unsafe {
            let probe = self
                .dylib
                .get::<unsafe extern "C" fn(*mut u64)>(b"goat_layout_probe\0")
                .map_err(|e| NativeError::Load(e.to_string()))?;
            probe(out.as_mut_ptr());
        }
        Ok(out)
    }
}
