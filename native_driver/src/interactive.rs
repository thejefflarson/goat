//! The raw exports of ADR 0015 for a natively compiled program, loaded: a
//! [`Guest`] runs `setup`, `update` and `draw` over its own heap, which the
//! conformance suite and the native tests drive. A trap kills the instance
//! (ADR 0042): every call after one fails.

use crate::driver::{Library, QUIESCE_BOUND, Trap};
use goat::{Host, Reloaded, ResetReason};
use goat_native::abi::{
    Ctx, DEFAULT_HEAP_BYTES, GoatHost, GoatInstance, Instance, STR_BYTES, STR_LEN,
};
use goat_native::adapter::Adapter;
use goat_native::tasks::{Role, TaskLink, Tasks};
use goat_native::thread::Thunk;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

const SUBSCRIPTIONS: &str = "goat_subscriptions";

const STOPPED: &str = "the program has stopped";

const UNLOADED: &str = "the program was unloaded";

/// The address of a goat object, as an export returned it. An object a
/// constant program built (a record of constants) lives in the library, not the
/// heap.
pub type Object = usize;

/// A value an event constructor takes.
#[derive(Clone, Copy, Debug)]
pub enum Arg {
    Float(f64),
    Object(Object),
}

struct Core<H> {
    instance: Instance,
    adapter: Box<Adapter<H>>,
    table: Box<GoatHost>,
}

struct Module {
    library: Library,
}

type Export0<R> = unsafe extern "C" fn(*const GoatHost, Ctx, *mut GoatInstance) -> R;
type Export1<A, R> = unsafe extern "C" fn(*const GoatHost, Ctx, *mut GoatInstance, A) -> R;
type Export2<A, B, R> = unsafe extern "C" fn(*const GoatHost, Ctx, *mut GoatInstance, A, B) -> R;

impl Module {
    fn new(library: Library) -> Module {
        Module { library }
    }

    /// Runs `call` with the table, context and instance of `core`. A trap kills
    /// the instance.
    fn invoke<H: Host, R>(
        &mut self,
        core: &mut Core<H>,
        name: &str,
        call: impl FnOnce(*const GoatHost, Ctx, *mut GoatInstance) -> R,
    ) -> Result<R, String> {
        if core.instance.is_dead() {
            return Err(format!("{name}: {STOPPED}"));
        }
        // SAFETY: the shim defines `goat_shim_trap` as a `Trap`.
        let trap: Trap =
            unsafe { self.library.symbol("goat_shim_trap") }.map_err(|e| e.to_string())?;
        core.adapter.set_trap(trap);
        *core.table = core.adapter.table();
        core.instance.set_stack_limit(goat_native::stack::limit());
        let table: *const GoatHost = &*core.table;
        let (ctx, raw) = (core.adapter.ctx(), core.instance.as_ptr());
        let outcome = self
            .library
            .guarded(|| call(table, ctx, raw))
            .map_err(|e| e.to_string())?;
        match outcome {
            Ok(result) => Ok(result),
            Err(message) => {
                core.instance.mark_dead();
                Err(format!(
                    "{name} trapped: {}",
                    String::from_utf8_lossy(&message)
                ))
            }
        }
    }

    fn call0<H: Host, R>(&mut self, core: &mut Core<H>, name: &str) -> Result<R, String> {
        // SAFETY: the emitter defines `name` with this signature, and the
        // table, context and instance outlive the call.
        let export: Export0<R> = unsafe { self.library.symbol(name) }.map_err(|e| e.to_string())?;
        self.invoke(core, name, |t, c, i| unsafe { export(t, c, i) })
    }

    fn call1<H: Host, A: Copy, R>(
        &mut self,
        core: &mut Core<H>,
        name: &str,
        a: A,
    ) -> Result<R, String> {
        // SAFETY: as `call0`.
        let export: Export1<A, R> =
            unsafe { self.library.symbol(name) }.map_err(|e| e.to_string())?;
        self.invoke(core, name, |t, c, i| unsafe { export(t, c, i, a) })
    }

    fn call2<H: Host, A: Copy, B: Copy, R>(
        &mut self,
        core: &mut Core<H>,
        name: &str,
        a: A,
        b: B,
    ) -> Result<R, String> {
        // SAFETY: as `call0`.
        let export: Export2<A, B, R> =
            unsafe { self.library.symbol(name) }.map_err(|e| e.to_string())?;
        self.invoke(core, name, |t, c, i| unsafe { export(t, c, i, a, b) })
    }

    fn object0<H: Host>(&mut self, core: &mut Core<H>, name: &str) -> Result<Object, String> {
        self.call0::<H, *mut u8>(core, name).map(|p| p as Object)
    }

    fn object1<H: Host, A: Copy>(
        &mut self,
        core: &mut Core<H>,
        name: &str,
        a: A,
    ) -> Result<Object, String> {
        self.call1::<H, A, *mut u8>(core, name, a)
            .map(|p| p as Object)
    }
}

/// Ends a program's tasks before anything they run on goes away: their threads run the library's
/// code over the instance's heap, so the tasks must have parked before either is freed. It is the
/// first field of a [`Guest`], so it drops first. A task that does not park within the bound is
/// spinning in the library's code, so the library stays mapped.
struct Teardown(Arc<Tasks>, Arc<AtomicBool>);

impl Drop for Teardown {
    fn drop(&mut self) {
        self.0.abandon(UNLOADED);
        if !self.0.quiesce_for(QUIESCE_BOUND) {
            self.1.store(true, Ordering::Release);
        }
    }
}

/// A natively compiled interactive program, loaded: the raw exports of
/// ADR 0015.
pub struct Guest<H: Host> {
    teardown: Teardown,
    core: Core<H>,
    module: Module,
}

impl<H: Host> Guest<H> {
    /// Loads `library` over a fresh heap, answering the program's host calls
    /// from `host`.
    pub fn new(library: Library, host: H) -> Result<Guest<H>, String> {
        // SAFETY: the shim defines `goat_shim_trap` as a `Trap`.
        let trap: Trap = unsafe { library.symbol("goat_shim_trap") }.map_err(|e| e.to_string())?;
        // SAFETY: the emitter defines `goat_task_main` as a `Thunk`.
        let thunk = unsafe { library.symbol::<Thunk>("goat_task_main") }.ok();
        let instance = Instance::new(DEFAULT_HEAP_BYTES);
        let tasks = Arc::new(Tasks::new(&instance, thunk));
        tasks.enter_root();
        let adapter = Box::new(Adapter::new(host, trap).with_tasks(TaskLink {
            shared: tasks.clone(),
            role: Role::Root,
        }));
        let table = Box::new(adapter.table());
        let mut guest = Guest {
            teardown: Teardown(tasks, library.pin()),
            core: Core {
                instance,
                adapter,
                table,
            },
            module: Module::new(library),
        };
        check_versions(&mut guest.module, &mut guest.core)?;
        Ok(guest)
    }

    /// How many tasks the program has started and not yet seen end.
    pub fn tasks_running(&self) -> usize {
        self.teardown.0.running()
    }

    /// Starts `library`'s program over in place of this one, answering its host calls from the same
    /// host. A native module has no snapshot to carry a model across, so every reload starts over;
    /// the reason says why a program with tasks running cannot be carried (ADR 0048). The old
    /// program's tasks end, and have parked, before its library unloads. A program whose library
    /// does not start is lost with the old one.
    pub fn reload(self, library: Library) -> Result<(Guest<H>, Reloaded), String> {
        let reason = if self.tasks_running() > 0 {
            ResetReason::of(vec!["tasks_running".into()])
        } else {
            ResetReason::reshaped()
        };
        let guest = Guest::new(library, self.into_host())?;
        Ok((guest, Reloaded::Reset(reason)))
    }

    /// The event labels the program handles, in the order it exports them.
    pub fn subscriptions(&self) -> Vec<String> {
        subscriptions(&self.module.library)
    }

    pub fn setup(&mut self) -> Result<Object, String> {
        self.module.object0(&mut self.core, "goat_setup")
    }

    /// The event `label` builds from `args`, owned by the caller.
    pub fn event(&mut self, label: &str, args: &[Arg]) -> Result<Object, String> {
        event(&mut self.module, &mut self.core, label, args)
    }

    /// Consumes the model and the event, returning the new model.
    pub fn update(&mut self, model: Object, event: Object) -> Result<Object, String> {
        self.module
            .call2::<_, _, _, *mut u8>(
                &mut self.core,
                "goat_update",
                model as *mut u8,
                event as *mut u8,
            )
            .map(|p| p as Object)
    }

    /// Streams the model's picture to the host; the caller keeps the model.
    pub fn draw(&mut self, model: Object) -> Result<(), String> {
        self.module
            .call1(&mut self.core, "goat_draw", model as *mut u8)
    }

    pub fn release_model(&mut self, model: Object) -> Result<(), String> {
        self.module
            .call1(&mut self.core, "goat_release_model", model as *mut u8)
    }

    pub fn shutdown(&mut self) -> Result<(), String> {
        self.module.call0(&mut self.core, "goat_shutdown")
    }

    /// A goat string holding `text`, owned by the caller (count 1).
    pub fn string(&mut self, text: &str) -> Result<Object, String> {
        let len = u32::try_from(text.len()).map_err(|_| "string too long".to_string())?;
        let size = (STR_BYTES as u32)
            .checked_add(len)
            .ok_or_else(|| "string too long".to_string())?;
        let at = self.module.object1(&mut self.core, "goat_alloc", size)?;
        let instance = &mut self.core.instance;
        instance.write(at + STR_LEN, &len.to_le_bytes())?;
        instance.write(at + STR_BYTES, text.as_bytes())?;
        Ok(at)
    }

    /// `len` bytes of the object at `at`, `offset` bytes in.
    ///
    /// # Safety
    ///
    /// `at` must be an object the program returned that is still alive, and
    /// `offset + len` must lie inside it.
    pub unsafe fn read(&self, at: Object, offset: usize, len: usize) -> Vec<u8> {
        // SAFETY: the caller promises the range is inside a live object.
        unsafe { std::slice::from_raw_parts((at + offset) as *const u8, len) }.to_vec()
    }

    /// The heap blocks still allocated across the root's instance and every finished task's.
    pub fn live_allocs(&self) -> u32 {
        self.teardown.0.live_blocks(&self.core.instance)
    }

    /// How far the heap has grown, in bytes.
    pub fn heap_end(&self) -> u64 {
        self.core.instance.heap_used()
    }

    /// Every allocation the program has made, freed or not.
    pub fn allocations(&self) -> u64 {
        self.core.instance.allocations()
    }

    pub fn host_mut(&mut self) -> &mut H {
        &mut self.core.adapter.host
    }

    pub fn into_host(self) -> H {
        self.core.adapter.host
    }
}

fn check_versions<H: Host>(module: &mut Module, core: &mut Core<H>) -> Result<(), String> {
    match module.call0::<H, i32>(core, "goat_attach")? {
        0 => Ok(()),
        1 => Err("the program needs a newer goat_host".to_string()),
        _ => Err("the program needs a newer goat_instance".to_string()),
    }
}

pub fn subscriptions(library: &Library) -> Vec<String> {
    // SAFETY: the emitter exports the subscription table as bytes, and `start`
    // dies before `library` does.
    let Ok(start) = (unsafe { library.symbol::<*const u8>(SUBSCRIPTIONS) }) else {
        return Vec::new();
    };
    let mut labels = Vec::new();
    let mut at = start;
    // SAFETY: the table is NUL-separated labels closed by an empty one, which
    // the emitter writes.
    unsafe {
        loop {
            let label = std::ffi::CStr::from_ptr(at.cast());
            if label.is_empty() {
                break;
            }
            labels.push(label.to_string_lossy().into_owned());
            at = at.add(label.to_bytes().len() + 1);
        }
    }
    labels
}

fn event<H: Host>(
    module: &mut Module,
    core: &mut Core<H>,
    label: &str,
    args: &[Arg],
) -> Result<Object, String> {
    let name = format!("goat_event_{label}");
    match args {
        [] => module.object0(core, &name),
        [Arg::Float(x)] => module.object1(core, &name, *x),
        [Arg::Object(o)] => module.object1(core, &name, *o as *mut u8),
        [Arg::Float(x), Arg::Float(y)] => module
            .call2::<H, f64, f64, *mut u8>(core, &name, *x, *y)
            .map(|p| p as Object),
        _ => Err(format!("{name} does not take these arguments")),
    }
}
