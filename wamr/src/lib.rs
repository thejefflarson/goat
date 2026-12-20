//! Run compiled goat modules under WAMR, the runtime goat targets on boards
//! (ADR 0019), on its fast interpreter, the one the boards run. This is a
//! conformance driver (ADR 0018): it
//! takes the same [`Host`] and returns the same [`Finished`] as the wasmtime
//! driver in `goat_wasmtime`, so one suite checks both. Native only; the C
//! build keeps it out of the compiler's wasm32 crates.

use std::ffi::{CStr, CString, c_char, c_void};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Mutex;

use goat_abi as abi;
use goat_abi::imports::RuntimeImport;
use goat_abi::number::{format_bool, format_number};
use goat_abi::{Boundary, Host, HostValue};
use wasmparser::ValType;

mod ffi;
pub mod imports;

pub use goat_abi::NoHost;
pub use goat_abi::{Finished, Run, Stopped};

const STR_LEN: u64 = abi::layout::STR_LEN as u64;
const STR_BYTES: u64 = abi::layout::STR_BYTES as u64;

/// WAMR's operand stack for the program, in bytes.
const STACK_SIZE: u32 = 8 << 20;

const ERROR_LEN: usize = 256;

/// Slots WAMR always provides to a host function: one per parameter, 16 at
/// least.
const MIN_SLOTS: usize = 16;

/// Every host function registered with WAMR so far. WAMR links imports by
/// `(module, name)` from one process-wide list, so each pair registers once
/// and its index here is its attachment. The lock also serializes loading,
/// because registering edits that list.
static REGISTRY: Mutex<Registry> = Mutex::new(Registry::new());

struct Registry {
    started: bool,
    natives: Vec<(String, String)>,
}

impl Registry {
    const fn new() -> Self {
        Registry {
            started: false,
            natives: Vec::new(),
        }
    }

    fn start(&mut self) -> Result<(), String> {
        if !self.started {
            // SAFETY: the first WAMR call in the process, under the lock.
            if !unsafe { ffi::wasm_runtime_init() } {
                return Err("wamr: runtime init failed".into());
            }
            self.started = true;
        }
        Ok(())
    }

    /// The id `module.name` is registered under, registering it if new.
    fn id(&mut self, module: &str, name: &str) -> Result<usize, String> {
        if let Some(id) = self
            .natives
            .iter()
            .position(|(m, n)| m == module && n == name)
        {
            return Ok(id);
        }
        let id = self.natives.len();
        let c_module = CString::new(module).map_err(|e| e.to_string())?;
        let c_name = CString::new(name).map_err(|e| e.to_string())?;
        let symbol = Box::new(ffi::NativeSymbol {
            symbol: c_name.into_raw(),
            func_ptr: trampoline as ffi::RawNative as *mut c_void,
            // Empty: WAMR neither checks nor rewrites the arguments, and one
            // registration serves whatever type a module gives the import.
            signature: c"".as_ptr(),
            attachment: id as *mut c_void,
        });
        // SAFETY: WAMR keeps these pointers for the life of the process, so
        // none of them is ever freed.
        let registered = unsafe {
            ffi::wasm_runtime_register_natives_raw(c_module.into_raw(), Box::into_raw(symbol), 1)
        };
        if !registered {
            return Err(format!("wamr: cannot register {module}.{name}"));
        }
        self.natives.push((module.to_string(), name.to_string()));
        Ok(id)
    }
}

/// One import of the module being run: its wasm type, and for a `foreign`
/// function the goat types the host declared for it.
struct Signature {
    module: String,
    name: String,
    params: Vec<ValType>,
    result: Option<ValType>,
    foreign: Option<(Vec<Boundary>, Boundary)>,
}

/// The lines the program has printed, and the one it is still writing.
#[derive(Default)]
struct Output {
    lines: Vec<String>,
    line: String,
}

impl Output {
    fn finish(&mut self) {
        self.lines.push(std::mem::take(&mut self.line));
    }

    fn write_line(&mut self, text: &str) {
        self.line.push_str(text);
        self.finish();
    }
}

struct Session<'h> {
    output: Output,
    host: &'h mut dyn Host,
    /// The module's imports, indexed by registry id.
    signatures: Vec<Option<Signature>>,
    /// The source range of each site number, from the module's `goat.sites`.
    sites: Vec<(usize, usize)>,
    stopped: Option<Stopped>,
}

/// What a host call leaves for the trampoline to finish once it holds no
/// borrow of the session: the text of a string result, which the guest must
/// allocate.
type PendingString = Option<String>;

impl Session<'_> {
    fn call(
        &mut self,
        env: ffi::ExecEnv,
        id: usize,
        slots: &mut [u64],
    ) -> Result<PendingString, String> {
        let Session {
            output,
            host,
            signatures,
            sites,
            stopped,
        } = self;
        let Some(Some(sig)) = signatures.get(id) else {
            return Err("host call to an import this module does not have".into());
        };
        let result = if sig.module == abi::imports::MODULE {
            runtime_call(output, sig, env, slots).map(|()| None)
        } else {
            foreign_call(&mut **host, sig, env, slots)
        };
        if let Err(message) = &result {
            stopped.get_or_insert_with(|| Stopped {
                message: message.clone(),
                site: (sig.module == abi::imports::MODULE
                    && sig.name == RuntimeImport::Trap.name())
                .then(|| trap_site(env, sites))
                .flatten(),
            });
        }
        result
    }

    fn stop(&mut self, message: String) {
        self.stopped.get_or_insert(Stopped {
            message,
            site: None,
        });
    }
}

/// The one host function WAMR calls, for every import of every module.
unsafe extern "C" fn trampoline(env: ffi::ExecEnv, slots: *mut u64) {
    // SAFETY: `env` is the live environment WAMR called us with.
    let (session, id) = unsafe {
        (
            ffi::wasm_runtime_get_user_data(env).cast::<Session>(),
            ffi::wasm_runtime_get_function_attachment(env) as usize,
        )
    };
    if session.is_null() {
        // SAFETY: `env` is the live environment WAMR called us with.
        unsafe {
            let instance = ffi::wasm_runtime_get_module_inst(env);
            ffi::wasm_runtime_set_exception(
                instance,
                c"host call before the program started".as_ptr(),
            );
        }
        return;
    }
    // SAFETY: WAMR passes a buffer of at least `MIN_SLOTS`.
    let slots = unsafe { std::slice::from_raw_parts_mut(slots, MIN_SLOTS) };
    // SAFETY: `session` is non-null, so `run_to_end` set it and keeps that
    // `Session` alive and otherwise unused while the module runs. No `&mut
    // Session` is live across a call back into the guest, so the one `call`
    // makes and the one `stop` makes below are never live at once, nor
    // alongside a nested trampoline's (`goat_alloc` can trap).
    let outcome = catch_unwind(AssertUnwindSafe(|| {
        match unsafe { &mut *session }.call(env, id, slots)? {
            None => Ok(()),
            Some(text) => match alloc_string(env, &text) {
                Ok(at) => {
                    slots[0] = u64::from(at);
                    Ok(())
                }
                Err(message) => {
                    unsafe { &mut *session }.stop(message.clone());
                    Err(message)
                }
            },
        }
    }));
    let failure = match outcome {
        Ok(Ok(())) => return,
        Ok(Err(message)) => message,
        Err(_) => "host function panicked".to_string(),
    };
    let message = CString::new(failure).unwrap_or_else(|_| c"host error".into());
    // SAFETY: `env` is the live environment WAMR called us with.
    unsafe {
        let instance = ffi::wasm_runtime_get_module_inst(env);
        ffi::wasm_runtime_set_exception(instance, message.as_ptr());
    }
}

fn as_i64(ty: ValType, slot: u64) -> i64 {
    match ty {
        ValType::I32 => i64::from(slot as u32 as i32),
        _ => slot as i64,
    }
}

fn as_f64(ty: ValType, slot: u64) -> f64 {
    match ty {
        ValType::F32 => f64::from(f32::from_bits(slot as u32)),
        _ => f64::from_bits(slot),
    }
}

fn from_i64(ty: ValType, n: i64) -> u64 {
    match ty {
        ValType::I32 => u64::from(n as i32 as u32),
        _ => n as u64,
    }
}

fn from_f64(ty: ValType, x: f64) -> u64 {
    match ty {
        ValType::F32 => u64::from((x as f32).to_bits()),
        _ => x.to_bits(),
    }
}

/// The source range the module blames for a trap: the site number in its
/// exported `goat_site` global, looked up in `sites` (ADR 0023).
fn trap_site(env: ffi::ExecEnv, sites: &[(usize, usize)]) -> Option<(usize, usize)> {
    let mut global = ffi::GlobalInst {
        kind: 0,
        is_mutable: false,
        global_data: std::ptr::null_mut(),
    };
    // SAFETY: `env` is live; on success `global_data` points at the exported
    // `i32` global, which nothing else touches while the host function runs.
    let number = unsafe {
        let instance = ffi::wasm_runtime_get_module_inst(env);
        if !ffi::wasm_runtime_get_export_global_inst(instance, c"goat_site".as_ptr(), &mut global)
            || global.global_data.is_null()
        {
            return None;
        }
        global.global_data.cast::<i32>().read_unaligned()
    };
    sites
        .get(usize::try_from(number).ok()?.checked_sub(1)?)
        .copied()
}

/// A call to one of the `goat.*` imports every module may have.
fn runtime_call(
    output: &mut Output,
    sig: &Signature,
    env: ffi::ExecEnv,
    slots: &[u64],
) -> Result<(), String> {
    let arg = || {
        sig.params
            .first()
            .map(|&ty| (ty, slots[0]))
            .ok_or_else(|| format!("goat.{} takes an argument", sig.name))
    };
    let int = || arg().map(|(ty, slot)| as_i64(ty, slot));
    let number = || arg().map(|(ty, slot)| as_f64(ty, slot));
    let string = || arg().and_then(|(_, slot)| read_string(env, slot as u32));
    let import = RuntimeImport::from_name(&sig.name)
        .ok_or_else(|| format!("unknown runtime import goat.{}", sig.name))?;
    match import {
        RuntimeImport::PrintNumber => output.write_line(&format_number(number()?)),
        RuntimeImport::PrintBool => output.write_line(format_bool(int()? != 0)),
        RuntimeImport::PrintInt => output.write_line(&int()?.to_string()),
        RuntimeImport::PrintString => output.write_line(&string()?),
        RuntimeImport::WriteNumber => output.line.push_str(&format_number(number()?)),
        RuntimeImport::WriteInt => output.line.push_str(&int()?.to_string()),
        RuntimeImport::WriteString => output.line.push_str(&string()?),
        RuntimeImport::WriteEnd => output.finish(),
        RuntimeImport::Trap => return Err(string()?),
    }
    Ok(())
}

/// A call to a `foreign` function the program imports: wasm values in,
/// `HostValue`s to the host, its result back out through `slots[0]`. A string
/// result is returned, not written: allocating it calls into the guest.
fn foreign_call(
    host: &mut dyn Host,
    sig: &Signature,
    env: ffi::ExecEnv,
    slots: &mut [u64],
) -> Result<PendingString, String> {
    let (module, name) = (&sig.module, &sig.name);
    let (kinds, ret) = sig.foreign.as_ref().ok_or("not a host function")?;
    let mut values = Vec::with_capacity(kinds.len());
    let mut wasm = sig.params.iter().zip(slots.iter());
    for kind in kinds {
        if !kind.has_wasm_slot() {
            values.push(HostValue::Unit);
            continue;
        }
        let (&ty, &slot) = wasm
            .next()
            .ok_or_else(|| format!("{module}.{name} was called with too few arguments"))?;
        values.push(match kind {
            Boundary::Number => HostValue::Number(as_f64(ty, slot)),
            Boundary::Int => HostValue::Int(as_i64(ty, slot)),
            Boundary::Bool => HostValue::Bool(slot as u32 != 0),
            Boundary::Unit => unreachable!("Unit has no wasm slot"),
            Boundary::Str => HostValue::Str(read_string(env, slot as u32)?),
            Boundary::Foreign(_) => HostValue::Foreign(slot as u32 as i32),
        });
    }
    let returned = host.call(module, name, &values)?;
    slots[0] = match (ret, returned, sig.result) {
        (Boundary::Number, HostValue::Number(x), Some(ty)) => from_f64(ty, x),
        (Boundary::Int, HostValue::Int(n), Some(ty)) => from_i64(ty, n),
        (Boundary::Bool, HostValue::Bool(b), Some(_)) => u64::from(b),
        (Boundary::Unit, HostValue::Unit, None) => return Ok(None),
        (Boundary::Str, HostValue::Str(text), Some(_)) => return Ok(Some(text)),
        (Boundary::Foreign(_), HostValue::Foreign(n), Some(_)) => u64::from(n as u32),
        _ => {
            return Err(format!(
                "{module}.{name} returned a value of the wrong type"
            ));
        }
    };
    Ok(None)
}

/// The guest memory range `[offset, offset + len)`, which must lie inside it.
fn guest_range(env: ffi::ExecEnv, offset: u64, len: u64) -> Result<*mut u8, String> {
    // SAFETY: `env` is live; the range is validated before it is converted.
    unsafe {
        let instance = ffi::wasm_runtime_get_module_inst(env);
        if !ffi::wasm_runtime_validate_app_addr(instance, offset, len) {
            return Err("string out of bounds".into());
        }
        Ok(ffi::wasm_runtime_addr_app_to_native(instance, offset).cast())
    }
}

fn read_string(env: ffi::ExecEnv, ptr: u32) -> Result<String, String> {
    let at = u64::from(ptr);
    let len_at = guest_range(env, at + STR_LEN, 4)?;
    // SAFETY: the range was validated just above, and nothing runs between.
    let len = u64::from(u32::from_le_bytes(unsafe {
        len_at.cast::<[u8; 4]>().read()
    }));
    let bytes = guest_range(env, at + STR_BYTES, len)?;
    // SAFETY: as above.
    let bytes = unsafe { std::slice::from_raw_parts(bytes, len as usize) };
    Ok(String::from_utf8_lossy(bytes).into_owned())
}

fn write_guest(env: ffi::ExecEnv, offset: u64, bytes: &[u8]) -> Result<(), String> {
    let to = guest_range(env, offset, bytes.len() as u64)?;
    // SAFETY: the range was validated just above, and `bytes` is host memory.
    unsafe { std::ptr::copy_nonoverlapping(bytes.as_ptr(), to, bytes.len()) };
    Ok(())
}

/// A string object holding `text`, made in the module's own heap through its
/// exported `goat_alloc`, which hands it over with count 1: goat owns it.
fn alloc_string(env: ffi::ExecEnv, text: &str) -> Result<u32, String> {
    let too_long = |_| "string too long".to_string();
    let len = u32::try_from(text.len()).map_err(too_long)?;
    let size = u32::try_from(STR_BYTES as usize + text.len()).map_err(too_long)?;
    let mut argv = [size];
    call_export(env, c"goat_alloc", 1, &mut argv)?;
    let at = u64::from(argv[0]);
    write_guest(env, at + STR_LEN, &len.to_le_bytes())?;
    write_guest(env, at + STR_BYTES, text.as_bytes())?;
    Ok(argv[0])
}

/// Call the module's export `name` in the running environment. `argv` holds
/// the `argc` arguments going in and the results coming out.
fn call_export(env: ffi::ExecEnv, name: &CStr, argc: u32, argv: &mut [u32]) -> Result<(), String> {
    // SAFETY: `env` is live and `argv` outlasts the call.
    unsafe {
        let instance = ffi::wasm_runtime_get_module_inst(env);
        let function = ffi::wasm_runtime_lookup_function(instance, name.as_ptr());
        if function.is_null() {
            return Err(format!("module exports no {}", name.to_string_lossy()));
        }
        if ffi::wasm_runtime_call_wasm(env, function, argc, argv.as_mut_ptr()) {
            return Ok(());
        }
        let message = ffi::wasm_runtime_get_exception(instance);
        Err(if message.is_null() {
            "unknown trap".into()
        } else {
            CStr::from_ptr(message).to_string_lossy().into_owned()
        })
    }
}

/// A loaded, instantiated module and the environment that runs it.
struct Loaded {
    module: ffi::Module,
    instance: ffi::Instance,
    env: ffi::ExecEnv,
    /// WAMR reads the module's bytes for as long as the module lives.
    _wasm: Vec<u8>,
}

impl Drop for Loaded {
    fn drop(&mut self) {
        // SAFETY: each handle came from its create call and is released once,
        // in reverse order.
        unsafe {
            ffi::wasm_runtime_destroy_exec_env(self.env);
            ffi::wasm_runtime_deinstantiate(self.instance);
            ffi::wasm_runtime_unload(self.module);
        }
    }
}

fn error_text(buf: &[c_char; ERROR_LEN]) -> String {
    // SAFETY: WAMR NUL-terminates what it writes, and the buffer starts zeroed.
    unsafe { CStr::from_ptr(buf.as_ptr()) }
        .to_string_lossy()
        .into_owned()
}

/// Whether `ty` can carry a value of goat type `kind` across the boundary.
fn carries(kind: &Boundary, ty: ValType) -> bool {
    match kind {
        Boundary::Number => matches!(ty, ValType::F32 | ValType::F64),
        Boundary::Int => matches!(ty, ValType::I32 | ValType::I64),
        Boundary::Bool | Boundary::Str | Boundary::Foreign(_) => ty == ValType::I32,
        Boundary::Unit => false,
    }
}

/// Reject an import whose wasm type is not the one the host declared for it.
fn check_signature(
    import: &imports::Import,
    kinds: &[Boundary],
    ret: &Boundary,
) -> Result<(), String> {
    let wrong = || {
        format!(
            "{}.{} does not have the type the host declares for it",
            import.module, import.name
        )
    };
    let wanted = kinds.iter().filter(|kind| kind.has_wasm_slot());
    let params_match = wanted.clone().count() == import.params.len()
        && wanted
            .zip(&import.params)
            .all(|(kind, &ty)| carries(kind, ty));
    let result_matches = match (ret, import.result) {
        (Boundary::Unit, None) => true,
        (kind, Some(ty)) => carries(kind, ty),
        _ => false,
    };
    if params_match && result_matches {
        Ok(())
    } else {
        Err(wrong())
    }
}

/// Register the host functions `wasm` imports, then load and instantiate it.
fn load<H: Host>(wasm: &[u8], host: &H) -> Result<(Loaded, Vec<Option<Signature>>), String> {
    imports::check_entry_points(wasm)?;
    let imports = imports::function_imports(wasm)?;
    let mut registry = REGISTRY.lock().unwrap_or_else(|e| e.into_inner());
    registry.start()?;
    let mut ids = Vec::with_capacity(imports.len());
    for import in &imports {
        ids.push(registry.id(&import.module, &import.name)?);
    }
    let mut signatures: Vec<Option<Signature>> =
        (0..registry.natives.len()).map(|_| None).collect();
    for (import, id) in imports.into_iter().zip(ids) {
        let foreign = match import.module.as_str() {
            abi::imports::MODULE => None,
            module => Some(host.signature(module, &import.name).ok_or_else(|| {
                format!("the host provides no function {module}.{}", import.name)
            })?),
        };
        if let Some((kinds, ret)) = &foreign {
            check_signature(&import, kinds, ret)?;
        }
        signatures[id] = Some(Signature {
            module: import.module,
            name: import.name,
            params: import.params,
            result: import.result,
            foreign,
        });
    }

    let mut wasm = wasm.to_vec();
    let size = u32::try_from(wasm.len()).map_err(|_| "module too large".to_string())?;
    let mut error = [0 as c_char; ERROR_LEN];
    let error_len = ERROR_LEN as u32;
    // SAFETY: `wasm` moves into the returned `Loaded`, which outlives the module.
    let module =
        unsafe { ffi::wasm_runtime_load(wasm.as_mut_ptr(), size, error.as_mut_ptr(), error_len) };
    if module.is_null() {
        return Err(format!("invalid module: {}", error_text(&error)));
    }
    // SAFETY: `module` is live; each failure path below unloads what it made.
    let instance = unsafe {
        ffi::wasm_runtime_instantiate(module, STACK_SIZE, 0, error.as_mut_ptr(), error_len)
    };
    if instance.is_null() {
        unsafe { ffi::wasm_runtime_unload(module) };
        return Err(format!("instantiate: {}", error_text(&error)));
    }
    let env = unsafe { ffi::wasm_runtime_create_exec_env(instance, STACK_SIZE) };
    if env.is_null() {
        unsafe {
            ffi::wasm_runtime_deinstantiate(instance);
            ffi::wasm_runtime_unload(module);
        }
        return Err("wamr: cannot create an execution environment".into());
    }
    let loaded = Loaded {
        module,
        instance,
        env,
        _wasm: wasm,
    };
    Ok((loaded, signatures))
}

/// Instantiate `wasm` under WAMR, run its entry export against `host`, and
/// return everything it printed. A halt keeps what the program printed before
/// it, including a line it had started.
pub fn run_to_end<H: Host>(wasm: &[u8], mut host: H) -> Result<Finished<H>, String> {
    let (loaded, signatures) = load(wasm, &host)?;
    let mut session = Session {
        output: Output::default(),
        host: &mut host,
        signatures,
        sites: goat_abi::sites::in_module(wasm),
        stopped: None,
    };

    // SAFETY: paired with the destroy below.
    if !unsafe { ffi::wasm_runtime_init_thread_env() } {
        return Err("wamr: cannot initialize the thread".into());
    }
    let outcome = {
        // SAFETY: `session` outlives every call into the module below, and the
        // user data is cleared before the block ends.
        unsafe {
            ffi::wasm_runtime_set_user_data(loaded.env, (&raw mut session).cast::<c_void>());
        }
        let outcome = call_export(loaded.env, c"goat_entry", 0, &mut []).and_then(|()| {
            let mut live = [0u32];
            call_export(loaded.env, c"goat_live_allocs", 0, &mut live)
                .map(|()| live[0])
                .map_err(|e| format!("goat_live_allocs: {e}"))
        });
        // SAFETY: the module is not running.
        unsafe { ffi::wasm_runtime_set_user_data(loaded.env, std::ptr::null_mut()) };
        outcome
    };
    let out_of_stack = session.stopped.is_none()
        && outcome
            .as_ref()
            .is_err_and(|message| message.contains("stack overflow"));
    let out_of_stack_site = out_of_stack
        .then(|| trap_site(loaded.env, &session.sites))
        .flatten();
    // SAFETY: pairs the init above.
    unsafe { ffi::wasm_runtime_destroy_thread_env() };
    drop(loaded);

    let Session {
        mut output,
        stopped,
        ..
    } = session;
    let result = outcome.map_err(|message| {
        stopped.unwrap_or_else(|| {
            if out_of_stack {
                Stopped {
                    message: goat_abi::STACK_OVERFLOW.into(),
                    site: out_of_stack_site,
                }
            } else {
                Stopped {
                    message,
                    site: None,
                }
            }
        })
    });
    if result.is_err() && !output.line.is_empty() {
        output.finish();
    }
    Ok(Finished {
        printed: output.lines,
        host,
        result,
    })
}

/// Like [`run_to_end`], with a halt turned into an error, as the wasmtime
/// driver's `run_with_host` does.
pub fn run_with_host<H: Host>(wasm: &[u8], host: H) -> Result<(Run, H), String> {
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

/// Like [`run_with_host`], for a program that calls nothing foreign.
pub fn run(wasm: &[u8]) -> Result<Run, String> {
    run_with_host(wasm, NoHost).map(|(run, _)| run)
}
