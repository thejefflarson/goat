//! The slice of WAMR's C API the firmware calls.

use core::ffi::{CStr, c_char, c_void};
use core::fmt;

use crate::natives;

type RawModule = *mut c_void;

/// A loaded module, which stays loaded for the life of the program.
#[derive(Clone, Copy)]
pub struct Module(RawModule);
type Instance = *mut c_void;
type ExecEnv = *mut c_void;
type Function = *mut c_void;

#[repr(C)]
struct MemInfo {
    total: u32,
    free: u32,
    highmark: u32,
}

unsafe extern "C" {
    fn goat_runtime_init(pool: *mut u8, bytes: u32) -> bool;
    fn wasm_runtime_load(
        bytes: *mut u8,
        size: u32,
        error: *mut c_char,
        error_size: u32,
    ) -> RawModule;
    fn wasm_runtime_instantiate(
        module: RawModule,
        stack: u32,
        heap: u32,
        error: *mut c_char,
        error_size: u32,
    ) -> Instance;
    fn wasm_runtime_deinstantiate(instance: Instance);
    fn wasm_runtime_create_exec_env(instance: Instance, stack: u32) -> ExecEnv;
    fn wasm_runtime_destroy_exec_env(env: ExecEnv);
    fn wasm_runtime_lookup_function(instance: Instance, name: *const c_char) -> Function;
    fn wasm_runtime_call_wasm(env: ExecEnv, function: Function, argc: u32, argv: *mut u32) -> bool;
    fn wasm_runtime_get_exception(instance: Instance) -> *const c_char;
    fn wasm_runtime_get_mem_alloc_info(info: *mut MemInfo) -> bool;
}

/// A failure message copied out of WAMR, which frees its own when the instance goes.
pub struct ErrorText {
    bytes: [u8; 96],
    len: usize,
}

impl ErrorText {
    fn new(text: &str) -> Self {
        let mut bytes = [0; 96];
        let len = text.len().min(bytes.len());
        bytes[..len].copy_from_slice(&text.as_bytes()[..len]);
        ErrorText { bytes, len }
    }

    fn from_c(text: *const c_char) -> Self {
        if text.is_null() {
            return Self::new("unknown trap");
        }
        // SAFETY: WAMR NUL-terminates its messages.
        Self::new(unsafe { CStr::from_ptr(text) }.to_str().unwrap_or("?"))
    }
}

impl fmt::Display for ErrorText {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(core::str::from_utf8(&self.bytes[..self.len]).unwrap_or("?"))
    }
}

impl fmt::Debug for ErrorText {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "failed: {self}")
    }
}

pub struct PoolInfo {
    pub total: u32,
    pub free: u32,
    pub highmark: u32,
}

pub fn init(pool: &'static mut [u8]) -> bool {
    // SAFETY: the pool outlives the runtime, which lives for the whole program.
    unsafe { goat_runtime_init(pool.as_mut_ptr(), pool.len() as u32) }
}

pub fn pool_info() -> PoolInfo {
    let mut info = MemInfo {
        total: 0,
        free: 0,
        highmark: 0,
    };
    // SAFETY: `info` is a live out-parameter.
    unsafe { wasm_runtime_get_mem_alloc_info(&mut info) };
    PoolInfo {
        total: info.total,
        free: info.free,
        highmark: info.highmark,
    }
}

/// Loads `bytes`, which WAMR keeps reading, and so must outlive the module.
pub fn load(bytes: &'static mut [u8]) -> Result<Module, ErrorText> {
    let mut error = [0 as c_char; 96];
    // SAFETY: `bytes` is static, and `error` has the size passed.
    let module = unsafe {
        wasm_runtime_load(
            bytes.as_mut_ptr(),
            bytes.len() as u32,
            error.as_mut_ptr(),
            96,
        )
    };
    if module.is_null() {
        return Err(ErrorText::from_c(error.as_ptr()));
    }
    Ok(Module(module))
}

/// Instantiates `module`, runs `goat_entry` once, and returns `goat_live_allocs`.
/// `after_env` receives the pool use once the instance and its stack exist.
pub fn run_once(
    module: Module,
    stack_bytes: u32,
    after_env: Option<&mut u32>,
) -> Result<u32, ErrorText> {
    let mut error = [0 as c_char; 96];
    let first = after_env.is_some();
    // SAFETY: each handle below is released once, in reverse order, on every path.
    unsafe {
        if first {
            natives::stage("instantiate");
        }
        let instance = wasm_runtime_instantiate(module.0, stack_bytes, 0, error.as_mut_ptr(), 96);
        if instance.is_null() {
            return Err(ErrorText::from_c(error.as_ptr()));
        }
        if first {
            natives::stage("exec-env");
        }
        let env = wasm_runtime_create_exec_env(instance, stack_bytes);
        let outcome = if env.is_null() {
            Err(ErrorText::new("no execution environment"))
        } else {
            if let Some(slot) = after_env {
                let info = pool_info();
                *slot = info.total - info.free;
            }
            if first {
                natives::stage("run");
            }
            let outcome = call(instance, env);
            wasm_runtime_destroy_exec_env(env);
            outcome
        };
        wasm_runtime_deinstantiate(instance);
        outcome
    }
}

/// An instance that lives across calls, for a program the host drives.
pub struct Running {
    instance: Instance,
    env: ExecEnv,
}

/// A function of a [`Running`] instance.
#[derive(Clone, Copy)]
pub struct Export(Function);

impl Running {
    pub fn new(module: Module, stack_bytes: u32) -> Result<Running, ErrorText> {
        let mut error = [0 as c_char; 96];
        // SAFETY: `error` has the size passed, and the instance is released by `drop`.
        unsafe {
            let instance =
                wasm_runtime_instantiate(module.0, stack_bytes, 0, error.as_mut_ptr(), 96);
            if instance.is_null() {
                return Err(ErrorText::from_c(error.as_ptr()));
            }
            let env = wasm_runtime_create_exec_env(instance, stack_bytes);
            if env.is_null() {
                wasm_runtime_deinstantiate(instance);
                return Err(ErrorText::new("no execution environment"));
            }
            Ok(Running { instance, env })
        }
    }

    pub fn export(&self, name: &CStr) -> Option<Export> {
        // SAFETY: the instance is live and `name` is a C string.
        let function = unsafe { wasm_runtime_lookup_function(self.instance, name.as_ptr()) };
        (!function.is_null()).then_some(Export(function))
    }

    /// Calls `export` with `args`, each one 32-bit cell, and returns its result,
    /// which is 0 for a function without one.
    pub fn call(&mut self, export: Export, args: &[u32]) -> Result<u32, ErrorText> {
        let mut cells = [0u32; 2];
        let Some(used) = cells.get_mut(..args.len()) else {
            return Err(ErrorText::new("too many arguments"));
        };
        used.copy_from_slice(args);
        // SAFETY: the function belongs to this instance, and `cells` holds its
        // arguments and has room for its result.
        let ran = unsafe {
            wasm_runtime_call_wasm(self.env, export.0, args.len() as u32, cells.as_mut_ptr())
        };
        if ran {
            Ok(cells[0])
        } else {
            // SAFETY: the instance is live.
            Err(ErrorText::from_c(unsafe {
                wasm_runtime_get_exception(self.instance)
            }))
        }
    }
}

impl Drop for Running {
    fn drop(&mut self) {
        // SAFETY: both handles are live and released once.
        unsafe {
            wasm_runtime_destroy_exec_env(self.env);
            wasm_runtime_deinstantiate(self.instance);
        }
    }
}

unsafe fn call(instance: Instance, env: ExecEnv) -> Result<u32, ErrorText> {
    // SAFETY: `instance` and `env` are live.
    unsafe {
        let entry = wasm_runtime_lookup_function(instance, c"goat_entry".as_ptr());
        let allocs = wasm_runtime_lookup_function(instance, c"goat_live_allocs".as_ptr());
        if entry.is_null() || allocs.is_null() {
            return Err(ErrorText::new(
                "module exports no goat_entry or goat_live_allocs",
            ));
        }
        let mut live = [0u32];
        if wasm_runtime_call_wasm(env, entry, 0, core::ptr::null_mut())
            && wasm_runtime_call_wasm(env, allocs, 0, live.as_mut_ptr())
        {
            Ok(live[0])
        } else {
            Err(ErrorText::from_c(wasm_runtime_get_exception(instance)))
        }
    }
}
