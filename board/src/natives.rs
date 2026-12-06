//! The raw WAMR natives behind [`crate::TABLE`], calling the installed
//! [`Board`]. Single threaded: the interpreter runs on one core and a native
//! never re-enters itself.

use core::cell::UnsafeCell;
use core::ffi::{CStr, c_char, c_void};
use core::fmt::Write;

use crate::{Board, TABLE};

/// Where a goat string object keeps its length and its bytes (`docs/mir.md`).
const STR_LEN: u64 = 8;
const STR_BYTES: u64 = 12;

type ExecEnv = *mut c_void;
type ModuleInst = *mut c_void;
type RawNative = unsafe extern "C" fn(ExecEnv, *mut u64);

#[repr(C)]
struct NativeSymbol {
    symbol: *const c_char,
    func_ptr: *mut c_void,
    signature: *const c_char,
    attachment: *mut c_void,
}

unsafe extern "C" {
    fn wasm_runtime_get_module_inst(env: ExecEnv) -> ModuleInst;
    fn wasm_runtime_validate_app_addr(inst: ModuleInst, offset: u64, size: u64) -> bool;
    fn wasm_runtime_addr_app_to_native(inst: ModuleInst, offset: u64) -> *mut c_void;
    fn wasm_runtime_set_exception(inst: ModuleInst, message: *const c_char);
    fn wasm_runtime_register_natives_raw(
        module: *const c_char,
        symbols: *mut NativeSymbol,
        count: u32,
    ) -> bool;
}

struct Installed(UnsafeCell<Option<&'static mut dyn Board>>);

// SAFETY: boards run the interpreter on one core, so there is no concurrent access.
unsafe impl Sync for Installed {}

static BOARD: Installed = Installed(UnsafeCell::new(None));

/// WAMR keeps the symbol array it is given, so it lives for the whole program.
struct Symbols(UnsafeCell<[NativeSymbol; TABLE.len()]>);

// SAFETY: written once by `register` before the interpreter runs.
unsafe impl Sync for Symbols {}

static SYMBOLS: Symbols = Symbols(UnsafeCell::new(
    [const {
        NativeSymbol {
            symbol: core::ptr::null(),
            func_ptr: core::ptr::null_mut(),
            signature: core::ptr::null(),
            attachment: core::ptr::null_mut(),
        }
    }; TABLE.len()],
));

pub fn board() -> &'static mut dyn Board {
    // SAFETY: `register` runs before any native can be called, and natives do not nest.
    unsafe { (*BOARD.0.get()).as_deref_mut().expect("board installed") }
}

/// A `fmt::Write` that sends what it is given to the board's serial console.
pub struct Serial;

impl Write for Serial {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        board().serial_write(text.as_bytes());
        Ok(())
    }
}

/// Announces a boot stage, so a console log shows where a hang stopped.
pub fn stage(name: &str) {
    let _ = writeln!(Serial, "goat: stage {name}");
}

/// The bytes of the goat string object at `at`, if it lies inside the module's memory.
unsafe fn goat_string<'a>(env: ExecEnv, at: u64) -> Option<&'a [u8]> {
    // SAFETY: each range is validated before it is read, and nothing runs in between.
    unsafe {
        let inst = wasm_runtime_get_module_inst(env);
        if !wasm_runtime_validate_app_addr(inst, at + STR_LEN, 4) {
            return None;
        }
        let len = wasm_runtime_addr_app_to_native(inst, at + STR_LEN)
            .cast::<u32>()
            .read_unaligned();
        if !wasm_runtime_validate_app_addr(inst, at + STR_BYTES, u64::from(len)) {
            return None;
        }
        let bytes = wasm_runtime_addr_app_to_native(inst, at + STR_BYTES).cast::<u8>();
        Some(core::slice::from_raw_parts(bytes, len as usize))
    }
}

fn write_number(x: f64) {
    let _ = crate::format::write_number(&mut Serial, x);
}

unsafe fn arg_f64(args: *mut u64) -> f64 {
    // SAFETY: WAMR passes one 64-bit slot per parameter.
    f64::from_bits(unsafe { *args })
}

unsafe extern "C" fn print_number(_: ExecEnv, args: *mut u64) {
    write_number(unsafe { arg_f64(args) });
    board().serial_write(b"\n");
}

unsafe extern "C" fn print_bool(_: ExecEnv, args: *mut u64) {
    let text = if unsafe { *args } as u32 != 0 {
        "true\n"
    } else {
        "false\n"
    };
    board().serial_write(text.as_bytes());
}

unsafe extern "C" fn print_int(_: ExecEnv, args: *mut u64) {
    let _ = writeln!(Serial, "{}", unsafe { *args } as i64);
}

unsafe extern "C" fn print_string(env: ExecEnv, args: *mut u64) {
    if let Some(text) = unsafe { goat_string(env, u64::from(*args as u32)) } {
        board().serial_write(text);
        board().serial_write(b"\n");
    }
}

unsafe extern "C" fn write_number_native(_: ExecEnv, args: *mut u64) {
    write_number(unsafe { arg_f64(args) });
}

unsafe extern "C" fn write_int(_: ExecEnv, args: *mut u64) {
    let _ = write!(Serial, "{}", unsafe { *args } as i64);
}

unsafe extern "C" fn write_string(env: ExecEnv, args: *mut u64) {
    if let Some(text) = unsafe { goat_string(env, u64::from(*args as u32)) } {
        board().serial_write(text);
    }
}

unsafe extern "C" fn write_end(_: ExecEnv, _: *mut u64) {
    board().serial_write(b"\n");
}

/// The message of the last `trap`, which WAMR reads after the native returns.
struct Message(UnsafeCell<[u8; 96]>);

// SAFETY: one thread writes it, and only before WAMR reads it.
unsafe impl Sync for Message {}

static MESSAGE: Message = Message(UnsafeCell::new([0; 96]));

unsafe extern "C" fn trap(env: ExecEnv, args: *mut u64) {
    unsafe {
        let text = goat_string(env, u64::from(*args as u32)).unwrap_or(b"");
        let buffer = &mut *MESSAGE.0.get();
        let len = text.len().min(buffer.len() - 1);
        buffer[..len].copy_from_slice(&text[..len]);
        buffer[len] = 0;
        wasm_runtime_set_exception(wasm_runtime_get_module_inst(env), buffer.as_ptr().cast());
    }
}

unsafe extern "C" fn gpio_write(_: ExecEnv, args: *mut u64) {
    let (pin, on) = unsafe { (*args, *args.add(1)) };
    board().gpio_write(pin as u32, on as u32 != 0);
}

unsafe extern "C" fn timer_delay(_: ExecEnv, args: *mut u64) {
    board().delay_ms(unsafe { *args } as u32);
}

unsafe extern "C" fn timer_millis(_: ExecEnv, args: *mut u64) {
    unsafe { *args = u64::from(board().millis()) };
}

unsafe extern "C" fn serial_print(env: ExecEnv, args: *mut u64) {
    if let Some(text) = unsafe { goat_string(env, u64::from(*args as u32)) } {
        board().serial_write(b"goat: ");
        board().serial_write(text);
        board().serial_write(b"\n");
    }
}

/// The implementations, in the order of [`TABLE`].
static IMPLS: [(&CStr, RawNative); TABLE.len()] = [
    (c"print-number", print_number),
    (c"print-bool", print_bool),
    (c"print-int", print_int),
    (c"print-string", print_string),
    (c"write-number", write_number_native),
    (c"write-int", write_int),
    (c"write-string", write_string),
    (c"write-end", write_end),
    (c"trap", trap),
    (c"write", gpio_write),
    (c"delay", timer_delay),
    (c"millis", timer_millis),
    (c"print", serial_print),
];

/// Installs `board` and registers every native in [`TABLE`] with WAMR. Must run
/// after the runtime is initialised and before a module is loaded.
///
/// # Safety
/// Call once, from the thread that runs the interpreter.
pub unsafe fn register(board: &'static mut dyn Board) -> bool {
    // SAFETY: first and only writes, before the interpreter runs.
    unsafe {
        *BOARD.0.get() = Some(board);
        let symbols = &mut *SYMBOLS.0.get();
        let mut start = 0;
        while start < TABLE.len() {
            let module = TABLE[start].module;
            let mut end = start;
            while end < TABLE.len() && TABLE[end].module == module {
                let (name, func) = IMPLS[end];
                if name != TABLE[end].name {
                    return false;
                }
                symbols[end] = NativeSymbol {
                    symbol: name.as_ptr(),
                    func_ptr: func as *mut c_void,
                    signature: TABLE[end].signature.as_ptr(),
                    attachment: core::ptr::null_mut(),
                };
                end += 1;
            }
            if !wasm_runtime_register_natives_raw(
                module.as_ptr(),
                symbols[start..].as_mut_ptr(),
                (end - start) as u32,
            ) {
                return false;
            }
            start = end;
        }
        true
    }
}
