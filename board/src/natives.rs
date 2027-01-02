//! The raw WAMR natives behind [`crate::TABLE`], calling the installed
//! [`Board`]. Single threaded: the interpreter runs on one core and a native
//! never re-enters itself.

use core::cell::UnsafeCell;
use core::ffi::{c_char, c_void};
use core::fmt::{self, Write};

use goat_abi::imports::RuntimeImport;
use goat_abi::layout::{STR_BYTES, STR_LEN};

use crate::strip::{self, Strip};
use crate::{Board, Native, TABLE};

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

/// A zeroed buffer that text is written into and that always ends in a NUL,
/// for WAMR's C strings.
struct CText<const N: usize>([u8; N]);

impl<const N: usize> Write for CText<N> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let used = self.0.iter().position(|&b| b == 0).ok_or(fmt::Error)?;
        let end = used + text.len();
        if end >= N {
            return Err(fmt::Error);
        }
        self.0[used..end].copy_from_slice(text.as_bytes());
        Ok(())
    }
}

/// The C strings behind one [`NativeSymbol`].
struct SymbolText {
    module: CText<8>,
    name: CText<16>,
    signature: CText<8>,
}

/// WAMR keeps the symbol array it is given, and the strings it points to, so
/// both live for the whole program.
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

struct Texts(UnsafeCell<[SymbolText; TABLE.len()]>);

// SAFETY: as for `Symbols`.
unsafe impl Sync for Texts {}

static TEXTS: Texts = Texts(UnsafeCell::new(
    [const {
        SymbolText {
            module: CText([0; 8]),
            name: CText([0; 16]),
            signature: CText([0; 8]),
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
    let (str_len, str_bytes) = (u64::from(STR_LEN), u64::from(STR_BYTES));
    // SAFETY: each range is validated before it is read, and nothing runs in between.
    unsafe {
        let inst = wasm_runtime_get_module_inst(env);
        if !wasm_runtime_validate_app_addr(inst, at + str_len, 4) {
            return None;
        }
        let len = wasm_runtime_addr_app_to_native(inst, at + str_len)
            .cast::<u32>()
            .read_unaligned();
        if !wasm_runtime_validate_app_addr(inst, at + str_bytes, u64::from(len)) {
            return None;
        }
        let bytes = wasm_runtime_addr_app_to_native(inst, at + str_bytes).cast::<u8>();
        Some(core::slice::from_raw_parts(bytes, len as usize))
    }
}

fn write_number(x: f64) {
    let _ = goat_abi::number::write_number(&mut Serial, x);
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

unsafe fn with_strip(env: ExecEnv, call: impl FnOnce(&mut dyn Strip)) {
    match board().strip() {
        Some(strip) => call(strip),
        // SAFETY: `env` is the running native's.
        None => unsafe {
            wasm_runtime_set_exception(
                wasm_runtime_get_module_inst(env),
                c"this board has no strip".as_ptr(),
            );
        },
    }
}

unsafe extern "C" fn strip_set(env: ExecEnv, args: *mut u64) {
    // SAFETY: WAMR passes one 64-bit slot per parameter.
    let [index, red, green, blue] = unsafe { *args.cast::<[i64; 4]>() };
    unsafe { with_strip(env, |lights| strip::set(lights, index, red, green, blue)) };
}

unsafe extern "C" fn strip_show(env: ExecEnv, args: *mut u64) {
    let pin = unsafe { *args } as i64;
    unsafe { with_strip(env, |lights| strip::show(lights, pin)) };
}

fn raw(native: Native) -> RawNative {
    match native {
        Native::Runtime(RuntimeImport::PrintNumber) => print_number,
        Native::Runtime(RuntimeImport::PrintBool) => print_bool,
        Native::Runtime(RuntimeImport::PrintInt) => print_int,
        Native::Runtime(RuntimeImport::PrintString) => print_string,
        Native::Runtime(RuntimeImport::WriteNumber) => write_number_native,
        Native::Runtime(RuntimeImport::WriteInt) => write_int,
        Native::Runtime(RuntimeImport::WriteString) => write_string,
        Native::Runtime(RuntimeImport::WriteEnd) => write_end,
        Native::Runtime(RuntimeImport::Trap) => trap,
        Native::GpioWrite => gpio_write,
        Native::TimerDelay => timer_delay,
        Native::TimerMillis => timer_millis,
        Native::SerialPrint => serial_print,
        Native::StripSet => strip_set,
        Native::StripShow => strip_show,
    }
}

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
        let texts = &mut *TEXTS.0.get();
        for (i, native) in TABLE.into_iter().enumerate() {
            let text = &mut texts[i];
            let written = text.module.write_str(native.module()).is_ok()
                && text.name.write_str(native.name()).is_ok()
                && native.signature(&mut text.signature).is_ok();
            if !written {
                return false;
            }
            symbols[i] = NativeSymbol {
                symbol: text.name.0.as_ptr().cast(),
                func_ptr: raw(native) as *mut c_void,
                signature: text.signature.0.as_ptr().cast(),
                attachment: core::ptr::null_mut(),
            };
        }
        let mut start = 0;
        while start < TABLE.len() {
            let module = TABLE[start].module();
            let mut end = start;
            while end < TABLE.len() && TABLE[end].module() == module {
                end += 1;
            }
            if !wasm_runtime_register_natives_raw(
                texts[start].module.0.as_ptr().cast(),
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
