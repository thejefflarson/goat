//! The host a natively compiled goat program runs against on a board: the
//! `goat_host` table and `goat_instance` the generated code reads (ADR 0042),
//! backed by the board's [`Board`]. Where the WAMR path loads a module, this
//! path links the program's object into the firmware and calls its
//! `goat_main`. Single threaded, like the interpreter: a table function never
//! re-enters itself.
//!
//! The structs mirror `native/src/abi.rs`, which the desktop host uses, and
//! must agree with the layout `goat_llvm` emits; the assertions below pin the
//! 32-bit layout that `goat_llvm::layout_probe` gives for riscv32.

use core::ffi::c_void;
use core::fmt::{self, Write};

use goat_abi::layout::{FREE_LISTS, HOST_VERSION, INSTANCE_VERSION};

use crate::Board;

pub type Ctx = *mut c_void;

/// The program's export: `(host, ctx, instance) -> status`, 0 when the table
/// and the instance are as new as the code needs.
pub type GoatMain = unsafe extern "C" fn(*const GoatHost, Ctx, *mut GoatInstance) -> i32;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct GoatHost {
    pub version: u32,
    pub print_number: unsafe extern "C" fn(Ctx, f64),
    pub print_bool: unsafe extern "C" fn(Ctx, i32),
    pub print_int: unsafe extern "C" fn(Ctx, i64),
    pub print_string: unsafe extern "C" fn(Ctx, *const u8, u64),
    pub write_number: unsafe extern "C" fn(Ctx, f64),
    pub write_string: unsafe extern "C" fn(Ctx, *const u8, u64),
    pub write_end: unsafe extern "C" fn(Ctx),
    pub write_int: unsafe extern "C" fn(Ctx, i64),
    pub trap: unsafe extern "C" fn(Ctx, *const u8, u64) -> !,
    pub scene_begin: unsafe extern "C" fn(Ctx),
    pub scene_end: unsafe extern "C" fn(Ctx),
    pub scene_frame: unsafe extern "C" fn(Ctx, *const u8, u64),
    pub turtle_forward: unsafe extern "C" fn(Ctx, f64),
    pub turtle_back: unsafe extern "C" fn(Ctx, f64),
    pub turtle_left: unsafe extern "C" fn(Ctx, f64),
    pub turtle_right: unsafe extern "C" fn(Ctx, f64),
    pub turtle_pen_up: unsafe extern "C" fn(Ctx),
    pub turtle_pen_down: unsafe extern "C" fn(Ctx),
    pub turtle_color: unsafe extern "C" fn(Ctx, *const u8, u64),
    pub foreign: unsafe extern "C" fn(
        Ctx,
        *const u8,
        u64,
        *const u8,
        u64,
        *const GoatValue,
        u64,
        *mut GoatValue,
    ),
}

const VALUE_UNIT: u32 = 0;
const VALUE_INT: u32 = 2;
const VALUE_BOOL: u32 = 3;
const VALUE_STR: u32 = 4;

/// An argument or result of a `foreign` call: `a` holds the integer, the bool
/// (0 or 1) or the string's address, and `b` the string's length.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct GoatValue {
    pub tag: u32,
    pub a: u64,
    pub b: u64,
}

/// What the generated code keeps for one running program instead of globals.
#[repr(C)]
pub struct GoatInstance {
    pub version: u32,
    pub live: u32,
    pub depth: u32,
    pub site_start: u32,
    pub site_end: u32,
    pub heap: *mut u8,
    pub heap_size: u64,
    pub host: *const GoatHost,
    pub ctx: Ctx,
    pub spill: [u64; 8],
    pub heap_top: u64,
    pub allocs: u64,
    pub free: [*mut u8; FREE_LISTS],
    pub update: *mut u8,
    pub draw: *mut u8,
    pub sites: *mut u8,
    pub frame: *mut u8,
    pub frame_len: u32,
    pub frame_cap: u32,
    pub stack_limit: *const u8,
}

#[cfg(target_pointer_width = "32")]
const _: () = {
    use core::mem::{offset_of, size_of};
    assert!(size_of::<GoatHost>() == 84);
    assert!(offset_of!(GoatHost, foreign) == 80);
    assert!(size_of::<GoatValue>() == 24);
    assert!(offset_of!(GoatInstance, heap) == 20);
    assert!(offset_of!(GoatInstance, heap_size) == 24);
    assert!(offset_of!(GoatInstance, host) == 32);
    assert!(offset_of!(GoatInstance, spill) == 40);
    assert!(offset_of!(GoatInstance, heap_top) == 104);
    assert!(offset_of!(GoatInstance, free) == 120);
    assert!(offset_of!(GoatInstance, stack_limit) == 364);
    assert!(size_of::<GoatInstance>() == 368);
};

impl GoatInstance {
    /// An instance whose heap is `heap_size` bytes at `heap`, 8-byte aligned
    /// and zeroed, with nothing allocated.
    fn new(heap: *mut u8, heap_size: usize) -> GoatInstance {
        GoatInstance {
            version: INSTANCE_VERSION,
            live: 0,
            depth: 0,
            site_start: u32::MAX,
            site_end: 0,
            heap,
            heap_size: heap_size as u64,
            host: core::ptr::null(),
            ctx: core::ptr::null_mut(),
            spill: [0; 8],
            heap_top: 0,
            allocs: 0,
            free: [core::ptr::null_mut(); FREE_LISTS],
            update: core::ptr::null_mut(),
            draw: core::ptr::null_mut(),
            sites: core::ptr::null_mut(),
            frame: core::ptr::null_mut(),
            frame_len: 0,
            frame_cap: 0,
            stack_limit: core::ptr::null(),
        }
    }

    /// Zeroes the part of the heap the last run used and starts over, as a
    /// fresh instance would.
    fn reset(&mut self) {
        // SAFETY: `heap_top` bytes at `heap` are inside the region `new` was given.
        unsafe { core::ptr::write_bytes(self.heap, 0, self.heap_top as usize) };
        *self = GoatInstance::new(self.heap, self.heap_size as usize);
    }
}

/// What the table functions reach through `ctx`.
struct Host {
    board: &'static mut dyn Board,
    instance: *const GoatInstance,
}

/// A `fmt::Write` onto the board's serial console.
struct Serial<'a>(&'a mut dyn Board);

impl Write for Serial<'_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0.serial_write(text.as_bytes());
        Ok(())
    }
}

/// # Safety
/// `ctx` is the `Host` that `run` (or a test) passed to the program, alive for
/// the call.
unsafe fn host<'a>(ctx: Ctx) -> &'a mut Host {
    // SAFETY: the caller's contract.
    unsafe { &mut *ctx.cast::<Host>() }
}

/// # Safety
/// `bytes` points at `len` readable bytes, as the table's contract says.
unsafe fn text<'a>(bytes: *const u8, len: u64) -> &'a [u8] {
    if len == 0 {
        return &[];
    }
    // SAFETY: the caller's contract.
    unsafe { core::slice::from_raw_parts(bytes, len as usize) }
}

unsafe extern "C" fn print_number(ctx: Ctx, x: f64) {
    let board = unsafe { &mut *host(ctx).board };
    let _ = goat_abi::number::write_number(&mut Serial(board), x);
    board.serial_write(b"\n");
}

unsafe extern "C" fn print_bool(ctx: Ctx, b: i32) {
    let line = goat_abi::number::format_bool(b != 0);
    let board = unsafe { &mut *host(ctx).board };
    board.serial_write(line.as_bytes());
    board.serial_write(b"\n");
}

unsafe extern "C" fn print_int(ctx: Ctx, n: i64) {
    let _ = writeln!(Serial(unsafe { &mut *host(ctx).board }), "{n}");
}

unsafe extern "C" fn print_string(ctx: Ctx, bytes: *const u8, len: u64) {
    let board = unsafe { &mut *host(ctx).board };
    board.serial_write(unsafe { text(bytes, len) });
    board.serial_write(b"\n");
}

unsafe extern "C" fn write_number(ctx: Ctx, x: f64) {
    let _ = goat_abi::number::write_number(&mut Serial(unsafe { &mut *host(ctx).board }), x);
}

unsafe extern "C" fn write_int(ctx: Ctx, n: i64) {
    let _ = write!(Serial(unsafe { &mut *host(ctx).board }), "{n}");
}

unsafe extern "C" fn write_string(ctx: Ctx, bytes: *const u8, len: u64) {
    unsafe { host(ctx).board.serial_write(text(bytes, len)) };
}

unsafe extern "C" fn write_end(ctx: Ctx) {
    unsafe { host(ctx).board.serial_write(b"\n") };
}

/// Reports `message` forever: a trap leaves the instance dead, and there is
/// nothing to return to. The console repeats it, as `driver::halt` does, so a
/// terminal that attaches late still sees it.
fn halt(host: &mut Host, message: &[u8]) -> ! {
    // SAFETY: `instance` is the one `run` is running, alive until it returns.
    let site = unsafe { host.instance.as_ref() }
        .filter(|instance| instance.site_start != u32::MAX)
        .map(|instance| (instance.site_start, instance.site_end));
    loop {
        let board = &mut *host.board;
        board.serial_write(b"goat: trap: ");
        board.serial_write(message);
        if let Some((start, end)) = site {
            let _ = write!(Serial(board), " (source bytes {start}..{end})");
        }
        board.serial_write(b"\n");
        board.delay_ms(1000);
    }
}

unsafe extern "C" fn trap(ctx: Ctx, bytes: *const u8, len: u64) -> ! {
    halt(unsafe { host(ctx) }, unsafe { text(bytes, len) })
}

unsafe extern "C" fn no_vocabulary(ctx: Ctx) {
    halt(
        unsafe { host(ctx) },
        b"the scene and turtle are not on a board",
    )
}

unsafe extern "C" fn no_vocabulary_number(ctx: Ctx, _: f64) {
    unsafe { no_vocabulary(ctx) }
}

unsafe extern "C" fn no_vocabulary_text(ctx: Ctx, _: *const u8, _: u64) {
    unsafe { no_vocabulary(ctx) }
}

/// Where a `foreign` call's string argument lives: the generated code passes the
/// address of bytes in the program's heap, widened to 64 bits.
unsafe fn string_arg<'a>(value: &GoatValue) -> Option<&'a [u8]> {
    (value.tag == VALUE_STR).then(|| unsafe { text(value.a as usize as *const u8, value.b) })
}

fn integer(value: &GoatValue) -> Option<i64> {
    (value.tag == VALUE_INT).then_some(value.a as i64)
}

/// The natives of [`crate::TABLE`], by module and name, called with the
/// program's tagged arguments. `None` when the call does not match one.
unsafe fn call_native(
    board: &mut dyn Board,
    module: &[u8],
    name: &[u8],
    args: &[GoatValue],
    result: &mut GoatValue,
) -> Option<()> {
    match (module, name, args) {
        (b"gpio", b"write", [pin, on]) if on.tag == VALUE_BOOL => {
            board.gpio_write(u32::try_from(integer(pin)?).ok()?, on.a != 0);
        }
        (b"timer", b"delay", [ms]) => board.delay_ms(u32::try_from(integer(ms)?).ok()?),
        (b"timer", b"millis", []) => {
            *result = GoatValue {
                tag: VALUE_INT,
                a: u64::from(board.millis()),
                b: 0,
            };
        }
        (b"serial", b"print", [line]) => {
            let line = unsafe { string_arg(line)? };
            board.serial_write(b"goat: ");
            board.serial_write(line);
            board.serial_write(b"\n");
        }
        _ => return None,
    }
    Some(())
}

unsafe extern "C" fn foreign(
    ctx: Ctx,
    module: *const u8,
    module_len: u64,
    name: *const u8,
    name_len: u64,
    args: *const GoatValue,
    count: u64,
    result: *mut GoatValue,
) {
    let host = unsafe { host(ctx) };
    let (module, name) = unsafe { (text(module, module_len), text(name, name_len)) };
    let args = if count == 0 {
        &[]
    } else {
        unsafe { core::slice::from_raw_parts(args, count as usize) }
    };
    let result = unsafe { &mut *result };
    *result = GoatValue {
        tag: VALUE_UNIT,
        a: 0,
        b: 0,
    };
    if unsafe { call_native(&mut *host.board, module, name, args, result) }.is_none() {
        let _ = writeln!(
            Serial(&mut *host.board),
            "goat: no native {}.{} with these arguments",
            core::str::from_utf8(module).unwrap_or("?"),
            core::str::from_utf8(name).unwrap_or("?"),
        );
        halt(host, b"unknown foreign function");
    }
}

/// The table every program is called with.
pub const TABLE: GoatHost = GoatHost {
    version: HOST_VERSION,
    print_number,
    print_bool,
    print_int,
    print_string,
    write_number,
    write_string,
    write_end,
    write_int,
    trap,
    scene_begin: no_vocabulary,
    scene_end: no_vocabulary,
    scene_frame: no_vocabulary_text,
    turtle_forward: no_vocabulary_number,
    turtle_back: no_vocabulary_number,
    turtle_left: no_vocabulary_number,
    turtle_right: no_vocabulary_number,
    turtle_pen_up: no_vocabulary,
    turtle_pen_down: no_vocabulary,
    turtle_color: no_vocabulary_text,
    foreign,
};

/// What a chip's firmware supplies besides its [`Board`].
pub struct Layout {
    /// The program's heap: zeroed, 8-byte aligned, as large as the board can spare.
    pub heap: &'static mut [u8],
    /// Bytes of C stack used so far, from a painted stack.
    pub stack_peak: fn() -> usize,
}

/// One run of the program: its outcome (the live allocations it left, or the
/// status of a table or instance older than the code) and how much of the heap
/// it used.
fn run_once(
    program: GoatMain,
    host: &mut Host,
    instance: &mut GoatInstance,
) -> (Result<u32, i32>, u64) {
    host.instance = instance;
    let ctx: Ctx = (host as *mut Host).cast();
    // SAFETY: the table, the context and the instance outlive the call, and a
    // trap never returns into the program.
    let status = unsafe { program(&TABLE, ctx, instance) };
    let outcome = if status == 0 {
        Ok(instance.live)
    } else {
        Err(status)
    };
    (outcome, instance.heap_top)
}

/// Runs `program` on `board` every two seconds, reporting each run's heap use
/// and the stack's peak over serial. Call once, after the chip is set up.
pub fn run(board: &'static mut dyn Board, layout: Layout, program: GoatMain) -> ! {
    let Layout { heap, stack_peak } = layout;
    let heap_bytes = heap.len();
    let mut host = Host {
        board,
        instance: core::ptr::null(),
    };
    if !(heap.as_ptr() as usize).is_multiple_of(8) {
        halt(&mut host, b"the heap is not 8-byte aligned");
    }
    let _ = writeln!(
        Serial(&mut *host.board),
        "goat: native, heap {heap_bytes} bytes"
    );
    let mut instance = GoatInstance::new(heap.as_mut_ptr(), heap_bytes);
    let mut cycle = 0u32;
    loop {
        let (outcome, used) = run_once(program, &mut host, &mut instance);
        let board = &mut *host.board;
        if cycle == 0 {
            let _ = writeln!(Serial(board), "goat: first run {outcome:?}");
        }
        let _ = writeln!(
            Serial(board),
            "goat: heap used {used} of {heap_bytes}; cycle {cycle} {outcome:?}, c-stack peak {} bytes",
            stack_peak()
        );
        cycle = cycle.wrapping_add(1);
        board.delay_ms(2000);
        instance.reset();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::string::String;
    use std::vec::Vec;

    #[derive(Default)]
    struct Recorder {
        serial: Vec<u8>,
        pins: Vec<(u32, bool)>,
        delays: Vec<u32>,
    }

    impl Board for Recorder {
        fn gpio_write(&mut self, pin: u32, on: bool) {
            self.pins.push((pin, on));
        }
        fn delay_ms(&mut self, ms: u32) {
            self.delays.push(ms);
        }
        fn millis(&mut self) -> u32 {
            1234
        }
        fn serial_write(&mut self, bytes: &[u8]) {
            self.serial.extend_from_slice(bytes);
        }
    }

    /// A host over a leaked `Recorder`, which the test reads back through `board`.
    struct Rig {
        host: Host,
        board: *const Recorder,
    }

    impl Rig {
        fn new() -> Rig {
            let board: &'static mut Recorder = std::boxed::Box::leak(std::boxed::Box::default());
            let probe: *const Recorder = board;
            Rig {
                host: Host {
                    board,
                    instance: core::ptr::null(),
                },
                board: probe,
            }
        }

        fn ctx(&mut self) -> Ctx {
            (&mut self.host as *mut Host).cast()
        }

        fn board(&self) -> &Recorder {
            // SAFETY: the recorder is leaked, so it outlives the rig.
            unsafe { &*self.board }
        }

        fn serial(&self) -> String {
            String::from_utf8(self.board().serial.clone()).unwrap()
        }
    }

    fn int(n: i64) -> GoatValue {
        GoatValue {
            tag: VALUE_INT,
            a: n as u64,
            b: 0,
        }
    }

    fn string(text: &'static str) -> GoatValue {
        GoatValue {
            tag: VALUE_STR,
            a: text.as_ptr() as usize as u64,
            b: text.len() as u64,
        }
    }

    #[test]
    fn the_print_functions_print_what_a_goat_program_prints() {
        let mut rig = Rig::new();
        let ctx = rig.ctx();
        unsafe {
            (TABLE.print_int)(ctx, -42);
            (TABLE.print_number)(ctx, 2.5);
            (TABLE.print_number)(ctx, 3.0);
            (TABLE.print_bool)(ctx, 1);
            (TABLE.print_string)(ctx, b"hi".as_ptr(), 2);
            (TABLE.write_string)(ctx, b"a".as_ptr(), 1);
            (TABLE.write_int)(ctx, 7);
            (TABLE.write_number)(ctx, 0.5);
            (TABLE.write_end)(ctx);
        }
        assert_eq!(rig.serial(), "-42\n2.5\n3\ntrue\nhi\na70.5\n");
    }

    #[test]
    fn a_foreign_call_reaches_the_boards_hardware() {
        let mut rig = Rig::new();
        let ctx = rig.ctx();
        let call = |module: &str, name: &str, args: &[GoatValue]| {
            let mut result = int(0);
            unsafe {
                (TABLE.foreign)(
                    ctx,
                    module.as_ptr(),
                    module.len() as u64,
                    name.as_ptr(),
                    name.len() as u64,
                    args.as_ptr(),
                    args.len() as u64,
                    &mut result,
                );
            }
            result
        };
        let on = GoatValue {
            tag: VALUE_BOOL,
            a: 1,
            b: 0,
        };
        call("gpio", "write", &[int(2), on]);
        call("timer", "delay", &[int(500)]);
        call("serial", "print", &[string("blinking")]);
        let millis = call("timer", "millis", &[]);
        assert_eq!((millis.tag, millis.a), (VALUE_INT, 1234));
        assert_eq!(rig.board().pins, [(2, true)]);
        assert_eq!(rig.board().delays, [500]);
        assert_eq!(rig.serial(), "goat: blinking\n");
    }

    #[test]
    fn a_call_that_matches_no_native_is_refused() {
        let mut board = Recorder::default();
        let mut refused = |module: &[u8], name: &[u8], args: &[GoatValue]| {
            let mut result = int(0);
            unsafe { call_native(&mut board, module, name, args, &mut result) }.is_none()
        };
        assert!(refused(b"gpio", b"read", &[int(2)]));
        assert!(refused(b"gpio", b"write", &[int(2)]));
        assert!(refused(b"gpio", b"write", &[int(-1), int(1)]));
        assert!(refused(b"timer", b"delay", &[int(-5)]));
        assert!(board.pins.is_empty() && board.delays.is_empty());
    }

    extern "C" fn counts_two_allocations(
        host: *const GoatHost,
        ctx: Ctx,
        instance: *mut GoatInstance,
    ) -> i32 {
        // SAFETY: `run_once` passes the table and an instance it owns.
        unsafe {
            ((*host).print_int)(ctx, 9);
            (*instance).live = 2;
            (*instance).heap_top = 16;
            *(*instance).heap = 0xAA;
        }
        0
    }

    extern "C" fn too_old(_: *const GoatHost, _: Ctx, _: *mut GoatInstance) -> i32 {
        2
    }

    #[test]
    fn a_run_reports_its_live_allocations_and_heap_use() {
        let mut rig = Rig::new();
        let heap = std::boxed::Box::leak(std::vec![0u64; 4].into_boxed_slice());
        let mut instance = GoatInstance::new(heap.as_mut_ptr().cast(), 32);
        let (outcome, used) = run_once(counts_two_allocations, &mut rig.host, &mut instance);
        assert_eq!((outcome, used), (Ok(2), 16));
        assert_eq!(rig.serial(), "9\n");

        instance.reset();
        assert_eq!(heap[0], 0);
        assert_eq!(
            (instance.live, instance.heap_top, instance.heap_size),
            (0, 0, 32)
        );

        let (outcome, _) = run_once(too_old, &mut rig.host, &mut instance);
        assert_eq!(outcome, Err(2));
    }
}
