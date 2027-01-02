//! The host a natively compiled goat program runs against on a board: the
//! `goat_host` table and `goat_instance` the generated code reads (ADR 0042),
//! backed by the board's [`Board`]. Where the WAMR path loads a module, this
//! path links the program's object into the firmware and calls its
//! `goat_main`. Single threaded, like the interpreter: a table function never
//! re-enters itself.
//!
//! The structs are `goat_abi::host_abi`, shared with the desktop host, and must
//! agree with the layout `goat_llvm` emits; the assertions below pin the 32-bit
//! layout that `goat_llvm::layout_probe` gives for riscv32.

use core::convert::Infallible;
use core::ffi::{CStr, c_void};
use core::fmt::{self, Write};

pub use goat_abi::host_abi::{Ctx, GoatHost, GoatInstance};
use goat_abi::host_abi::{GoatValue, VALUE_BOOL, VALUE_INT, VALUE_STR, VALUE_UNIT};
use goat_abi::layout::HOST_VERSION;

use crate::Board;
use crate::events::{self, App, Event, Handled};
use crate::ring::Ring;
use crate::strip;

/// The program's export: `(host, ctx, instance) -> status`, 0 when the table
/// and the instance are as new as the code needs.
pub type GoatMain = unsafe extern "C" fn(*const GoatHost, Ctx, *mut GoatInstance) -> i32;

/// Zeroes the part of the heap the last run used and starts over, as a fresh
/// instance would.
fn reset(instance: &mut GoatInstance) {
    // SAFETY: `heap_top` bytes at `heap` are inside the region the instance was given.
    unsafe { core::ptr::write_bytes(instance.heap, 0, instance.heap_top as usize) };
    *instance = GoatInstance::empty(instance.heap, instance.heap_size);
}

#[cfg(target_pointer_width = "32")]
const _: () = {
    use core::mem::{offset_of, size_of};
    assert!(size_of::<GoatHost>() == 88);
    assert!(offset_of!(GoatHost, refill) == 84);
    assert!(offset_of!(GoatHost, foreign) == 80);
    assert!(size_of::<GoatValue>() == 24);
    assert!(offset_of!(GoatInstance, heap) == 20);
    assert!(offset_of!(GoatInstance, heap_size) == 24);
    assert!(offset_of!(GoatInstance, host) == 32);
    assert!(offset_of!(GoatInstance, spill) == 40);
    assert!(offset_of!(GoatInstance, heap_top) == 104);
    assert!(offset_of!(GoatInstance, free) == 120);
    assert!(offset_of!(GoatInstance, stack_limit) == 364);
    assert!(offset_of!(GoatInstance, heap_share) == 368);
    assert!(size_of::<GoatInstance>() == 376);
};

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
        (b"strip", b"set", [index, red, green, blue]) => strip::set(
            board.strip()?,
            integer(index)?,
            integer(red)?,
            integer(green)?,
            integer(blue)?,
        ),
        (b"strip", b"show", [pin]) => strip::show(board.strip()?, integer(pin)?),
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
    if module == b"strip" && host.board.strip().is_none() {
        halt(host, b"this board has no strip");
    }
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

/// The board's instance owns one region, so a fresh block comes from it alone.
unsafe extern "C" fn refill(_: Ctx, instance: *mut GoatInstance, bytes: u64) -> *mut u8 {
    // SAFETY: the generated code passes the instance it is running in.
    unsafe { (*instance).bump(bytes) }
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
    refill,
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

/// The host and empty instance a program runs on, announced over serial.
fn boot(board: &'static mut dyn Board, heap: &'static mut [u8]) -> (Host, GoatInstance) {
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
    let instance = GoatInstance::empty(heap.as_mut_ptr(), heap_bytes as u64);
    (host, instance)
}

/// Runs `program` on `board` every two seconds, reporting each run's heap use
/// and the stack's peak over serial. Call once, after the chip is set up.
pub fn run(board: &'static mut dyn Board, layout: Layout, program: GoatMain) -> ! {
    let stack_peak = layout.stack_peak;
    let (mut host, mut instance) = boot(board, layout.heap);
    let heap_bytes = instance.heap_size;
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
        reset(&mut instance);
    }
}

type Model = *mut c_void;
type Payload = *mut c_void;

/// `goat_board_app`, which the object of a program with `init`, `update` and
/// `draw` defines in place of `goat_main`.
#[repr(C)]
pub struct BoardApp {
    setup: unsafe extern "C" fn(*const GoatHost, Ctx, *mut GoatInstance) -> Model,
    update: unsafe extern "C" fn(*const GoatHost, Ctx, *mut GoatInstance, Model, Payload) -> Model,
    draw: unsafe extern "C" fn(*const GoatHost, Ctx, *mut GoatInstance, Model),
    release_model: unsafe extern "C" fn(*const GoatHost, Ctx, *mut GoatInstance, Model),
    shutdown: unsafe extern "C" fn(*const GoatHost, Ctx, *mut GoatInstance),
    /// The labels of the events `update` handles, each ending in a NUL, then an
    /// empty one.
    subscriptions: *const u8,
    /// Their constructors, in the same order. Each takes the table, context and
    /// instance, then the event's one number.
    constructors: *const *const c_void,
}

// SAFETY: read-only data and code the linker placed.
unsafe impl Sync for BoardApp {}

/// Every event `update` handles, with its constructor.
///
/// # Safety
/// `app` is the table a program's object defines.
unsafe fn constructors(app: &BoardApp) -> impl Iterator<Item = (&'static [u8], *const c_void)> {
    let mut at = app.subscriptions;
    (0..).map_while(move |index| {
        // SAFETY: the list ends with an empty label, and there is one
        // constructor for each label before it.
        unsafe {
            let label = CStr::from_ptr(at.cast()).to_bytes();
            if label.is_empty() {
                return None;
            }
            at = at.add(label.len() + 1);
            Some((label, *app.constructors.add(index)))
        }
    })
}

struct NativeApp<'a> {
    program: &'static BoardApp,
    host: &'a mut Host,
    instance: &'a mut GoatInstance,
    model: Model,
}

impl NativeApp<'_> {
    fn ctx(&mut self) -> Ctx {
        (self.host as *mut Host).cast()
    }

    /// The event labelled `tag`, built from its number.
    ///
    /// # Safety
    /// `Argument` is the type the constructor of `tag` takes.
    unsafe fn event<Argument>(&mut self, tag: &[u8], argument: Argument) -> Payload {
        // SAFETY: `program` is the table of the program this instance runs.
        let found = unsafe { constructors(self.program) }.find(|(label, _)| *label == tag);
        let Some((_, constructor)) = found else {
            halt(self.host, b"the program has no such event")
        };
        let ctx = self.ctx();
        // SAFETY: the constructor takes these four arguments, by the caller's
        // contract for the last.
        unsafe {
            let build = core::mem::transmute::<
                *const c_void,
                unsafe extern "C" fn(*const GoatHost, Ctx, *mut GoatInstance, Argument) -> Payload,
            >(constructor);
            build(&TABLE, ctx, self.instance, argument)
        }
    }
}

impl App for NativeApp<'_> {
    type Error = Infallible;

    fn board(&mut self) -> &mut dyn Board {
        self.host.board
    }

    fn handled(&mut self) -> Handled {
        let mut handled = Handled::default();
        // SAFETY: `program` is the table the object defines.
        unsafe { constructors(self.program) }.for_each(|(tag, _)| handled.name(tag));
        handled
    }

    fn setup(&mut self) -> Result<(), Infallible> {
        let ctx = self.ctx();
        // SAFETY: the table, context and instance outlive the call.
        self.model = unsafe { (self.program.setup)(&TABLE, ctx, self.instance) };
        if self.model.is_null() {
            halt(self.host, b"the program is newer than the firmware");
        }
        Ok(())
    }

    fn update(&mut self, event: Event) -> Result<(), Infallible> {
        // SAFETY: the board's vocabulary gives `Tick` a Float, an `f32` here,
        // and the others an Int, an `i32`.
        let payload = unsafe {
            match event {
                Event::Tick(dt) => self.event(b"Tick", dt),
                Event::ButtonPressed(at) => self.event(b"ButtonPressed", at),
                Event::Missed(lost) => self.event(b"Missed", lost),
            }
        };
        let ctx = self.ctx();
        // SAFETY: the program takes back the model it returned and the event it built.
        self.model =
            unsafe { (self.program.update)(&TABLE, ctx, self.instance, self.model, payload) };
        Ok(())
    }

    fn draw(&mut self) -> Result<(), Infallible> {
        let ctx = self.ctx();
        // SAFETY: as for `update`.
        unsafe { (self.program.draw)(&TABLE, ctx, self.instance, self.model) };
        Ok(())
    }

    fn teardown(&mut self) -> Result<u32, Infallible> {
        let ctx = self.ctx();
        // SAFETY: the last calls on this model and these closures.
        unsafe {
            (self.program.release_model)(&TABLE, ctx, self.instance, self.model);
            (self.program.shutdown)(&TABLE, ctx, self.instance);
        }
        Ok(self.instance.live)
    }
}

/// Runs the events of `ring` through `program` and returns what it left
/// allocated and how much heap it used.
fn drive_program<const SLOTS: usize>(
    program: &'static BoardApp,
    host: &mut Host,
    instance: &mut GoatInstance,
    ring: &Ring<SLOTS>,
) -> (u32, u64) {
    host.instance = instance;
    let mut app = NativeApp {
        program,
        host,
        instance,
        model: core::ptr::null_mut(),
    };
    let Ok(live) = events::drive(&mut app, ring);
    (live, instance.heap_top)
}

/// Runs a program with `init`, `update` and `draw` on the events of `ring`. It
/// returns only if the board stops sleeping, and then reports what the program
/// left allocated. Call once, after the chip is set up.
pub fn run_events<const SLOTS: usize>(
    board: &'static mut dyn Board,
    layout: Layout,
    program: &'static BoardApp,
    ring: &Ring<SLOTS>,
) -> ! {
    let stack_peak = layout.stack_peak;
    let (mut host, mut instance) = boot(board, layout.heap);
    let heap_bytes = instance.heap_size;
    let (live, used) = drive_program(program, &mut host, &mut instance, ring);
    loop {
        let board = &mut *host.board;
        let _ = writeln!(Serial(board), "goat: first run Ok({live})");
        let _ = writeln!(
            Serial(board),
            "goat: events ended, heap used {used} of {heap_bytes}, c-stack peak {} bytes",
            stack_peak()
        );
        board.delay_ms(2000);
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
        lights: Vec<(usize, strip::Rgb)>,
        shown: Vec<u32>,
    }

    impl strip::Strip for Recorder {
        fn set(&mut self, index: usize, color: strip::Rgb) {
            self.lights.push((index, color));
        }
        fn show(&mut self, pin: u32) {
            self.shown.push(pin);
        }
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
        fn strip(&mut self) -> Option<&mut dyn strip::Strip> {
            Some(self)
        }
        fn listen(&mut self, _: Handled) {}
        fn sleep(&mut self, _: &dyn Fn() -> bool) -> bool {
            false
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
        call("strip", "set", &[int(3), int(1), int(2), int(255)]);
        call("strip", "set", &[int(3), int(300), int(0), int(0)]);
        call("strip", "show", &[int(2)]);
        call("strip", "show", &[int(-2)]);
        let millis = call("timer", "millis", &[]);
        assert_eq!((millis.tag, millis.a), (VALUE_INT, 1234));
        assert_eq!(rig.board().pins, [(2, true)]);
        assert_eq!(rig.board().delays, [500]);
        assert_eq!(rig.board().lights, [(3, [1, 2, 255])]);
        assert_eq!(rig.board().shown, [2]);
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
        assert!(refused(b"strip", b"set", &[int(0), int(1), int(2)]));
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
        let mut instance = GoatInstance::empty(heap.as_mut_ptr().cast(), 32);
        let (outcome, used) = run_once(counts_two_allocations, &mut rig.host, &mut instance);
        assert_eq!((outcome, used), (Ok(2), 16));
        assert_eq!(rig.serial(), "9\n");

        reset(&mut instance);
        assert_eq!(heap[0], 0);
        assert_eq!(
            (instance.live, instance.heap_top, instance.heap_size),
            (0, 0, 32)
        );

        let (outcome, _) = run_once(too_old, &mut rig.host, &mut instance);
        assert_eq!(outcome, Err(2));
    }
}
