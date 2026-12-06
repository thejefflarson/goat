//! The firmware's main loop, shared by every board: initialise WAMR, register
//! the natives, load the module, report the memory budget over serial, then run
//! the program every two seconds.

use core::fmt::{Display, Write};

use crate::Board;
use crate::natives::{self, Serial};
use crate::runtime;

/// What a chip's firmware supplies besides its [`Board`].
pub struct Layout {
    /// The compiled goat module, in flash.
    pub module: &'static [u8],
    /// RAM the loader may rewrite the module in, as large as `module`.
    pub module_ram: &'static mut [u8],
    /// WAMR's heap, which also holds the module's linear memory.
    pub pool: &'static mut [u8],
    /// Bytes of C stack used so far, from a painted stack.
    pub stack_peak: fn() -> usize,
    /// The operand stack WAMR gives the program, in bytes.
    pub operand_stack: u32,
}

macro_rules! say {
    ($($arg:tt)*) => {{ let _ = writeln!(Serial, $($arg)*); }};
}

/// Serial output straight through the board, for before the natives install it.
struct Direct<'a>(&'a mut dyn Board);

impl Write for Direct<'_> {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        self.0.serial_write(text.as_bytes());
        Ok(())
    }
}

fn halt(message: &str, detail: impl Display) -> ! {
    loop {
        say!("goat: {message} {detail}");
        natives::board().delay_ms(1000);
    }
}

fn pool_used() -> u32 {
    let info = runtime::pool_info();
    info.total - info.free
}

/// Runs the program forever on `board`. Call once, after the chip is set up.
pub fn run(board: &'static mut dyn Board, layout: Layout) -> ! {
    let Layout {
        module,
        module_ram,
        pool,
        stack_peak,
        operand_stack,
    } = layout;
    let pool_bytes = pool.len();
    let pool_at = pool.as_ptr() as usize;
    let _ = writeln!(
        Direct(board),
        "goat: stage runtime-init, pool {pool_bytes} bytes at {pool_at:#x}"
    );
    if !runtime::init(pool) {
        loop {
            let _ = writeln!(Direct(board), "goat: runtime init failed");
            board.delay_ms(1000);
        }
    }
    // SAFETY: called once, from the thread that runs the interpreter.
    if !unsafe { natives::register(board) } {
        halt("native registration failed", "");
    }
    natives::stage("load");
    say!(
        "goat: boot, module {} bytes, pool {pool_bytes} bytes",
        module.len()
    );
    module_ram.copy_from_slice(module);
    let after_init = pool_used();
    let loaded = runtime::load(module_ram).unwrap_or_else(|e| halt("load failed", e));
    let after_load = pool_used();

    let mut env_used = 0;
    let first = runtime::run_once(loaded, operand_stack, Some(&mut env_used));
    // The whole report repeats every cycle, so a terminal that attaches
    // mid-line still sees it complete on the next one.
    let report = |cycle: u32, outcome: &Result<u32, runtime::ErrorText>| {
        say!(
            "goat: module {} bytes, pool used init={after_init} load={after_load} instance+env={env_used} highmark={} of {pool_bytes}",
            module.len(),
            runtime::pool_info().highmark
        );
        say!(
            "goat: first run {first:?} (operand stack {operand_stack} bytes); cycle {cycle} {outcome:?}, c-stack peak {} bytes",
            stack_peak()
        );
    };
    report(0, &first);
    let mut cycle = 0u32;
    loop {
        cycle = cycle.wrapping_add(1);
        let outcome = runtime::run_once(loaded, operand_stack, None);
        report(cycle, &outcome);
        natives::board().delay_ms(2000);
    }
}
