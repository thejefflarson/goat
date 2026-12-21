//! Runs a goat program on an ESP32-C3 or ESP32-C6 with esp-hal, no ESP-IDF:
//! with the `wamr` feature a compiled module under WAMR's fast interpreter,
//! with `native` the program's own machine code. The chip's gpio, timer and
//! serial are `goat_board` natives; the shared driver reports the measured
//! memory budget over the console.

use esp_hal::delay::Delay;
use esp_hal::gpio::{AnyPin, Level, Output, OutputConfig};
use esp_hal::main;
use esp_hal::time::Instant;
use goat_board::Board;
#[cfg(feature = "wamr")]
use goat_board::driver::{self, Layout};
#[cfg(feature = "native")]
use goat_board::native::{self, GoatHost, GoatInstance, Layout};

#[cfg(feature = "wamr")]
const POOL_BYTES: usize = 280 * 1024;
#[cfg(feature = "wamr")]
const OPERAND_STACK_BYTES: u32 = 4096;
/// The 4-page ESP32-C3 preset's heap (`EmbeddedLimits::C3`) less 24 KiB, which
/// leaves the stack the call-depth bound needs: the link asserts 64 KiB.
#[cfg(feature = "native")]
const HEAP_BYTES: usize = 224 * 1024;
const STACK_PAINT: u8 = 0x5a;
const PINS: usize = 32;

/// Pins goat programs may not drive: the SPI flash, VDD_SPI and the native USB,
/// which would hang the chip or drop the console. From the ESP32-C3 datasheet
/// v2.5 section 2.3.3 (GPIO11 VDD_SPI, GPIO12-17 flash, GPIO18/19 USB) and
/// section 2.6; the C6 list is from the ESP32-C6 datasheet v1.6, Table 2-4 and
/// section 2.6 Table 2-16 (GPIO24-30 flash and VDD_SPI) and section 2.2 (GPIO12/13 USB).
#[cfg(feature = "c3")]
const RESERVED_PINS: &[u32] = &[11, 12, 13, 14, 15, 16, 17, 18, 19];
#[cfg(feature = "c6")]
const RESERVED_PINS: &[u32] = &[12, 13, 24, 25, 26, 27, 28, 29, 30];

#[cfg(feature = "wamr")]
static MODULE: &[u8] = include_bytes!(env!("GOAT_WASM_PATH"));

#[cfg(feature = "wamr")]
#[repr(align(8))]
struct Pool([u8; POOL_BYTES]);

#[cfg(feature = "wamr")]
static mut POOL: Pool = Pool([0; POOL_BYTES]);
#[cfg(feature = "wamr")]
static mut MODULE_RAM: [u8; MODULE.len()] = [0; MODULE.len()];

#[cfg(feature = "native")]
#[repr(align(8))]
struct Heap([u8; HEAP_BYTES]);

#[cfg(feature = "native")]
static mut HEAP: Heap = Heap([0; HEAP_BYTES]);

#[cfg(feature = "native")]
unsafe extern "C" {
    /// The program's export, from the object `goat build` wrote.
    fn goat_main(
        host: *const GoatHost,
        ctx: *mut core::ffi::c_void,
        instance: *mut GoatInstance,
    ) -> i32;
}

static mut CHIP: Option<Chip> = None;

unsafe extern "C" {
    static _stack_start: u8;
    static _stack_end: u8;
    static __stack_chk_guard: u32;
}

/// The lowest stack byte the firmware may paint. `esp_hal::init` arms a hardware
/// watchpoint on the stack guard word, so a store to it raises an exception.
fn stack_floor() -> usize {
    (&raw const __stack_chk_guard) as usize + size_of::<u32>()
}

struct Chip {
    delay: Delay,
    pins: [Option<Output<'static>>; PINS],
}

impl Board for Chip {
    fn gpio_write(&mut self, pin: u32, on: bool) {
        if RESERVED_PINS.contains(&pin) {
            return;
        }
        let Some(slot) = self.pins.get_mut(pin as usize) else {
            return;
        };
        // SAFETY: the interpreter is the only code that uses a pin it names.
        let output = slot.get_or_insert_with(|| {
            Output::new(
                unsafe { AnyPin::steal(pin as u8) },
                Level::Low,
                OutputConfig::default(),
            )
        });
        output.set_level(if on { Level::High } else { Level::Low });
    }

    fn delay_ms(&mut self, ms: u32) {
        self.delay.delay_millis(ms);
    }

    fn millis(&mut self) -> u32 {
        Instant::now().duration_since_epoch().as_millis() as u32
    }

    fn serial_write(&mut self, bytes: &[u8]) {
        esp_println::Printer::write_bytes(bytes);
    }
}

/// Fills the unused part of the stack so `stack_peak` can see how far it grew.
fn paint_stack() {
    let bottom = stack_floor();
    let sp: usize;
    // SAFETY: reads the stack pointer register.
    unsafe { core::arch::asm!("mv {}, sp", out(reg) sp) };
    for at in bottom..sp - 256 {
        // SAFETY: the stack region below the live frames.
        unsafe { (at as *mut u8).write_volatile(STACK_PAINT) };
    }
}

fn stack_peak() -> usize {
    let bottom = stack_floor();
    let top = (&raw const _stack_start) as usize;
    let mut at = bottom;
    // SAFETY: reads the region `paint_stack` filled.
    while at < top && unsafe { (at as *const u8).read_volatile() } == STACK_PAINT {
        at += 1;
    }
    top - at
}

#[main]
fn main() -> ! {
    #[cfg(feature = "probe-led")]
    core::mem::forget(Output::new(
        // SAFETY: GPIO10 is the DevKit-RUST-2 user LED, used by nothing else.
        unsafe { AnyPin::steal(10) },
        Level::High,
        OutputConfig::default(),
    ));
    esp_println::println!("goat: pre-init");
    let _peripherals = esp_hal::init(esp_hal::Config::default());
    esp_println::println!(
        "goat: hello, stack {} bytes ({:#x}..{:#x})",
        (&raw const _stack_start) as usize - (&raw const _stack_end) as usize,
        (&raw const _stack_end) as usize,
        (&raw const _stack_start) as usize,
    );
    // SAFETY: the only references to these statics, taken once before use.
    let chip = unsafe {
        (*core::ptr::addr_of_mut!(CHIP)).insert(Chip {
            delay: Delay::new(),
            pins: [const { None }; PINS],
        })
    };
    paint_stack();
    #[cfg(feature = "wamr")]
    {
        // SAFETY: as above.
        let (pool, module_ram) = unsafe {
            (
                core::slice::from_raw_parts_mut((&raw mut POOL).cast::<u8>(), POOL_BYTES),
                core::slice::from_raw_parts_mut((&raw mut MODULE_RAM).cast::<u8>(), MODULE.len()),
            )
        };
        driver::run(
            chip,
            Layout {
                module: MODULE,
                module_ram,
                pool,
                stack_peak,
                operand_stack: OPERAND_STACK_BYTES,
            },
        )
    }
    #[cfg(feature = "native")]
    {
        // SAFETY: as above.
        let heap =
            unsafe { core::slice::from_raw_parts_mut((&raw mut HEAP.0).cast::<u8>(), HEAP_BYTES) };
        native::run(chip, Layout { heap, stack_peak }, goat_main)
    }
}
