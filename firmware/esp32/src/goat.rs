//! Runs a goat program on an ESP32-C3 or ESP32-C6 with esp-hal, no ESP-IDF:
//! with the `wamr` feature a compiled module under WAMR's fast interpreter,
//! with `native` the program's own machine code. The chip's gpio, timer and
//! serial are `goat_board` natives; the shared driver reports the measured
//! memory budget over the console.

#[cfg(all(feature = "wamr", not(feature = "loader")))]
use core::mem::MaybeUninit;

use esp_hal::delay::Delay;
use esp_hal::gpio::{AnyPin, Level, Output, OutputConfig};
use esp_hal::main;
use goat_board::Board;
#[cfg(feature = "wamr")]
use goat_board::driver::{self, Layout};
use goat_board::events::Handled;
#[cfg(all(feature = "native", goat_events))]
use goat_board::events::RING;
#[cfg(all(feature = "native", goat_events))]
use goat_board::native::BoardApp;
#[cfg(feature = "native")]
use goat_board::native::{self, Layout};
#[cfg(all(feature = "native", not(goat_events)))]
use goat_board::native::{GoatHost, GoatInstance};
#[cfg(feature = "c3")]
use goat_board::strip::Rgb;
use goat_board::strip::Strip;

use crate::events::{self, Sources};
#[cfg(feature = "c3")]
use crate::lights::Lights;

#[cfg(feature = "wamr")]
const POOL_BYTES: usize = 280 * 1024;
#[cfg(feature = "wamr")]
const OPERAND_STACK_BYTES: u32 = 4096;
/// The heap of a native build, which ignores the board preset's heap size. It leaves
/// the stack the call-depth bound needs: the link asserts 64 KiB.
#[cfg(feature = "native")]
const HEAP_BYTES: usize = 224 * 1024;
const STACK_PAINT: u8 = 0x5a;
#[cfg(feature = "c3")]
const PINS: usize = 22;
#[cfg(feature = "c6")]
const PINS: usize = 31;

/// Pins goat programs may not drive: the SPI flash, VDD_SPI and the native USB,
/// which would hang the chip or drop the console. From the ESP32-C3 datasheet
/// v2.5 section 2.3.3 (GPIO11 VDD_SPI, GPIO12-17 flash, GPIO18/19 USB) and
/// section 2.6; the C6 list is from the ESP32-C6 datasheet v1.6, Table 2-4 and
/// section 2.6 Table 2-16 (GPIO24-30 flash and VDD_SPI) and section 2.2 (GPIO12/13 USB).
#[cfg(feature = "c3")]
const RESERVED_PINS: &[u32] = &[11, 12, 13, 14, 15, 16, 17, 18, 19];
#[cfg(feature = "c6")]
const RESERVED_PINS: &[u32] = &[12, 13, 24, 25, 26, 27, 28, 29, 30];

#[cfg(all(feature = "wamr", not(feature = "loader")))]
static MODULE: &[u8] = include_bytes!(env!("GOAT_WASM_PATH"));

#[cfg(feature = "wamr")]
#[repr(align(8))]
struct Pool([u8; POOL_BYTES]);

#[cfg(feature = "wamr")]
static mut POOL: Pool = Pool([0; POOL_BYTES]);
/// The copy of the module the loader rewrites, in the 64 KiB the bootloader hands back
/// (`dram2_seg`), so that it costs no stack or pool. That region is free by the time
/// `main` runs: it ends where ROM data begins (0x3fcde710 on the C3, 0x4087e610 on the
/// C6), and the startup stack in it is abandoned when the runtime sets `sp` (ESP-IDF
/// v5.5 `bootloader.ld`, read 2026-12-30). A module that does not fit fails the link.
#[cfg(all(feature = "wamr", not(feature = "loader")))]
#[esp_hal::ram(reclaimed)]
static mut MODULE_RAM: MaybeUninit<[u8; MODULE.len()]> = MaybeUninit::uninit();

#[cfg(feature = "native")]
#[repr(align(8))]
struct Heap([u8; HEAP_BYTES]);

#[cfg(feature = "native")]
static mut HEAP: Heap = Heap([0; HEAP_BYTES]);

#[cfg(all(feature = "native", goat_events))]
unsafe extern "C" {
    /// The exports of a program with `init`, `update` and `draw`.
    static goat_board_app: BoardApp;
}

#[cfg(all(feature = "native", not(goat_events)))]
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
    /// Taken when the program's events are turned on.
    sources: Option<Sources>,
    /// Whether the button pin is an input, which `gpio.write` then leaves alone.
    button: bool,
    #[cfg(feature = "c3")]
    lights: Lights,
}

impl Chip {
    /// Whether a program may drive `pin`.
    fn drives(&self, pin: u32) -> bool {
        (pin as usize) < PINS
            && !RESERVED_PINS.contains(&pin)
            && !(self.button && pin == u32::from(events::BUTTON_PIN))
    }
}

#[cfg(feature = "c3")]
impl Strip for Chip {
    fn set(&mut self, index: usize, color: Rgb) {
        self.lights.set(index, color);
    }

    fn show(&mut self, pin: u32) {
        if self.drives(pin) {
            self.lights.show(pin, &self.delay);
        }
    }
}

impl Board for Chip {
    fn gpio_write(&mut self, pin: u32, on: bool) {
        if !self.drives(pin) {
            return;
        }
        #[cfg(feature = "c3")]
        if self.lights.pin() == Some(pin) {
            return;
        }
        let slot = &mut self.pins[pin as usize];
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

    #[cfg(feature = "c3")]
    fn strip(&mut self) -> Option<&mut dyn Strip> {
        Some(self)
    }

    #[cfg(feature = "c6")]
    fn strip(&mut self) -> Option<&mut dyn Strip> {
        None
    }

    fn delay_ms(&mut self, ms: u32) {
        self.delay.delay_millis(ms);
    }

    fn millis(&mut self) -> u32 {
        events::now_ms()
    }

    fn serial_write(&mut self, bytes: &[u8]) {
        esp_println::Printer::write_bytes(bytes);
    }

    fn listen(&mut self, handled: Handled) {
        if let Some(sources) = self.sources.take() {
            self.button = handled.button;
            events::listen(sources, handled);
        }
    }

    fn sleep(&mut self, pending: &dyn Fn() -> bool) -> bool {
        // Interrupts are off from the check to the wait, so none can push
        // between them; `wfi` still wakes on one that is pending, and it runs
        // when the section ends.
        critical_section::with(|_| {
            if pending() {
                return true;
            }
            #[cfg(feature = "rehearsal")]
            if events::rehearsal::over() {
                return false;
            }
            esp_hal::interrupt::wait_for_interrupt();
            true
        })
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
    let peripherals = esp_hal::init(esp_hal::Config::default());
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
            sources: Some(Sources {
                timg0: peripherals.TIMG0,
                io_mux: peripherals.IO_MUX,
            }),
            button: false,
            #[cfg(feature = "c3")]
            lights: Lights::new(peripherals.RMT),
        })
    };
    paint_stack();
    #[cfg(feature = "wamr")]
    {
        // SAFETY: as above.
        let pool =
            unsafe { core::slice::from_raw_parts_mut((&raw mut POOL).cast::<u8>(), POOL_BYTES) };
        #[cfg(not(feature = "loader"))]
        // SAFETY: as above. Reclaimed memory is not zeroed, so it is filled before the
        // slice is made, in place rather than through a stack temporary.
        let module = unsafe {
            let start = (&raw mut MODULE_RAM).cast::<u8>();
            start.copy_from_nonoverlapping(MODULE.as_ptr(), MODULE.len());
            core::slice::from_raw_parts_mut(start, MODULE.len())
        };
        #[cfg(feature = "loader")]
        let module = crate::stored::module(peripherals.FLASH);
        driver::run(
            chip,
            Layout {
                module,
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
        #[cfg(not(goat_events))]
        native::run(chip, Layout { heap, stack_peak }, goat_main);
        #[cfg(goat_events)]
        // SAFETY: the object `goat build` wrote defines it, laid out as `BoardApp`.
        native::run_events(
            chip,
            Layout { heap, stack_peak },
            unsafe { &goat_board_app },
            &RING,
        )
    }
}
