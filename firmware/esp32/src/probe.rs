//! Bring-up probes that run no WAMR: the user LED on GPIO10 lights before
//! `esp_hal::init`, then blinks while a line prints twice a second. `probe-a`
//! is the smallest app; `probe-b` also carries the firmware's 280 KiB pool, so
//! the memory layout and the stack-floor link check match the real image.
//! `probe-c` is `probe-b` plus WAMR, newlib and the libc stubs linked in through
//! a call that never runs, to tell a link-time cause from a run-time one.
use esp_hal::delay::Delay;
use esp_hal::gpio::{AnyPin, Level, Output, OutputConfig};
use esp_hal::main;

const LED: u8 = 10;

#[cfg(feature = "probe-c")]
mod linked {
    use goat_board::Board;
    use goat_board::driver::{self, Layout};
    use goat_board::events::Handled;

    struct Nop;

    impl Board for Nop {
        fn gpio_write(&mut self, _: u32, _: bool) {}
        fn delay_ms(&mut self, _: u32) {}
        fn millis(&mut self) -> u32 {
            0
        }
        fn serial_write(&mut self, _: &[u8]) {}
        fn listen(&mut self, _: Handled) {}
        fn sleep(&mut self, _: &dyn Fn() -> bool) -> bool {
            false
        }
    }

    static mut NOP: Nop = Nop;
    static mut EMPTY: [u8; 0] = [];
    static mut NEVER: u8 = 0;

    pub fn maybe_run() {
        // SAFETY: a volatile read, so the compiler cannot prove the branch dead.
        if unsafe { core::ptr::read_volatile(&raw const NEVER) } != 0 {
            // SAFETY: unreachable; this only makes the linker keep the runtime.
            unsafe {
                driver::run(
                    &mut *(&raw mut NOP),
                    Layout {
                        module: &[],
                        module_ram: &mut *(&raw mut EMPTY),
                        pool: &mut *(&raw mut EMPTY),
                        stack_peak: || 0,
                        operand_stack: 4096,
                    },
                )
            }
        }
    }
}

#[cfg(feature = "probe-b")]
const POOL_BYTES: usize = 280 * 1024;
#[cfg(feature = "probe-b")]
static mut POOL: [u8; POOL_BYTES] = [0; POOL_BYTES];

#[main]
fn main() -> ! {
    // SAFETY: the only user of GPIO10.
    let mut led = Output::new(
        unsafe { AnyPin::steal(LED) },
        Level::High,
        OutputConfig::default(),
    );
    esp_println::println!("goat: probe pre-init");
    let _peripherals = esp_hal::init(esp_hal::Config::default());
    esp_println::println!("goat: probe hello");
    #[cfg(feature = "probe-b")]
    {
        // SAFETY: nothing else touches the pool.
        let pool = unsafe { &mut *(&raw mut POOL) };
        pool.fill(0xa5);
        esp_println::println!(
            "goat: probe pool {} bytes at {:p}",
            pool.len(),
            pool.as_ptr()
        );
    }
    #[cfg(feature = "probe-c")]
    linked::maybe_run();
    let delay = Delay::new();
    let mut n = 0u32;
    loop {
        led.toggle();
        esp_println::println!("goat: probe {n}");
        n = n.wrapping_add(1);
        delay.delay_millis(500);
    }
}
