//! Bring-up probes that run no WAMR: the user LED on GPIO10 lights before
//! `esp_hal::init`, then blinks while a line prints twice a second. `probe-a`
//! is the smallest app; `probe-b` also carries the firmware's 280 KiB pool, so
//! the memory layout and the stack-floor link check match the real image.
use esp_hal::delay::Delay;
use esp_hal::gpio::{AnyPin, Level, Output, OutputConfig};
use esp_hal::main;

const LED: u8 = 10;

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
    let delay = Delay::new();
    let mut n = 0u32;
    loop {
        led.toggle();
        esp_println::println!("goat: probe {n}");
        n = n.wrapping_add(1);
        delay.delay_millis(500);
    }
}
