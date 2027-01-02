#![no_std]
#![no_main]

use esp_hal::delay::Delay;

esp_bootloader_esp_idf::esp_app_desc!();

#[cfg(not(feature = "probe"))]
mod events;
#[cfg(not(feature = "probe"))]
mod goat;
#[cfg(all(feature = "c3", not(feature = "probe")))]
mod lights;
#[cfg(feature = "probe")]
mod probe;
#[cfg(all(feature = "loader", not(feature = "probe")))]
mod stored;

/// Prints the panic once a second, because it usually fires in the first
/// milliseconds, before a host has attached to the USB console to read it.
#[panic_handler]
fn panic(info: &core::panic::PanicInfo) -> ! {
    let delay = Delay::new();
    loop {
        esp_println::println!("goat: panic: {info}");
        delay.delay_millis(1000);
    }
}
