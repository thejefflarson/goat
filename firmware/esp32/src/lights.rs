//! The C3's WS2812 strip: the RMT peripheral times the pulses of a
//! `goat_board` frame.

use esp_hal::Blocking;
use esp_hal::delay::Delay;
use esp_hal::gpio::{AnyPin, Level};
use esp_hal::peripherals::RMT;
use esp_hal::rmt::{Channel, PulseCode, Rmt, Tx, TxChannelConfig, TxChannelCreator};
use esp_hal::time::Rate;
use goat_board::strip::{self, Frame, Rgb};

pub struct Lights {
    frame: Frame,
    /// `None` only while a frame is being sent.
    sender: Option<Channel<'static, Blocking, Tx>>,
    pin: Option<u32>,
}

impl Lights {
    pub fn new(rmt: RMT<'static>) -> Self {
        // Two of the channel memory's blocks, so a refill has 60 microseconds
        // to spare rather than 30.
        let config = TxChannelConfig::default()
            .with_clk_divider(1)
            .with_idle_output(true)
            .with_idle_output_level(Level::Low)
            .with_memsize(2);
        let sender = Rmt::new(rmt, Rate::from_hz(strip::TICK_HZ))
            .expect("the RMT clock")
            .channel0
            .configure_tx(&config)
            .expect("an RMT channel");
        Lights {
            frame: Frame::new(),
            sender: Some(sender),
            pin: None,
        }
    }

    /// The pin the strip was last shown on, which `gpio.write` then leaves alone.
    pub fn pin(&self) -> Option<u32> {
        self.pin
    }

    pub fn set(&mut self, index: usize, color: Rgb) {
        self.frame.set(index, color);
    }

    /// `pin` is one a program may drive. Out of line, so only a `show` pays for
    /// the pulse codes on the stack.
    #[inline(never)]
    pub fn show(&mut self, pin: u32, delay: &Delay) {
        let Some(mut sender) = self.sender.take() else {
            return;
        };
        if self.pin != Some(pin) {
            // SAFETY: `gpio_write` leaves the strip's pin alone.
            sender = sender.with_pin(unsafe { AnyPin::steal(pin as u8) });
            self.pin = Some(pin);
        }
        let mut codes = [PulseCode::end_marker(); strip::CODES];
        self.frame.encode(&mut codes);
        let outcome = match sender.transmit(&codes) {
            Ok(sending) => sending.wait(),
            Err(refused) => Err(refused),
        };
        self.sender = Some(match outcome {
            Ok(sender) => sender,
            Err((error, sender)) => {
                esp_println::println!("goat: strip: {error}");
                sender
            }
        });
        delay.delay_micros(strip::LATCH_US);
    }
}
