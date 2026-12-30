//! A strip of WS2812 ("NeoPixel") lights: a program paints lights in a frame
//! and then shows the frame on a pin. A board's hardware sends the pulses.

/// How many lights a frame holds: an 8 by 8 panel, or a metre of 60 lights per
/// metre. Sending takes 96 bytes of stack for each.
pub const LIGHTS: usize = 64;

const BITS: usize = 24;
/// The pulse codes of every light and the end marker.
pub const CODES: usize = LIGHTS * BITS + 1;

/// The rate the pulse lengths below count in.
pub const TICK_HZ: u32 = 80_000_000;
/// The idle time after which the lights take what was sent. Recent WS2812B
/// parts ask for over 280 microseconds, older ones for over 50.
pub const LATCH_US: u32 = 300;

/// An RMT pulse code: high for `high_ns`, then low for `low_ns`.
const fn pulse(high_ns: u32, low_ns: u32) -> u32 {
    const fn ticks(ns: u32) -> u32 {
        ns * (TICK_HZ / 1_000_000) / 1000
    }
    const HIGH_FIRST: u32 = 1 << 15;
    ticks(high_ns) | HIGH_FIRST | (ticks(low_ns) << 16)
}

// The WS2812B datasheet's bit timings, each good to 150 ns either way.
pub const ZERO: u32 = pulse(400, 850);
pub const ONE: u32 = pulse(800, 450);
pub const END: u32 = 0;

/// Red, green and blue.
pub type Rgb = [u8; 3];

/// The colour of every light.
pub struct Frame {
    lights: [Rgb; LIGHTS],
}

impl Frame {
    pub const fn new() -> Self {
        Frame {
            lights: [[0; 3]; LIGHTS],
        }
    }

    pub fn set(&mut self, index: usize, color: Rgb) {
        if let Some(light) = self.lights.get_mut(index) {
            *light = color;
        }
    }

    /// Writes the pulse codes that send this frame, ending with [`END`].
    pub fn encode<Code: From<u32>>(&self, codes: &mut [Code; CODES]) {
        let pulses = self.lights.iter().flat_map(|&[red, green, blue]| {
            // A WS2812 takes green, then red, then blue, each high bit first.
            let grb = u32::from_be_bytes([0, green, red, blue]);
            (0..BITS)
                .rev()
                .map(move |bit| if grb >> bit & 1 == 1 { ONE } else { ZERO })
        });
        for (code, pulse) in codes.iter_mut().zip(pulses.chain([END])) {
            *code = Code::from(pulse);
        }
    }
}

impl Default for Frame {
    fn default() -> Self {
        Self::new()
    }
}

/// The hardware behind `strip`, on the boards that have it.
pub trait Strip {
    /// Paints one light of the frame; `index` is under [`LIGHTS`].
    fn set(&mut self, index: usize, color: Rgb);
    /// Sends the frame to the lights on `pin`, and leaves them long enough to
    /// take it. A pin the board does not let a program drive is left alone.
    fn show(&mut self, pin: u32);
}

/// `strip.set` as a program calls it: a light a frame does not have, or a
/// colour outside 0 to 255, changes nothing.
pub fn set(strip: &mut dyn Strip, index: i64, red: i64, green: i64, blue: i64) {
    let part = |value| u8::try_from(value).ok();
    if let (Some(index), Some(red), Some(green), Some(blue)) = (
        usize::try_from(index).ok().filter(|&at| at < LIGHTS),
        part(red),
        part(green),
        part(blue),
    ) {
        strip.set(index, [red, green, blue]);
    }
}

/// `strip.show` as a program calls it.
pub fn show(strip: &mut dyn Strip, pin: i64) {
    if let Ok(pin) = u32::try_from(pin) {
        strip.show(pin);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::vec::Vec;

    fn encoded(frame: &Frame) -> [u32; CODES] {
        let mut codes = [0; CODES];
        frame.encode(&mut codes);
        codes
    }

    /// The bytes a light's codes spell, most significant bit first.
    fn sent(frame: &Frame, index: usize) -> [u8; 3] {
        let codes = &encoded(frame)[index * BITS..][..BITS];
        core::array::from_fn(|byte| {
            codes[byte * 8..][..8].iter().fold(0, |value, &code| {
                assert!(code == ZERO || code == ONE);
                value << 1 | u8::from(code == ONE)
            })
        })
    }

    #[test]
    fn a_bit_is_the_datasheets_high_and_low_at_80_mhz() {
        let parts = |code: u32| {
            (
                code & 0x7fff,
                code >> 15 & 1,
                code >> 16 & 0x7fff,
                code >> 31,
            )
        };
        assert_eq!(parts(ZERO), (32, 1, 68, 0));
        assert_eq!(parts(ONE), (64, 1, 36, 0));
    }

    #[test]
    fn a_light_is_sent_green_red_blue() {
        let mut frame = Frame::new();
        frame.set(1, [0x81, 0x40, 0x03]);
        assert_eq!(sent(&frame, 0), [0, 0, 0]);
        assert_eq!(sent(&frame, 1), [0x40, 0x81, 0x03]);
        assert_eq!(sent(&frame, 2), [0, 0, 0]);
    }

    #[test]
    fn a_frame_starts_dark_and_ends_with_one_end_marker() {
        let mut frame = Frame::new();
        frame.set(LIGHTS - 1, [255; 3]);
        frame.set(LIGHTS, [255; 3]);
        assert_eq!(sent(&frame, 0), [0; 3]);
        assert_eq!(sent(&frame, LIGHTS - 1), [255; 3]);
        let codes = encoded(&frame);
        assert_eq!(codes.len(), LIGHTS * 24 + 1);
        assert_eq!(codes.iter().filter(|&&code| code == END).count(), 1);
        assert_eq!(codes.last(), Some(&END));
    }

    #[derive(Default)]
    struct Recorder {
        set: Vec<(usize, Rgb)>,
        shown: Vec<u32>,
    }

    impl Strip for Recorder {
        fn set(&mut self, index: usize, color: Rgb) {
            self.set.push((index, color));
        }
        fn show(&mut self, pin: u32) {
            self.shown.push(pin);
        }
    }

    #[test]
    fn a_light_or_colour_out_of_range_changes_nothing() {
        let mut strip = Recorder::default();
        set(&mut strip, -1, 0, 0, 0);
        set(&mut strip, LIGHTS as i64, 0, 0, 0);
        set(&mut strip, 0, 256, 0, 0);
        set(&mut strip, 0, 0, -1, 0);
        set(&mut strip, 0, 0, 0, i64::MIN);
        set(&mut strip, 63, 255, 0, 7);
        show(&mut strip, -1);
        show(&mut strip, (1 << 32) + 2);
        show(&mut strip, 2);
        assert_eq!(strip.set, [(63, [255, 0, 7])]);
        assert_eq!(strip.shown, [2]);
    }
}
