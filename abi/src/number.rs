//! How a goat program prints a number, without an allocator (ADR 0042: every
//! backend and runtime agrees on what a program prints).

use core::fmt::{self, Write};

/// Holds the short text of one formatted number.
struct Buffer {
    bytes: [u8; 64],
    len: usize,
}

impl Buffer {
    fn new() -> Self {
        Buffer {
            bytes: [0; 64],
            len: 0,
        }
    }

    fn as_str(&self) -> &str {
        core::str::from_utf8(&self.bytes[..self.len]).unwrap_or("")
    }
}

impl Write for Buffer {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let end = self.len + text.len();
        self.bytes
            .get_mut(self.len..end)
            .ok_or(fmt::Error)?
            .copy_from_slice(text.as_bytes());
        self.len = end;
        Ok(())
    }
}

fn strip_zeros(s: &str) -> &str {
    if s.contains('.') {
        s.trim_end_matches('0').trim_end_matches('.')
    } else {
        s
    }
}

/// Writes `x` as a goat program prints a number: whole values within ±1e18 as
/// integers, everything else like C's `%.15g`.
pub fn write_number(out: &mut impl Write, x: f64) -> fmt::Result {
    if x > -1e18 && x < 1e18 && x == (x as i64) as f64 {
        return write!(out, "{}", x as i64);
    }
    if x.is_nan() {
        return out.write_str("nan");
    }
    if x.is_infinite() {
        return out.write_str(if x < 0.0 { "-inf" } else { "inf" });
    }
    let mut sci = Buffer::new();
    write!(sci, "{x:.14e}")?;
    let (mantissa, exp) = sci.as_str().split_once('e').ok_or(fmt::Error)?;
    let exp: i32 = exp.parse().map_err(|_| fmt::Error)?;
    if (-4..15).contains(&exp) {
        let decimals = (14 - exp) as usize;
        let mut fixed = Buffer::new();
        write!(fixed, "{x:.decimals$}")?;
        return out.write_str(strip_zeros(fixed.as_str()));
    }
    let sign = if exp < 0 { '-' } else { '+' };
    write!(out, "{}e{sign}{:02}", strip_zeros(mantissa), exp.abs())
}

/// `x` as a goat program prints it.
#[cfg(feature = "alloc")]
pub fn format_number(x: f64) -> alloc::string::String {
    let mut text = alloc::string::String::new();
    write_number(&mut text, x).expect("a String takes any text");
    text
}

/// `b` as a goat program prints it.
pub fn format_bool(b: bool) -> &'static str {
    if b { "true" } else { "false" }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(x: f64) -> Buffer {
        let mut out = Buffer::new();
        write_number(&mut out, x).unwrap();
        out
    }

    #[test]
    fn numbers_print_like_the_programs_say() {
        let cases = [
            (0.0, "0"),
            (-0.0, "0"),
            (-7.0, "-7"),
            (2.5, "2.5"),
            (0.1 + 0.2, "0.3"),
            (1.0 / 3.0, "0.333333333333333"),
            (1e17, "100000000000000000"),
            (1e18, "1e+18"),
            (1.5e300, "1.5e+300"),
            (-2.5e-10, "-2.5e-10"),
            (f64::NAN, "nan"),
            (f64::INFINITY, "inf"),
            (f64::NEG_INFINITY, "-inf"),
        ];
        for (x, want) in cases {
            assert_eq!(text(x).as_str(), want, "{x:e}");
        }
    }

    /// `number-golden.txt` is the other half of this pin: `web/runtime.test.ts`
    /// holds the browser's formatter to the same lines, `<f64 bits in hex> <text>`.
    #[test]
    fn the_golden_numbers_print_as_listed() {
        for line in include_str!("../number-golden.txt").lines() {
            let (bits, want) = line.split_once(' ').unwrap();
            let x = f64::from_bits(u64::from_str_radix(bits, 16).unwrap());
            assert_eq!(text(x).as_str(), want, "{bits}");
        }
    }
}
