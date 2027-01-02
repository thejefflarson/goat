//! The module a flasher stores beside the firmware (ADR 0053): magic, length
//! and CRC-32 (each four bytes, little-endian), then the module.
//! `web/flash/region.ts` writes the same layout at the same address.

use core::mem::MaybeUninit;

use esp_hal::delay::Delay;
use esp_hal::peripherals::FLASH;
use esp_storage::FlashStorage;

/// Beyond the end of the firmware image, which `web/flash/build.sh` checks.
const ADDRESS: u32 = 0x20_0000;
const MAGIC: [u8; 4] = *b"GOTM";
const HEADER: usize = 12;
/// The most the RAM the bootloader hands back holds on either chip.
const MAX_BYTES: usize = 64 * 1024;

#[esp_hal::ram(reclaimed)]
static mut STORED: MaybeUninit<[u8; MAX_BYTES]> = MaybeUninit::uninit();

enum Unusable {
    Unreadable,
    Empty,
    TooBig(usize),
    Damaged,
}

/// The stored module, in RAM the loader may rewrite. With none to run, says why
/// once every two seconds, for a console that attaches late. Call once.
pub fn module(flash: FLASH<'static>) -> &'static mut [u8] {
    // SAFETY: called once, so this is the only reference; zeroing initialises
    // the memory, which holds whatever the bootloader left.
    let into = unsafe {
        let start = (&raw mut STORED).cast::<u8>();
        start.write_bytes(0, MAX_BYTES);
        core::slice::from_raw_parts_mut(start, MAX_BYTES)
    };
    let why = match read(&mut FlashStorage::new(flash), into) {
        Ok(length) => return &mut into[..length],
        Err(why) => why,
    };
    loop {
        match why {
            Unusable::Unreadable => esp_println::println!("goat: cannot read the flash"),
            Unusable::Empty => {
                esp_println::println!("goat: no program stored: flash one from the page");
            }
            Unusable::TooBig(length) => esp_println::println!(
                "goat: load failed: the stored program is {length} bytes and the board holds {MAX_BYTES}"
            ),
            Unusable::Damaged => {
                esp_println::println!("goat: the stored program is damaged: flash it again");
            }
        }
        Delay::new().delay_millis(2000);
    }
}

fn read(flash: &mut FlashStorage<'_>, into: &mut [u8]) -> Result<usize, Unusable> {
    let mut header = [0; HEADER];
    flash
        .read(ADDRESS, &mut header)
        .map_err(|_| Unusable::Unreadable)?;
    let word = |at: usize| u32::from_le_bytes(core::array::from_fn(|i| header[at + i]));
    if header[..4] != MAGIC {
        return Err(Unusable::Empty);
    }
    let length = word(4) as usize;
    let module = into.get_mut(..length).ok_or(Unusable::TooBig(length))?;
    flash
        .read(ADDRESS + HEADER as u32, module)
        .map_err(|_| Unusable::Unreadable)?;
    if crc32(module) != word(8) {
        return Err(Unusable::Damaged);
    }
    Ok(length)
}

/// CRC-32 as zlib computes it.
fn crc32(bytes: &[u8]) -> u32 {
    !bytes.iter().fold(!0, |crc, &byte| {
        (0..8).fold(crc ^ u32::from(byte), |crc, _| {
            (crc >> 1) ^ (0xEDB8_8320 & (crc & 1).wrapping_neg())
        })
    })
}
