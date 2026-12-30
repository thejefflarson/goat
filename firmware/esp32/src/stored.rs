//! The module a flasher writes beside the firmware: a header of magic, length
//! and CRC-32 (each four bytes, little-endian), then the module.
//! `web/flash/region.ts` writes the same layout.

use core::mem::MaybeUninit;

use esp_hal::peripherals::FLASH;
use esp_storage::FlashStorage;

/// Beyond the end of any firmware image this crate builds.
const ADDRESS: u32 = 0x20_0000;
const MAGIC: [u8; 4] = *b"GOTM";
const HEADER: usize = 12;
/// Two buffers this long fit the RAM the bootloader hands back.
const MAX_BYTES: usize = 32 * 1024;

#[esp_hal::ram(reclaimed)]
static mut STORED: MaybeUninit<[u8; MAX_BYTES]> = MaybeUninit::uninit();
#[esp_hal::ram(reclaimed)]
static mut STORED_RAM: MaybeUninit<[u8; MAX_BYTES]> = MaybeUninit::uninit();

enum Unusable {
    Empty,
    Damaged(&'static str),
}

/// The stored module and RAM as long for the loader to rewrite it in, or
/// `embedded` and `embedded_ram` when no sound module is stored. Call once.
pub fn module_or(
    flash: FLASH<'static>,
    embedded: &'static [u8],
    embedded_ram: &'static mut [u8],
) -> (&'static [u8], &'static mut [u8]) {
    // SAFETY: called once, so these are the only references; zeroing
    // initialises the memory, which holds whatever the bootloader left.
    let (stored, ram) = unsafe {
        (
            (*core::ptr::addr_of_mut!(STORED)).write([0; MAX_BYTES]),
            (*core::ptr::addr_of_mut!(STORED_RAM)).write([0; MAX_BYTES]),
        )
    };
    match read(&mut FlashStorage::new(flash), stored) {
        Ok(length) => {
            esp_println::println!("goat: stored module, {length} of {MAX_BYTES} bytes");
            (&stored[..length], &mut ram[..length])
        }
        Err(unusable) => {
            let why = match unusable {
                Unusable::Empty => "none stored",
                Unusable::Damaged(why) => why,
            };
            esp_println::println!("goat: {why}, running the built-in module");
            (embedded, embedded_ram)
        }
    }
}

fn read(flash: &mut FlashStorage<'_>, into: &mut [u8]) -> Result<usize, Unusable> {
    let unreadable = |_| Unusable::Damaged("flash read failed");
    let mut header = [0; HEADER];
    flash.read(ADDRESS, &mut header).map_err(unreadable)?;
    let word = |at: usize| u32::from_le_bytes(core::array::from_fn(|i| header[at + i]));
    if header[..4] != MAGIC {
        return Err(Unusable::Empty);
    }
    let length = word(4) as usize;
    let module = into
        .get_mut(..length)
        .ok_or(Unusable::Damaged("stored module is too large"))?;
    flash
        .read(ADDRESS + HEADER as u32, module)
        .map_err(unreadable)?;
    if crc32(module) != word(8) {
        return Err(Unusable::Damaged("stored module fails its checksum"));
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
