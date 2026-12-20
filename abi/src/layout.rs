//! Where an object keeps its header and its string bytes, and the size classes
//! the allocator carves blocks into (`docs/mir.md`).

pub const RC: u32 = 0;
pub const CLASS: u32 = 4;
pub const HEADER: u32 = 8;
pub const STR_LEN: u32 = 8;
pub const STR_BYTES: u32 = 12;

/// A reference count no release touches: static data lives forever.
pub const IMMORTAL: u32 = u32::MAX;

/// What `free` fills a released block's payload with in debug builds.
pub const POISON: u8 = 0xFE;

/// Every block is a multiple of 8 bytes and at least this many, so a freed
/// block holds its free-list link just past the header.
pub const MIN_BLOCK: u32 = 16;
pub const SMALL_MAX: u32 = 256;
pub const SMALL_CLASSES: u32 = SMALL_MAX / 8;
/// A large class `c` holds blocks of `1 << (c - LARGE_BASE)` bytes.
pub const LARGE_BASE: u32 = 24;
pub const MAX_REQUEST: u32 = 1 << 30;
/// One free list per size class.
pub const CLASSES: u32 = LARGE_BASE + 30 + 1;
/// The free lists in a native instance's heap: one per size class.
pub const FREE_LISTS: usize = CLASSES as usize;

/// The oldest `goat_host` and `goat_instance` the native backend's code runs
/// against; the runtime that serves the code stamps its tables with these.
pub const HOST_VERSION: u32 = 1;
pub const INSTANCE_VERSION: u32 = 3;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_string_starts_right_after_the_header() {
        assert_eq!(STR_LEN, HEADER);
        assert_eq!(STR_BYTES, STR_LEN + 4);
    }

    #[test]
    fn the_largest_request_is_the_last_large_class() {
        assert_eq!(MAX_REQUEST, 1 << (CLASSES - 1 - LARGE_BASE));
        assert_eq!(MIN_BLOCK % 8, 0);
    }
}
