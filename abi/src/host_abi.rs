//! `#[repr(C)]` mirrors of the structs the emitter declares (`goat_llvm`'s
//! `HOST_FUNCTIONS` and `INSTANCE_FIELDS`), so a host written in Rust builds the
//! table and the instance the generated code reads. The desktop host
//! (`goat_native`) and the board host (`goat_board::native`) share them; each
//! checks the offsets for its own pointer width against what the emitted types
//! give.

use core::ffi::c_void;
use core::mem::offset_of;

use crate::layout::{FREE_LISTS, INSTANCE_VERSION};

/// The host's own pointer, passed back as the first argument of every table
/// function. A string argument is a pointer and a byte length.
pub type Ctx = *mut c_void;

macro_rules! host_table {
    ($($field:ident: fn($($arg:ty),*) $(-> $ret:ty)?),* $(,)?) => {
        /// The functions a host gives generated code. Every function takes the
        /// `ctx` the export received as its first argument, and the fields
        /// after `version` only grow at the end.
        #[repr(C)]
        #[derive(Clone, Copy)]
        pub struct GoatHost {
            pub version: u32,
            $(pub $field: unsafe extern "C" fn(Ctx $(, $arg)*) $(-> $ret)?,)*
        }

        /// Each field's name and offset, `version` first.
        pub const HOST_OFFSETS: &[(&str, usize)] = &[
            ("version", offset_of!(GoatHost, version))
            $(, (stringify!($field), offset_of!(GoatHost, $field)))*
        ];
    };
}

host_table! {
    print_number: fn(f64),
    print_bool: fn(i32),
    print_int: fn(i64),
    print_string: fn(*const u8, u64),
    write_number: fn(f64),
    write_string: fn(*const u8, u64),
    write_end: fn(),
    write_int: fn(i64),
    trap: fn(*const u8, u64) -> !,
    scene_begin: fn(),
    scene_end: fn(),
    scene_frame: fn(*const u8, u64),
    turtle_forward: fn(f64),
    turtle_back: fn(f64),
    turtle_left: fn(f64),
    turtle_right: fn(f64),
    turtle_pen_up: fn(),
    turtle_pen_down: fn(),
    turtle_color: fn(*const u8, u64),
    foreign: fn(*const u8, u64, *const u8, u64, *const GoatValue, u64, *mut GoatValue),
    refill: fn(*mut GoatInstance, u64) -> *mut u8,
}

pub const VALUE_UNIT: u32 = 0;
pub const VALUE_NUMBER: u32 = 1;
pub const VALUE_INT: u32 = 2;
pub const VALUE_BOOL: u32 = 3;
pub const VALUE_STR: u32 = 4;
pub const VALUE_FOREIGN: u32 = 5;

/// An argument or result of a `foreign` call: `a` holds the `f64` bits, the
/// `i64`, the bool (0 or 1) or the string's pointer, and `b` the string's length.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub struct GoatValue {
    pub tag: u32,
    pub a: u64,
    pub b: u64,
}

/// What the generated code keeps for one running program instead of globals.
/// The host allocates it, sets `version`, `heap` (8-byte aligned) and
/// `heap_size`, and leaves the rest as [`GoatInstance::empty`] does. `heap_top` is the
/// allocator's bump offset into the heap, `allocs` the count of every allocation
/// so far, and `free` the head of each size class's free list. `heap_share` is
/// null while the instance carves blocks from its own region (see
/// [`GoatInstance::bump`]); a host that gives several instances one heap points
/// it at the state they share, which only that host's `refill` reads.
#[repr(C)]
pub struct GoatInstance {
    pub version: u32,
    pub live: u32,
    pub depth: u32,
    pub site_start: u32,
    pub site_end: u32,
    pub heap: *mut u8,
    pub heap_size: u64,
    pub host: *const GoatHost,
    pub ctx: Ctx,
    pub spill: [u64; 8],
    pub heap_top: u64,
    pub allocs: u64,
    pub free: [*mut u8; FREE_LISTS],
    pub update: *mut u8,
    pub draw: *mut u8,
    pub sites: *mut u8,
    pub frame: *mut u8,
    pub frame_len: u32,
    pub frame_cap: u32,
    pub stack_limit: *const u8,
    pub heap_share: *mut c_void,
    /// The [`crate::tasks::Stop`] code of the trap being raised, when it isn't one the
    /// program's own code raised.
    pub stop: u32,
}

/// Each field's name and offset, `version` first.
pub const INSTANCE_OFFSETS: &[(&str, usize)] = &[
    ("version", offset_of!(GoatInstance, version)),
    ("live", offset_of!(GoatInstance, live)),
    ("depth", offset_of!(GoatInstance, depth)),
    ("site_start", offset_of!(GoatInstance, site_start)),
    ("site_end", offset_of!(GoatInstance, site_end)),
    ("heap", offset_of!(GoatInstance, heap)),
    ("heap_size", offset_of!(GoatInstance, heap_size)),
    ("host", offset_of!(GoatInstance, host)),
    ("ctx", offset_of!(GoatInstance, ctx)),
    ("spill", offset_of!(GoatInstance, spill)),
    ("heap_top", offset_of!(GoatInstance, heap_top)),
    ("allocs", offset_of!(GoatInstance, allocs)),
    ("free", offset_of!(GoatInstance, free)),
    ("update", offset_of!(GoatInstance, update)),
    ("draw", offset_of!(GoatInstance, draw)),
    ("sites", offset_of!(GoatInstance, sites)),
    ("frame", offset_of!(GoatInstance, frame)),
    ("frame_len", offset_of!(GoatInstance, frame_len)),
    ("frame_cap", offset_of!(GoatInstance, frame_cap)),
    ("stack_limit", offset_of!(GoatInstance, stack_limit)),
    ("heap_share", offset_of!(GoatInstance, heap_share)),
    ("stop", offset_of!(GoatInstance, stop)),
];

impl GoatInstance {
    /// The source range the program last named as the user's code running, as
    /// byte offsets, or `None` if it named none.
    pub fn site(&self) -> Option<(usize, usize)> {
        (self.site_start != u32::MAX).then_some((self.site_start as usize, self.site_end as usize))
    }

    /// An instance over `heap_size` bytes at `heap`, with nothing allocated.
    pub fn empty(heap: *mut u8, heap_size: u64) -> GoatInstance {
        GoatInstance {
            version: INSTANCE_VERSION,
            live: 0,
            depth: 0,
            site_start: u32::MAX,
            site_end: 0,
            heap,
            heap_size,
            host: core::ptr::null(),
            ctx: core::ptr::null_mut(),
            spill: [0; 8],
            heap_top: 0,
            allocs: 0,
            free: [core::ptr::null_mut(); FREE_LISTS],
            update: core::ptr::null_mut(),
            draw: core::ptr::null_mut(),
            sites: core::ptr::null_mut(),
            frame: core::ptr::null_mut(),
            frame_len: 0,
            frame_cap: 0,
            stack_limit: core::ptr::null(),
            heap_share: core::ptr::null_mut(),
            stop: 0,
        }
    }

    /// A fresh block of `bytes` carved from this instance's own region, or null
    /// when the region is full: the `refill` of a host whose instances do not
    /// share a heap. The first 16 bytes stay unused so no block sits at offset 0.
    pub fn bump(&mut self, bytes: u64) -> *mut u8 {
        let at = self.heap_top.max(16);
        match at.checked_add(bytes) {
            Some(end) if end <= self.heap_size => {
                self.heap_top = end;
                self.heap.wrapping_add(at as usize)
            }
            _ => core::ptr::null_mut(),
        }
    }
}
