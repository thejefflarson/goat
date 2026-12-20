//! `#[repr(C)]` mirrors of the structs the emitter declares (`goat_llvm`'s
//! `HOST_FUNCTIONS` and `INSTANCE_FIELDS`), so a host written in Rust builds the
//! table and the instance the generated code reads. `tests/layout.rs` checks
//! each field's offset against what clang computes for the emitted types.

use std::ffi::c_void;
use std::mem::{offset_of, size_of};

pub use goat_abi::layout::{FREE_LISTS, HOST_VERSION, INSTANCE_VERSION};

/// The heap a run gets when its caller does not bring an instance: address
/// space, not memory, since its pages are zeroed on demand.
pub const DEFAULT_HEAP_BYTES: usize = 1 << 28;

/// A string object's length field, and where its bytes start.
pub const STR_LEN: usize = goat_abi::layout::STR_LEN as usize;
pub const STR_BYTES: usize = goat_abi::layout::STR_BYTES as usize;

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
        pub fn host_offsets() -> Vec<(&'static str, usize)> {
            vec![("version", offset_of!(GoatHost, version))
                $(, (stringify!($field), offset_of!(GoatHost, $field)))*]
        }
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
/// `heap_size`, and leaves the rest as [`Instance::new`] does. `heap_top` is the
/// allocator's bump offset into the heap, `allocs` the count of every allocation
/// so far, and `free` the head of each size class's free list.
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
    pub reason: *mut u8,
    pub frame: *mut u8,
    pub frame_len: u32,
    pub frame_cap: u32,
    pub stack_limit: *const u8,
}

pub fn instance_offsets() -> Vec<(&'static str, usize)> {
    vec![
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
        ("reason", offset_of!(GoatInstance, reason)),
        ("frame", offset_of!(GoatInstance, frame)),
        ("frame_len", offset_of!(GoatInstance, frame_len)),
        ("frame_cap", offset_of!(GoatInstance, frame_cap)),
        ("stack_limit", offset_of!(GoatInstance, stack_limit)),
    ]
}

/// A `goat_instance` with a heap it owns. The instance is boxed, so the pointer
/// the generated code keeps stays valid when this moves.
pub struct Instance {
    raw: Box<GoatInstance>,
    heap: Vec<u128>,
    dead: bool,
}

impl GoatInstance {
    /// The source range the program last named as the user's code running, as
    /// byte offsets, or `None` if it named none.
    pub fn site(&self) -> Option<(usize, usize)> {
        (self.site_start != u32::MAX).then_some((self.site_start as usize, self.site_end as usize))
    }

    fn empty(heap: *mut u8, heap_size: u64) -> GoatInstance {
        GoatInstance {
            version: INSTANCE_VERSION,
            live: 0,
            depth: 0,
            site_start: u32::MAX,
            site_end: 0,
            heap,
            heap_size,
            host: std::ptr::null(),
            ctx: std::ptr::null_mut(),
            spill: [0; 8],
            heap_top: 0,
            allocs: 0,
            free: [std::ptr::null_mut(); FREE_LISTS],
            update: std::ptr::null_mut(),
            draw: std::ptr::null_mut(),
            sites: std::ptr::null_mut(),
            reason: std::ptr::null_mut(),
            frame: std::ptr::null_mut(),
            frame_len: 0,
            frame_cap: 0,
            stack_limit: std::ptr::null(),
        }
    }
}

impl Instance {
    /// An instance whose heap is `heap_bytes` of zeroed memory. The operating
    /// system hands out the pages of a large one as the program touches them.
    pub fn new(heap_bytes: usize) -> Instance {
        let mut heap = vec![0u128; heap_bytes.div_ceil(size_of::<u128>())];
        let raw = Box::new(GoatInstance::empty(
            heap.as_mut_ptr().cast(),
            (heap.len() * size_of::<u128>()) as u64,
        ));
        Instance {
            raw,
            heap,
            dead: false,
        }
    }

    /// Whether a trap ended a run in this instance. A trap can fire in the
    /// middle of an allocation or a reference-count update, so the instance
    /// is dead: the host must [`reset`](Self::reset) or drop it, and never call
    /// into it again.
    pub fn is_dead(&self) -> bool {
        self.dead
    }

    pub fn mark_dead(&mut self) {
        self.dead = true;
    }

    /// Makes the instance as [`Instance::new`] made it: an empty zeroed heap,
    /// no live blocks, no site, and alive again.
    pub fn reset(&mut self) {
        let used = (self.raw.heap_top as usize).div_ceil(size_of::<u128>());
        let used = used.min(self.heap.len());
        self.heap[..used].fill(0);
        *self.raw = GoatInstance::empty(self.raw.heap, self.raw.heap_size);
        self.dead = false;
    }

    pub fn as_ptr(&mut self) -> *mut GoatInstance {
        &mut *self.raw
    }

    pub fn set_version(&mut self, version: u32) {
        self.raw.version = version;
    }

    pub fn version(&self) -> u32 {
        self.raw.version
    }

    pub fn live(&self) -> u32 {
        self.raw.live
    }

    /// How much of the heap the allocator has carved into blocks, in bytes.
    pub fn heap_used(&self) -> u64 {
        self.raw.heap_top
    }

    /// Every allocation the program has made in this instance, freed or not.
    pub fn allocations(&self) -> u64 {
        self.raw.allocs
    }

    /// The source range the program last named as the user's code running, as
    /// byte offsets, or `None` if it named none.
    pub fn site(&self) -> Option<(usize, usize)> {
        self.raw.site()
    }
}

/// What one compiled module of an interactive program keeps in the instance:
/// the closures `setup` stored and the reason of the last failed refresh. A
/// host running two modules over one heap (a reload) keeps one of these for
/// each and puts the running module's in the instance around its calls.
#[derive(Clone, Copy)]
pub struct ModuleState {
    update: *mut u8,
    draw: *mut u8,
    sites: *mut u8,
    reason: *mut u8,
}

impl Default for ModuleState {
    fn default() -> ModuleState {
        let none = std::ptr::null_mut();
        ModuleState {
            update: none,
            draw: none,
            sites: none,
            reason: none,
        }
    }
}

impl Instance {
    pub fn module_state(&self) -> ModuleState {
        ModuleState {
            update: self.raw.update,
            draw: self.raw.draw,
            sites: self.raw.sites,
            reason: self.raw.reason,
        }
    }

    pub fn set_module_state(&mut self, state: ModuleState) {
        self.raw.update = state.update;
        self.raw.draw = state.draw;
        self.raw.sites = state.sites;
        self.raw.reason = state.reason;
    }

    /// Where generated code stops running its stack down: see [`crate::stack`].
    pub fn set_stack_limit(&mut self, limit: *const u8) {
        self.raw.stack_limit = limit;
    }

    /// Copies `bytes` to `at`, which must lie inside the blocks the allocator
    /// has handed out.
    pub fn write(&mut self, at: usize, bytes: &[u8]) -> Result<(), String> {
        let base = self.raw.heap as usize;
        let used = self.raw.heap_top as usize;
        let end = at.checked_add(bytes.len());
        if at < base || end.is_none_or(|end| end > base + used) {
            return Err("write outside the heap".to_string());
        }
        // SAFETY: the range lies inside the heap this instance owns.
        unsafe { std::ptr::copy_nonoverlapping(bytes.as_ptr(), at as *mut u8, bytes.len()) };
        Ok(())
    }
}

/// `[size, offset of each field]` for `goat_host`, then for `goat_instance`,
/// in the order `goat_llvm::layout_probe` stores them.
pub fn expected_layout() -> Vec<u64> {
    let mut layout = vec![size_of::<GoatHost>() as u64];
    layout.extend(host_offsets().iter().map(|(_, at)| *at as u64));
    layout.push(size_of::<GoatInstance>() as u64);
    layout.extend(instance_offsets().iter().map(|(_, at)| *at as u64));
    layout
}
