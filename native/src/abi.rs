//! The host-side mirrors of `goat_host` and `goat_instance` live in
//! `goat_abi::host_abi`; this module adds the owned [`Instance`] the desktop
//! host runs in. `tests/layout.rs` checks each field's offset against what clang
//! computes for the emitted types.

use std::mem::size_of;

pub use goat_abi::host_abi::*;
pub use goat_abi::layout::{FREE_LISTS, HOST_VERSION, INSTANCE_VERSION};

/// The heap a run gets when its caller does not bring an instance: address
/// space, not memory, since its pages are zeroed on demand.
pub const DEFAULT_HEAP_BYTES: usize = 1 << 28;

/// A string object's length field, and where its bytes start.
pub const STR_LEN: usize = goat_abi::layout::STR_LEN as usize;
pub const STR_BYTES: usize = goat_abi::layout::STR_BYTES as usize;

/// A `goat_instance` with a heap it owns. The instance is boxed, so the pointer
/// the generated code keeps stays valid when this moves.
pub struct Instance {
    raw: Box<GoatInstance>,
    heap: Vec<u128>,
    dead: bool,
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

impl Instance {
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
    layout.extend(HOST_OFFSETS.iter().map(|(_, at)| *at as u64));
    layout.push(size_of::<GoatInstance>() as u64);
    layout.extend(INSTANCE_OFFSETS.iter().map(|(_, at)| *at as u64));
    layout
}
