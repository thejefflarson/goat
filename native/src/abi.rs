//! The host-side mirrors of `goat_host` and `goat_instance` live in
//! `goat_abi::host_abi`; this module adds the owned [`Instance`] the desktop
//! host runs in. `tests/layout.rs` checks each field's offset against what clang
//! computes for the emitted types.

use std::mem::size_of;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

pub use goat_abi::host_abi::*;
pub use goat_abi::layout::{FREE_LISTS, HOST_VERSION, INSTANCE_VERSION};

/// The heap a run gets when its caller does not bring an instance: address
/// space, not memory, since its pages are zeroed on demand.
pub const DEFAULT_HEAP_BYTES: usize = 1 << 28;

/// A string object's length field, and where its bytes start.
pub const STR_LEN: usize = goat_abi::layout::STR_LEN as usize;
pub const STR_BYTES: usize = goat_abi::layout::STR_BYTES as usize;

/// The memory every instance of one program allocates from, and the bump
/// pointer they take fresh blocks at. `top` is the only state the instances
/// write together, so its mutex is the whole synchronization of `refill`: the
/// lock is held for one comparison and one store, never across a call. Blocks
/// go to exactly one instance each; a block that crosses threads does so
/// through the program's own atomic reference counts.
struct SharedHeap {
    words: Vec<u128>,
    base: *mut u8,
    top: Mutex<u64>,
}

// SAFETY: `base` points into `words`, which this struct owns and never resizes.
// Threads write only to blocks `take` handed them, which do not overlap.
unsafe impl Send for SharedHeap {}
unsafe impl Sync for SharedHeap {}

impl SharedHeap {
    fn new(heap_bytes: usize) -> SharedHeap {
        let mut words = vec![0u128; heap_bytes.div_ceil(size_of::<u128>())];
        let base = words.as_mut_ptr().cast();
        SharedHeap {
            words,
            base,
            top: Mutex::new(0),
        }
    }

    fn size(&self) -> u64 {
        (self.words.len() * size_of::<u128>()) as u64
    }

    fn top(&self) -> MutexGuard<'_, u64> {
        // The guarded section cannot panic half-way, so a poisoned lock holds a
        // consistent value.
        self.top.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// A block of `bytes`, or null when the heap is full.
    fn take(&self, bytes: u64) -> *mut u8 {
        let mut top = self.top();
        let at = (*top).max(16);
        match at.checked_add(bytes) {
            Some(end) if end <= self.size() => {
                *top = end;
                self.base.wrapping_add(at as usize)
            }
            _ => std::ptr::null_mut(),
        }
    }
}

/// The table's `refill`: takes a block from the instance's shared heap under its
/// lock, or from its own region when it shares none.
///
/// # Safety
///
/// `inst` is a live instance whose `heap_share` is null or points at the
/// [`SharedHeap`] its [`Instance`] keeps alive.
pub unsafe extern "C" fn refill(_: Ctx, inst: *mut GoatInstance, bytes: u64) -> *mut u8 {
    // SAFETY: the caller's contract; `inst` is the running thread's own.
    let inst = unsafe { &mut *inst };
    match unsafe { inst.heap_share.cast::<SharedHeap>().as_ref() } {
        Some(shared) => shared.take(bytes),
        None => inst.bump(bytes),
    }
}

/// A hold on a program's shared heap that makes instances for other threads without borrowing
/// the instance the program started in.
#[derive(Clone)]
pub struct Heap(Arc<SharedHeap>);

impl Heap {
    /// The address of the heap's first byte: `Expr::Addr` gives an object's offset from it.
    pub fn address(&self, offset: usize) -> usize {
        self.0.base as usize + offset
    }

    /// An instance over this heap, as [`Instance::sibling`] makes one, at `version`.
    pub fn instance(&self, version: u32) -> Instance {
        let mut instance = Instance::over(self.0.clone());
        instance.raw.version = version;
        instance
    }
}

/// A `goat_instance` over a heap it may share with the instances of other
/// threads. The instance is boxed, so the pointer the generated code keeps
/// stays valid when this moves.
pub struct Instance {
    raw: Box<GoatInstance>,
    heap: Arc<SharedHeap>,
    dead: bool,
}

// SAFETY: an instance is used by one thread at a time. Its raw pointers are
// the table and context of the call in progress, and the shared heap, which is
// `Sync`.
unsafe impl Send for Instance {}

impl Instance {
    /// An instance whose heap is `heap_bytes` of zeroed memory. The operating
    /// system hands out the pages of a large one as the program touches them.
    pub fn new(heap_bytes: usize) -> Instance {
        Instance::over(Arc::new(SharedHeap::new(heap_bytes)))
    }

    fn over(heap: Arc<SharedHeap>) -> Instance {
        let mut raw = Box::new(GoatInstance::empty(heap.base, heap.size()));
        raw.heap_share = Arc::as_ptr(&heap).cast_mut().cast();
        Instance {
            raw,
            heap,
            dead: false,
        }
    }

    /// An instance for another thread over this one's heap: its own free
    /// lists, counters and stack limit, and the same memory and the same
    /// refill lock.
    pub fn sibling(&self) -> Instance {
        let mut sibling = Instance::over(self.heap.clone());
        sibling.raw.version = self.raw.version;
        sibling
    }

    /// A hold on this instance's heap, for a thread that cannot borrow the instance.
    pub fn heap(&self) -> Heap {
        Heap(self.heap.clone())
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
        // Siblings may still hold blocks, so only a sole owner wipes the heap.
        if Arc::strong_count(&self.heap) == 1 {
            let mut top = self.heap.top();
            let used = (*top as usize).div_ceil(size_of::<u128>());
            let words = self.heap.base.cast::<u128>();
            // SAFETY: the heap holds `used` words and nothing else runs in it.
            unsafe { std::ptr::write_bytes(words, 0, used) };
            *top = 0;
        }
        *self.raw = GoatInstance::empty(self.raw.heap, self.raw.heap_size);
        self.raw.heap_share = Arc::as_ptr(&self.heap).cast_mut().cast();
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

    /// The blocks this instance has allocated and not freed. A block freed by
    /// another thread's instance counts against that instance, so one
    /// instance's count may be negative, which wraps; only the sum across every
    /// instance of the heap ([`Instance::live_across`]) is a leak check.
    pub fn live(&self) -> u32 {
        self.raw.live
    }

    /// The blocks still allocated across `instances`, which share a heap and
    /// are not running.
    pub fn live_across(instances: &[&Instance]) -> u32 {
        instances
            .iter()
            .fold(0, |total, one| total.wrapping_add(one.live()))
    }

    /// How much of the heap the allocator has carved into blocks, in bytes,
    /// across every instance that shares it.
    pub fn heap_used(&self) -> u64 {
        *self.heap.top()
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

    pub fn stack_limit(&self) -> *const u8 {
        self.raw.stack_limit
    }

    /// Copies `bytes` to `at`, which must lie inside the blocks the allocator
    /// has handed out.
    pub fn write(&mut self, at: usize, bytes: &[u8]) -> Result<(), String> {
        let base = self.raw.heap as usize;
        let used = self.heap_used() as usize;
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    fn take(instance: &mut Instance, bytes: u64) -> *mut u8 {
        // SAFETY: the instance is live and shares its own heap.
        unsafe { refill(std::ptr::null_mut(), instance.as_ptr(), bytes) }
    }

    #[test]
    fn siblings_take_disjoint_blocks_from_one_heap() {
        let mut a = Instance::new(4096);
        let mut b = a.sibling();
        let (first, second) = (take(&mut a, 32) as usize, take(&mut b, 32) as usize);
        assert_ne!(first, second);
        assert!(first.abs_diff(second) >= 32);
        assert_eq!(a.heap_used(), 80);
        assert_eq!(b.heap_used(), 80);
    }

    #[test]
    fn a_full_heap_refills_with_null_for_every_instance() {
        let mut a = Instance::new(64);
        let mut b = a.sibling();
        assert!(!take(&mut a, 32).is_null());
        assert!(take(&mut b, 32).is_null(), "16 + 32 + 32 is past 64");
        assert!(!take(&mut b, 16).is_null());
    }

    #[test]
    fn a_sibling_keeps_its_own_counters_and_the_leak_check_sums_them() {
        let mut a = Instance::new(4096);
        let mut b = a.sibling();
        a.raw.live = 3;
        b.raw.live = u32::MAX - 1;
        assert_eq!((a.live(), b.live()), (3, u32::MAX - 1));
        assert_eq!(Instance::live_across(&[&a, &b]), 1);
        b.raw.live = u32::MAX - 2;
        assert_eq!(Instance::live_across(&[&a, &b]), 0);
        assert!(
            a.raw
                .free
                .iter()
                .chain(b.raw.free.iter())
                .all(|p| p.is_null())
        );
    }

    #[test]
    fn a_sibling_has_the_version_of_its_parent() {
        let mut a = Instance::new(64);
        a.set_version(9);
        assert_eq!(a.sibling().version(), 9);
    }

    #[test]
    fn reset_leaves_the_heap_alone_while_a_sibling_lives() {
        let mut a = Instance::new(4096);
        let sibling = a.sibling();
        take(&mut a, 32);
        a.reset();
        assert_eq!(a.heap_used(), 48);
        drop(sibling);
        a.reset();
        assert_eq!(a.heap_used(), 0);
    }

    #[test]
    fn two_threads_refill_without_overlapping() {
        const EACH: usize = 2000;
        let a = Instance::new(1 << 20);
        let (b, c) = (a.sibling(), a.sibling());
        let grab = |mut instance: Instance| {
            std::thread::spawn(move || {
                let blocks: Vec<usize> = (0..EACH)
                    .map(|_| take(&mut instance, 16) as usize)
                    .collect();
                (instance, blocks)
            })
        };
        let (left, right) = (grab(b), grab(c));
        let ((_, left), (_, right)) = (left.join().unwrap(), right.join().unwrap());
        let all: BTreeSet<usize> = left.iter().chain(&right).copied().collect();
        assert_eq!(all.len(), 2 * EACH, "no block was handed out twice");
        assert!(all.iter().all(|p| p % 8 == 0));
        let mut sorted = all.into_iter();
        let mut previous = sorted.next().unwrap();
        for next in sorted {
            assert!(next - previous >= 16, "blocks do not overlap");
            previous = next;
        }
        assert_eq!(a.heap_used(), 16 + 16 * 2 * EACH as u64);
    }
}
