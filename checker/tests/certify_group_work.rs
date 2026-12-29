//! The certificate checker compares the rows of a group of mutually recursive functions in time
//! linear in their new nodes only when the exporter adds each row's fields in a certain order.
//! In any other order it still accepts the group, after writing every row out sorted, which
//! grows its table with the square of the group. The checker reports no count of its own, so the
//! work is counted as bytes asked of the allocator, which does not depend on the machine's load.

use goat_checker::export::certify_on_this_stack;
use goat_testkit::turtle::check;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

struct Counting;

thread_local! {
    static ASKED: Cell<usize> = const { Cell::new(0) };
}

fn count(bytes: usize) {
    ASKED.with(|asked| asked.set(asked.get() + bytes));
}

// SAFETY: every call goes to `System` as it came; counting allocates nothing.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count(layout.size());
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        count(size);
        unsafe { System.realloc(ptr, layout, size) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

/// `n` functions, each calling the next, so that they are one group.
fn ring(n: usize) -> String {
    let functions: String = (0..n)
        .map(|i| format!("f{i} = program(x) do f{}(x) done\n", (i + 1) % n))
        .collect();
    format!("{functions}1")
}

/// Bytes asked of the allocator to certify a group of `n` functions once it is checked.
fn asked_to_certify(n: usize) -> usize {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || {
            let checked = check(&ring(n)).expect("the program is accepted");
            let before = ASKED.with(Cell::get);
            certify_on_this_stack(&checked).expect("the program certifies");
            ASKED.with(Cell::get) - before
        })
        .unwrap()
        .join()
        .unwrap()
}

#[test]
fn certifying_a_large_group_takes_work_in_proportion_to_its_size() {
    let (small, large) = (asked_to_certify(500), asked_to_certify(2_000));
    eprintln!("{small} bytes at 500, {large} at 2000");

    assert!(large < 7 * small, "{small} bytes at 500, {large} at 2000");
}
