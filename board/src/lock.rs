//! WAMR's mutexes on a board (`firmware/platform/platform.c`): a critical section, held from
//! `os_mutex_lock` to `os_mutex_unlock`. The interpreter takes one lock, around every atomic
//! read-modify-write on a shared memory, so a section is short (ADR 0048, decision 6). The
//! firmware supplies the section: esp-hal's on the ESP32, and rp2040-hal's on the RP2040, which
//! takes hardware spinlock 31 with interrupts masked.

use core::mem::{align_of, size_of};
use critical_section::RestoreState;

const _: () = assert!(size_of::<RestoreState>() <= size_of::<u32>());
const _: () = assert!(align_of::<RestoreState>() <= align_of::<u32>());

/// Enters the critical section and parks what releasing it needs in `restore`, the word the
/// caller's mutex holds.
///
/// # Safety
/// `restore` is valid for writes, 4-byte aligned, and stays untouched until the matching
/// [`goat_critical_exit`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn goat_critical_enter(restore: *mut u32) {
    // SAFETY: the caller's contract, and the assertions above fit a `RestoreState` in the word.
    unsafe {
        restore
            .cast::<RestoreState>()
            .write(critical_section::acquire())
    }
}

/// Leaves the critical section `restore` was filled for.
///
/// # Safety
/// `restore` was filled by [`goat_critical_enter`], which has not been exited since.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn goat_critical_exit(restore: *const u32) {
    // SAFETY: the caller's contract; `acquire` wrote a `RestoreState` there.
    unsafe { critical_section::release(restore.cast::<RestoreState>().read()) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::UnsafeCell;
    use std::thread;
    use std::vec::Vec;

    struct Shared(UnsafeCell<u32>);
    // SAFETY: every access below sits inside the critical section under test.
    unsafe impl Sync for Shared {}

    #[test]
    fn sections_nest_and_release_in_any_mutex() {
        let (mut outer, mut inner) = (0u32, 0u32);
        // SAFETY: each word is filled by one enter and read by its exit.
        unsafe {
            goat_critical_enter(&mut outer);
            goat_critical_enter(&mut inner);
            goat_critical_exit(&inner);
            goat_critical_exit(&outer);
        }
    }

    #[test]
    fn a_section_excludes_other_threads() {
        static COUNT: Shared = Shared(UnsafeCell::new(0));
        let workers: Vec<_> = (0..4)
            .map(|_| {
                thread::spawn(|| {
                    for _ in 0..20_000 {
                        let mut restore = 0u32;
                        // SAFETY: the word is this iteration's own; the count is read and
                        // written only inside the section.
                        unsafe {
                            goat_critical_enter(&mut restore);
                            *COUNT.0.get() += 1;
                            goat_critical_exit(&restore);
                        }
                    }
                })
            })
            .collect();
        for worker in workers {
            worker.join().unwrap();
        }
        assert_eq!(unsafe { *COUNT.0.get() }, 80_000);
    }
}
