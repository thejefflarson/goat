//! The `__atomic_*` functions LLVM calls for an atomic operation on a target
//! with no atomic instructions: RV32IMC (the ESP32-C3) and thumbv6m (the
//! RP2040). A board runs one core's worth of goat code against interrupt
//! handlers, so a critical section makes each operation indivisible (ADR 0048,
//! decision 6). Only 4-byte operations exist; goat counts references in an
//! `i32`. RV32IMAC (the ESP32-C6) lowers the same operations to `amo*`
//! instructions and calls none of these. A `fence` is an instruction on RISC-V
//! and `__sync_synchronize` on thumbv6m, which `compiler_builtins` supplies.

use critical_section::with;

/// # Safety
/// `ptr` is valid and 4-byte aligned, as LLVM's call guarantees.
unsafe fn update(ptr: *mut u32, f: impl FnOnce(u32) -> u32) -> u32 {
    // SAFETY: the caller's contract; the critical section excludes any other access.
    with(|_| unsafe {
        let old = ptr.read();
        ptr.write(f(old));
        old
    })
}

unsafe fn load(ptr: *const u32) -> u32 {
    with(|_| unsafe { ptr.read() })
}

unsafe fn compare_exchange(ptr: *mut u32, expected: *mut u32, desired: u32) -> bool {
    with(|_| unsafe {
        let old = ptr.read();
        let hit = old == expected.read();
        if hit {
            ptr.write(desired);
        } else {
            expected.write(old);
        }
        hit
    })
}

#[cfg(not(test))]
mod libcalls {
    use super::{compare_exchange, load, update};

    macro_rules! read_modify_write {
        ($($name:ident: |$old:ident, $x:ident| $new:expr),* $(,)?) => {$(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $name(ptr: *mut u32, $x: u32, _order: i32) -> u32 {
                unsafe { update(ptr, |$old| $new) }
            }
        )*};
    }

    read_modify_write! {
        __atomic_exchange_4: |_old, x| x,
        __atomic_fetch_add_4: |old, x| old.wrapping_add(x),
        __atomic_fetch_sub_4: |old, x| old.wrapping_sub(x),
        __atomic_fetch_and_4: |old, x| old & x,
        __atomic_fetch_or_4: |old, x| old | x,
        __atomic_fetch_xor_4: |old, x| old ^ x,
        __atomic_fetch_nand_4: |old, x| !(old & x),
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn __atomic_load_4(ptr: *const u32, _order: i32) -> u32 {
        unsafe { load(ptr) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn __atomic_store_4(ptr: *mut u32, value: u32, _order: i32) {
        unsafe { update(ptr, |_| value) };
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn __atomic_compare_exchange_4(
        ptr: *mut u32,
        expected: *mut u32,
        desired: u32,
        _success: i32,
        _failure: i32,
    ) -> bool {
        unsafe { compare_exchange(ptr, expected, desired) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn update_returns_the_old_value_and_stores_the_new() {
        let mut x = 5u32;
        assert_eq!(unsafe { update(&mut x, |old| old.wrapping_sub(6)) }, 5);
        assert_eq!(x, u32::MAX);
    }

    #[test]
    fn load_reads_the_value() {
        let x = 7u32;
        assert_eq!(unsafe { load(&x) }, 7);
    }

    #[test]
    fn compare_exchange_stores_on_a_hit_and_reports_the_old_value_on_a_miss() {
        let mut x = 1u32;
        let mut expected = 1u32;
        assert!(unsafe { compare_exchange(&mut x, &mut expected, 2) });
        assert_eq!(x, 2);
        let mut expected = 9u32;
        assert!(!unsafe { compare_exchange(&mut x, &mut expected, 3) });
        assert_eq!((x, expected), (2, 2));
    }
}
