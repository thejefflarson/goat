//! The system calls newlib's stdio and allocator link against. The interpreter
//! allocates from its own pool and prints through the board, so none of these
//! runs; they exist so the C library links.

use core::ffi::{c_char, c_int, c_void};

#[unsafe(no_mangle)]
extern "C" fn _sbrk(_increment: isize) -> *mut c_void {
    usize::MAX as *mut c_void
}

#[unsafe(no_mangle)]
extern "C" fn _write(_fd: c_int, _buf: *const c_char, _len: usize) -> isize {
    -1
}

#[unsafe(no_mangle)]
extern "C" fn _read(_fd: c_int, _buf: *mut c_char, _len: usize) -> isize {
    -1
}

#[unsafe(no_mangle)]
extern "C" fn _close(_fd: c_int) -> c_int {
    -1
}

#[unsafe(no_mangle)]
extern "C" fn _lseek(_fd: c_int, _offset: isize, _whence: c_int) -> isize {
    -1
}

#[unsafe(no_mangle)]
extern "C" fn _fstat(_fd: c_int, _stat: *mut c_void) -> c_int {
    -1
}

#[unsafe(no_mangle)]
extern "C" fn _isatty(_fd: c_int) -> c_int {
    0
}

#[unsafe(no_mangle)]
extern "C" fn _getpid() -> c_int {
    1
}

#[unsafe(no_mangle)]
extern "C" fn _kill(_pid: c_int, _signal: c_int) -> c_int {
    -1
}

#[unsafe(no_mangle)]
extern "C" fn _exit(_status: c_int) -> ! {
    loop {
        core::hint::spin_loop();
    }
}

/// Espressif's newlib is built reentrant and reaches its per-thread state through
/// this. The state is never used (nothing here calls into stdio or malloc), so a
/// zeroed block is enough for the library to link.
#[cfg(target_arch = "riscv32")]
#[unsafe(no_mangle)]
extern "C" fn __getreent() -> *mut c_void {
    #[repr(align(8))]
    struct Reent(core::cell::UnsafeCell<[u8; 2048]>);
    // SAFETY: never read or written by this program.
    unsafe impl Sync for Reent {}
    static REENT: Reent = Reent(core::cell::UnsafeCell::new([0; 2048]));
    REENT.0.get().cast()
}
