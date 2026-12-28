//! A browser compiles on the caller's stack, which holds a few thousand frames. These let a test
//! hold one stage of the compiler to a small stack.

/// Enough to build and drop a long hand-built block, both of which are recursive.
pub const BUILDING_STACK: usize = 256 << 20;

/// What `run` returns when it runs on a thread with a stack of `bytes`.
pub fn on_a_stack<T: Send>(bytes: usize, run: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(bytes)
            .spawn_scoped(scope, run)
            .unwrap()
            .join()
            .unwrap()
    })
}
