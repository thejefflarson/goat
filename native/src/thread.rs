//! Runs a goat closure on a platform thread (ADR 0048). Each thread gets an
//! [`Instance`] of its own over the program's shared heap, its own host context,
//! and its own stack limit, so generated code on one thread never touches
//! another's free lists, counters or stack check.

use crate::abi::{Ctx, GoatHost, GoatInstance, Instance};
use crate::adapter::Adapter;
use crate::session::STACK_BYTES;
use goat_abi::Host;
use std::io;
use std::thread::JoinHandle;

/// The program's export that calls the closure in its last argument and
/// returns its result: `(host, ctx, instance, closure) -> result`.
pub type Thunk = unsafe extern "C" fn(*const GoatHost, Ctx, *mut GoatInstance, *mut u8) -> *mut u8;

/// A goat value pointer moving between threads. Goat values are immutable and
/// counted atomically, so the thread that receives one may use it.
pub struct Handoff(pub *mut u8);

// SAFETY: see the type's comment.
unsafe impl Send for Handoff {}

/// What a finished thread leaves behind.
pub struct Finished<H> {
    pub instance: Instance,
    pub adapter: Adapter<H>,
    /// `None` when the thunk never returned: its trap left it.
    pub result: Option<Handoff>,
}

/// Runs `thunk` on `closure` on a new thread over `instance`, which should come
/// from [`Instance::sibling`] so it shares the program's heap. The trampoline
/// finds the new thread's stack limit and builds its table.
pub fn spawn<H: Host + Send + 'static>(
    instance: Instance,
    adapter: Adapter<H>,
    thunk: Thunk,
    closure: Handoff,
) -> io::Result<JoinHandle<Finished<H>>> {
    spawn_with(
        STACK_BYTES,
        (instance, adapter),
        thunk,
        closure,
        || {},
        |finished| finished,
    )
}

/// Like [`spawn`] on a stack of `stack_bytes`, running `before` on the new thread ahead of the
/// program, and handing what the thread leaves behind to `after`, also on the thread.
pub fn spawn_with<H: Host + Send + 'static, R: Send + 'static>(
    stack_bytes: usize,
    (mut instance, adapter): (Instance, Adapter<H>),
    thunk: Thunk,
    closure: Handoff,
    before: impl FnOnce() + Send + 'static,
    after: impl FnOnce(Finished<H>) -> R + Send + 'static,
) -> io::Result<JoinHandle<R>> {
    std::thread::Builder::new()
        .stack_size(stack_bytes)
        .spawn(move || {
            let closure = closure;
            before();
            // The context's address must stay put while the program runs.
            let mut adapter = Box::new(adapter);
            instance.set_stack_limit(crate::stack::limit());
            let table = adapter.table();
            let (ctx, raw) = (adapter.ctx(), instance.as_ptr());
            // SAFETY: the table, the context and the instance outlive the call;
            // the thunk is the program's export, which takes them and a closure.
            let result =
                crate::leave::guarded(|| Handoff(unsafe { thunk(&table, ctx, raw, closure.0) }));
            after(Finished {
                instance,
                adapter: *adapter,
                result,
            })
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use goat_abi::{Boundary, HostValue};

    struct Quiet;

    impl Host for Quiet {
        fn signature(&self, _: &str, _: &str) -> Option<(Vec<Boundary>, Boundary)> {
            None
        }

        fn call(&mut self, _: &str, _: &str, _: &[HostValue]) -> Result<HostValue, String> {
            Err("no host calls".to_string())
        }
    }

    unsafe extern "C" fn trap(_: Ctx, _: *const u8, _: u64) -> ! {
        std::process::abort()
    }

    /// Takes 64 bytes through the table, writes the closure's address into the
    /// block, and returns the block.
    unsafe extern "C" fn take_and_write(
        table: *const GoatHost,
        ctx: Ctx,
        inst: *mut GoatInstance,
        closure: *mut u8,
    ) -> *mut u8 {
        // SAFETY: `spawn` passes its table, context and instance.
        unsafe {
            let block = ((*table).refill)(ctx, inst, 64);
            block.cast::<usize>().write(closure as usize);
            block
        }
    }

    #[test]
    fn each_thread_gets_its_own_instance_stack_limit_and_blocks() {
        let main = Instance::new(1 << 16);
        let runs: Vec<_> = [0x11usize, 0x22]
            .into_iter()
            .map(|tag| {
                let adapter = Adapter::new(Quiet, trap);
                spawn(
                    main.sibling(),
                    adapter,
                    take_and_write,
                    Handoff(tag as *mut u8),
                )
                .unwrap()
            })
            .collect();
        let done: Vec<_> = runs.into_iter().map(|run| run.join().unwrap()).collect();
        let blocks: Vec<usize> = done
            .iter()
            .map(|d| d.result.as_ref().unwrap().0 as usize)
            .collect();
        assert_ne!(blocks[0], blocks[1]);
        assert!(blocks[0].abs_diff(blocks[1]) >= 64);
        for (done, tag) in done.iter().zip([0x11usize, 0x22]) {
            // SAFETY: the block lies in the heap, which `main` keeps alive.
            assert_eq!(
                unsafe { done.result.as_ref().unwrap().0.cast::<usize>().read() },
                tag
            );
        }
        let limits: Vec<usize> = done
            .iter()
            .map(|d| d.instance.stack_limit() as usize)
            .collect();
        assert!(limits.iter().all(|&limit| limit != 0));
        assert_ne!(limits[0], limits[1], "no two threads share a stack");
        assert_eq!(main.heap_used(), 16 + 128);
    }
}
