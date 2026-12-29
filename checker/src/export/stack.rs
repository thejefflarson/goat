//! The stack certifying runs on natively. A caller's may be a spawned thread's 2 MiB, which
//! 126 nested loops outgrow.

#[cfg(not(target_arch = "wasm32"))]
use std::panic::{AssertUnwindSafe, catch_unwind};

/// Eight times what the deepest program measured needs, 4 MiB for 252 nested loops that rebind
/// a name (2026-12-29).
#[doc(hidden)]
pub const STACK_BYTES: usize = 32 << 20;

/// `run` on a thread with `bytes` of stack, or on this one where no such thread starts, so that
/// a machine that refuses the reservation still certifies. An `Err` is `run`'s panic.
#[cfg(not(target_arch = "wasm32"))]
pub(super) fn on_a_stack_of<T: Send>(
    bytes: usize,
    mut run: impl FnMut() -> T + Send,
) -> std::thread::Result<T> {
    let threaded = std::thread::scope(|scope| {
        let thread = std::thread::Builder::new()
            .stack_size(bytes)
            .spawn_scoped(scope, &mut run)
            .ok()?;
        Some(thread.join())
    });
    threaded.unwrap_or_else(|| catch_unwind(AssertUnwindSafe(run)))
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use crate::export::certify_on_this_stack;
    use crate::{CheckOptions, STDLIB, Vocab, check, lower_prelude};
    use std::thread::current;

    /// More than any address space holds.
    const NO_SUCH_STACK: usize = 1 << 50;

    #[test]
    fn work_runs_on_a_thread_of_its_own() {
        let ran_on = on_a_stack_of(STACK_BYTES, || current().id()).unwrap();

        assert_ne!(ran_on, current().id());
    }

    #[test]
    fn a_program_is_certified_on_this_thread_where_no_other_starts() {
        let prelude = lower_prelude(STDLIB, &Vocab::empty()).expect("the prelude lowers");
        let options = CheckOptions::new(&prelude);
        let checked = check("1 + 2", &options, &mut Default::default()).expect("accepted");

        let (ran_on, verdict) = on_a_stack_of(NO_SUCH_STACK, || {
            (current().id(), certify_on_this_stack(&checked))
        })
        .unwrap();

        assert_eq!(ran_on, current().id());
        verdict.expect("the program certifies");
    }
}
