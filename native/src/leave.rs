//! The way out of a task's generated code, which has no unwind tables and nothing to release:
//! a jump from the trap back to where the thread called it.

use std::ffi::c_void;

/// Whether a thread can be brought back from a trap. Elsewhere it has to stay where it stopped.
pub const CAN_LEAVE: bool = cfg!(unix);

#[cfg(unix)]
unsafe extern "C" {
    fn goat_task_guard(body: unsafe extern "C" fn(*mut c_void), arg: *mut c_void) -> i32;
    fn goat_task_leave() -> !;
}

/// Runs `body`, returning its result, or `None` if [`leave`] ended it.
pub fn guarded<R, F: FnOnce() -> R>(body: F) -> Option<R> {
    #[cfg(unix)]
    {
        struct Call<F, R> {
            body: Option<F>,
            result: Option<R>,
        }
        unsafe extern "C" fn run<F: FnOnce() -> R, R>(arg: *mut c_void) {
            // SAFETY: `arg` is the `Call` that `guarded` holds through the guarded call.
            let call = unsafe { &mut *arg.cast::<Call<F, R>>() };
            call.result = call.body.take().map(|body| body());
        }
        let mut call = Call {
            body: Some(body),
            result: None,
        };
        // SAFETY: `run` takes the `Call` passed beside it, which outlives the call.
        unsafe { goat_task_guard(run::<F, R>, (&raw mut call).cast()) };
        call.result
    }
    #[cfg(not(unix))]
    Some(body())
}

/// Returns from the [`guarded`] call this thread is in.
///
/// # Safety
/// [`CAN_LEAVE`] holds, the thread is inside [`guarded`], and no frame between the two has
/// anything left to drop.
pub unsafe fn leave() -> ! {
    #[cfg(unix)]
    // SAFETY: the caller's contract.
    unsafe {
        goat_task_leave()
    }
    #[cfg(not(unix))]
    unreachable!("a thread cannot be left here")
}
