//! What every host does the same way when it runs an interactive program's
//! frame loop: how long a step it reports, and what it says when the program
//! gets stuck (ADR 0018: the policy lives once, in Rust; hosts call it).

/// The longest step, in milliseconds, a frame event reports.
pub const MAX_STEP_MS: f64 = 250.0;

/// What a host says when it stops a program that outlived its frame budget.
pub const STUCK_MESSAGE: &str =
    "your program got stuck: it kept running without finishing, so it was stopped";

/// The step a frame event reports for `elapsed_ms` since the last one, so a
/// stalled frame (a hidden tab, a debugger pause) is not replayed as one
/// enormous step. A clock that ran backwards or returned nothing reports no time.
pub fn clamp_step(elapsed_ms: f64) -> f64 {
    if elapsed_ms.is_nan() {
        0.0
    } else {
        elapsed_ms.clamp(0.0, MAX_STEP_MS)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_step_passes_through_up_to_the_limit() {
        assert_eq!(clamp_step(0.0), 0.0);
        assert_eq!(clamp_step(16.5), 16.5);
        assert_eq!(clamp_step(MAX_STEP_MS), MAX_STEP_MS);
    }

    #[test]
    fn a_stalled_frame_reports_the_limit() {
        assert_eq!(clamp_step(251.0), 250.0);
        assert_eq!(clamp_step(60_000.0), 250.0);
        assert_eq!(clamp_step(f64::INFINITY), 250.0);
    }

    #[test]
    fn a_clock_that_ran_backwards_reports_no_time() {
        assert_eq!(clamp_step(-5.0), 0.0);
        assert_eq!(clamp_step(f64::NAN), 0.0);
    }
}
