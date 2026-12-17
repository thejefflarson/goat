//! The one place the checker states "this cannot be absent". Each use names an
//! invariant the grammar or an earlier pass guarantees; reaching the panic is a
//! compiler bug, never a user error.

#[track_caller]
#[allow(
    clippy::expect_used,
    reason = "the single site for internal invariants"
)]
pub(crate) fn required<T>(value: Option<T>, invariant: &str) -> T {
    value.expect(invariant)
}

#[track_caller]
#[allow(
    clippy::expect_used,
    reason = "the single site for internal invariants"
)]
pub(crate) fn proved<T, E: std::fmt::Debug>(value: Result<T, E>, invariant: &str) -> T {
    value.expect(invariant)
}
