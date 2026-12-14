//! Debug-only counts of how often the plain fragment keeps a record pair and why it lets one go.
//! The counters are process-wide atomics and are compiled out of release builds.

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

/// Why `Unifier::unify_row` was called on a pair of rows the plain fragment gave up on.
#[derive(Clone, Copy, Debug)]
pub enum Escape {
    VarConstrained,
    VarOccurs,
    Presence,
    LabelsDiffer,
    ClosedAgainstEntry,
    MethodFlags,
    Other,
    Receivers,
    Variant,
    Rec,
    TyVarKinds,
    TyVarOccurs,
    FuelOrLost,
}

const REASONS: [Escape; 13] = [
    Escape::VarConstrained,
    Escape::VarOccurs,
    Escape::Presence,
    Escape::LabelsDiffer,
    Escape::ClosedAgainstEntry,
    Escape::MethodFlags,
    Escape::Other,
    Escape::Receivers,
    Escape::Variant,
    Escape::Rec,
    Escape::TyVarKinds,
    Escape::TyVarOccurs,
    Escape::FuelOrLost,
];

static ROWS: AtomicU64 = AtomicU64::new(0);
static ROWS_PLAIN: AtomicU64 = AtomicU64::new(0);
static ESCAPES: [AtomicU64; 13] = [const { AtomicU64::new(0) }; 13];

pub fn rows_finished(plain: bool) {
    if cfg!(debug_assertions) {
        ROWS.fetch_add(1, Ordering::Relaxed);
        if plain {
            ROWS_PLAIN.fetch_add(1, Ordering::Relaxed);
        }
    }
}

pub fn row_escaped(why: Escape) {
    if cfg!(debug_assertions) {
        ESCAPES[why as usize].fetch_add(1, Ordering::Relaxed);
    }
}

/// `(record pairs unified, of which plain, escapes by reason)` since the process started.
pub fn snapshot() -> (u64, u64, Vec<(Escape, u64)>) {
    let by_reason = REASONS
        .iter()
        .map(|why| (*why, ESCAPES[*why as usize].load(Ordering::Relaxed)))
        .collect();
    (
        ROWS.load(Ordering::Relaxed),
        ROWS_PLAIN.load(Ordering::Relaxed),
        by_reason,
    )
}

/// Where a top-level `Unifier::unify` call stands against the class `unify_plain`'s most-general
/// claim covers (`plain::mg_arm`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallClass {
    Covered,
    /// Outside the class because a reading holds an entry of uncertain presence.
    Maybe,
    /// Outside the class because a reading holds a recursive type (a list, a recursive group).
    Rec,
    /// A reading too large to walk, counted as outside the class.
    Large,
}

static CLASSING: AtomicBool = AtomicBool::new(false);
static CALLS: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];

/// Start counting calls by class. Off by default, since the count walks both inputs.
pub fn class_calls() {
    CLASSING.store(cfg!(debug_assertions), Ordering::Relaxed);
}

pub fn classing_calls() -> bool {
    CLASSING.load(Ordering::Relaxed)
}

pub fn call_classed(class: CallClass) {
    CALLS[class as usize].fetch_add(1, Ordering::Relaxed);
}

/// Top-level calls of `class` since counting started.
pub fn calls(class: CallClass) -> u64 {
    CALLS[class as usize].load(Ordering::Relaxed)
}
