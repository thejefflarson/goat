//! Debug-only counts of how often the plain fragment keeps a record pair and why it lets one go.
//! The counters are process-wide atomics and are compiled out of release builds.

use std::sync::atomic::{AtomicU64, Ordering};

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
