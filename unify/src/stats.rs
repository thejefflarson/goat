//! Debug-only counts of how often the plain fragment keeps a record pair and why it lets one go.
//! The counts live in a [`Stats`] value the unifier carries and the caller reads back.

use std::cell::Cell;

thread_local! {
    static WALKED: Cell<u64> = const { Cell::new(0) };
}

/// Note that the depth walk (`free_through`) visited a node, or that folding compared a part of a
/// type with a recursive type inside it. Neither holds a [`Stats`], so they count on the thread
/// and a caller moves the count into its `Stats` with [`Stats::step_walked`].
pub fn walked_one() {
    if cfg!(debug_assertions) {
        WALKED.with(|walked| walked.set(walked.get() + 1));
    }
}

/// Why `Unifier::unify_row` was called on a pair of rows the plain fragment gave up on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

/// What one inference run counted, in debug builds. A [`Stats`] a caller hands to a check
/// comes back holding its counts added to whatever it held.
#[derive(Clone, Debug, Default)]
pub struct Stats {
    rows: u64,
    rows_plain: u64,
    steps: Cell<u64>,
    escapes: [u64; REASONS.len()],
    calls: [u64; CLASSES],
    classing: bool,
}

impl Stats {
    /// Count top-level calls by class too. Off by default, since the count walks both inputs.
    pub fn classing_calls() -> Stats {
        Stats {
            classing: cfg!(debug_assertions),
            ..Stats::default()
        }
    }

    pub fn rows_finished(&mut self, plain: bool) {
        if cfg!(debug_assertions) {
            self.rows += 1;
            self.rows_plain += u64::from(plain);
        }
    }

    /// One step of unifier work: a call of `unify_ty` or `unify_node`, a node the depth walk visits, a symbol the environment
    /// index asks about, or a symbol it reads again. A `Cell`, so the read-only environment
    /// lookups can count too.
    pub fn step(&self) {
        if cfg!(debug_assertions) {
            self.steps.set(self.steps.get() + 1);
        }
    }

    /// Count what [`walked_one`] noted since the last call as steps.
    pub fn step_walked(&self) {
        if cfg!(debug_assertions) {
            let walked = WALKED.with(|walked| walked.replace(0));
            self.steps.set(self.steps.get() + walked);
        }
    }

    pub fn row_escaped(&mut self, why: Escape) {
        if cfg!(debug_assertions) {
            self.escapes[why as usize] += 1;
        }
    }

    pub fn classing(&self) -> bool {
        self.classing
    }

    pub fn call_classed(&mut self, class: CallClass) {
        self.calls[class as usize] += 1;
    }

    /// `(record pairs unified, of which plain)`.
    pub fn rows(&self) -> (u64, u64) {
        (self.rows, self.rows_plain)
    }

    /// Unification steps taken, including those nested inside a top-level call.
    pub fn steps(&self) -> u64 {
        self.steps.get()
    }

    pub fn escapes(&self) -> Vec<(Escape, u64)> {
        REASONS
            .iter()
            .map(|why| (*why, self.escapes[*why as usize]))
            .collect()
    }

    /// Top-level calls of `class`.
    pub fn calls(&self, class: CallClass) -> u64 {
        self.calls[class as usize]
    }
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

const CLASSES: usize = 4;

#[cfg(all(test, debug_assertions))]
mod tests {
    use super::*;

    #[test]
    fn counts_stay_in_the_value_that_took_them() {
        let (mut a, b) = (Stats::default(), Stats::default());
        a.rows_finished(true);
        a.rows_finished(false);
        a.row_escaped(Escape::Rec);
        a.step();
        a.step();
        assert_eq!(a.steps(), 2);
        assert_eq!(b.steps(), 0);
        assert_eq!(a.rows(), (2, 1));
        assert_eq!(b.rows(), (0, 0));
        assert!(a.escapes().contains(&(Escape::Rec, 1)));
    }

    #[test]
    fn walked_nodes_become_steps_once() {
        let stats = Stats::default();
        walked_one();
        walked_one();
        stats.step_walked();
        stats.step_walked();
        assert_eq!(stats.steps(), 2);
    }

    #[test]
    fn calls_are_classed_only_when_asked() {
        assert!(!Stats::default().classing());
        let mut stats = Stats::classing_calls();
        assert!(stats.classing());
        stats.call_classed(CallClass::Maybe);
        assert_eq!(stats.calls(CallClass::Maybe), 1);
        assert_eq!(stats.calls(CallClass::Rec), 0);
    }
}
