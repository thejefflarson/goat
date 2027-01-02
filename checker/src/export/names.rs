//! What the certificate calls the variables a `let` or `letrec` quantifies. The checker numbers
//! its variables across the whole program, so two definitions that differ only in those numbers
//! would be two sets of types to spell, list and verify. Naming each by its place among the
//! names in scope makes them one, and renaming a quantified variable changes no scheme.

use crate::ty::TypeVar;
use goat_cert::syntax::Atom;
use std::collections::HashMap;

/// Above every variable of the checker's, and below the ones that stand for unnamed tags.
const FIRST_NAME: Atom = 1 << 30;

#[derive(Default)]
pub(super) struct Names {
    /// The variable each name in scope stands for, outermost first.
    named: Vec<TypeVar>,
    atoms: HashMap<TypeVar, Atom>,
    changes: usize,
}

impl Names {
    /// What the certificate calls `v` here.
    pub(super) fn atom(&self, v: TypeVar) -> Atom {
        self.atoms.get(&v).copied().unwrap_or(v)
    }

    /// The variable `a` stands for.
    pub(super) fn variable(&self, a: Atom) -> TypeVar {
        let at = a.checked_sub(FIRST_NAME).map(|at| at as usize);
        at.and_then(|at| self.named.get(at).copied()).unwrap_or(a)
    }

    pub(super) fn mark(&self) -> usize {
        self.named.len()
    }

    /// Names `v`, which has no name here.
    pub(super) fn introduce(&mut self, v: TypeVar) {
        if !self.atoms.contains_key(&v) {
            self.atoms.insert(v, FIRST_NAME + self.named.len() as Atom);
            self.named.push(v);
            self.changes += 1;
        }
    }

    /// How many times a name has begun or ended: `atom` answers alike while this stays the same.
    pub(super) fn changes(&self) -> usize {
        self.changes
    }

    /// Ends the scope of every name introduced since `mark`.
    pub(super) fn end(&mut self, mark: usize) {
        for v in self.named.drain(mark..) {
            self.atoms.remove(&v);
            self.changes += 1;
        }
    }
}
