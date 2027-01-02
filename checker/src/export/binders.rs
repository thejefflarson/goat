//! The names in scope as the reader walks the tree, found by symbol.

use super::sexp::Core;
use crate::hir::Symbol;
use goat_cert::MixMap;
use std::collections::HashMap;

/// What a name in scope is bound by: a parameter or `let`, one binder; or a
/// group of functions, which share one binder naming the record of them, each
/// reached by the label it has in that record.
pub(super) enum Binder {
    Bound(Symbol),
    Group(HashMap<Symbol, usize>),
}

/// Where a binder binds a symbol: its place from the outermost, and the label when it is a group.
type Binding = (usize, Option<usize>);

#[derive(Default)]
pub(super) struct Binders {
    stack: Vec<Binder>,
    /// The places that bind each symbol, innermost last: a block is a chain of binders as long as
    /// it is, so a search of the stack at each use would cost the square of it.
    bound: MixMap<Symbol, Vec<Binding>>,
}

impl Binders {
    pub(super) fn len(&self) -> usize {
        self.stack.len()
    }

    pub(super) fn push(&mut self, binder: Binder) {
        let at = self.stack.len();
        match &binder {
            Binder::Bound(symbol) => self.bound.entry(*symbol).or_default().push((at, None)),
            Binder::Group(members) => {
                for (symbol, label) in members {
                    let binding = (at, Some(*label));
                    self.bound.entry(*symbol).or_default().push(binding);
                }
            }
        }
        self.stack.push(binder);
    }

    pub(super) fn pop(&mut self) {
        match self.stack.pop() {
            Some(Binder::Bound(symbol)) => self.unbind(symbol),
            Some(Binder::Group(members)) => members.into_keys().for_each(|s| self.unbind(s)),
            None => {}
        }
    }

    pub(super) fn truncate(&mut self, mark: usize) {
        while self.stack.len() > mark {
            self.pop();
        }
    }

    fn unbind(&mut self, symbol: Symbol) {
        if let Some(places) = self.bound.get_mut(&symbol) {
            places.pop();
        }
    }

    /// The core term for a use of `symbol`, or `None` when no binder in scope binds it. It looks
    /// up by symbol, not by name, because a hoisted group can sit past a binding that reuses a
    /// name a member reads from further out.
    pub(super) fn var(&self, symbol: Symbol) -> Option<Core> {
        let &(at, label) = self.bound.get(&symbol)?.last()?;
        let variable = Core::Var(self.stack.len() - 1 - at);
        Some(match label {
            Some(label) => Core::Proj(Box::new(variable), label),
            None => variable,
        })
    }
}

impl Extend<Binder> for Binders {
    fn extend<I: IntoIterator<Item = Binder>>(&mut self, binders: I) {
        binders.into_iter().for_each(|b| self.push(b));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// How far out `symbol`'s binder is, and its label there.
    fn found(binders: &Binders, symbol: Symbol) -> Option<(usize, Option<usize>)> {
        match binders.var(symbol)? {
            Core::Var(depth) => Some((depth, None)),
            Core::Proj(group, label) => match *group {
                Core::Var(depth) => Some((depth, Some(label))),
                _ => None,
            },
            _ => None,
        }
    }

    #[test]
    fn a_symbol_is_found_at_its_innermost_binder_until_that_binder_ends() {
        let mut binders = Binders::default();
        binders.push(Binder::Bound(1));
        binders.push(Binder::Group(HashMap::from([(2, 7), (1, 8)])));
        binders.push(Binder::Bound(3));
        assert_eq!(found(&binders, 1), Some((1, Some(8))));
        binders.truncate(1);
        assert_eq!(found(&binders, 1), Some((0, None)));
        assert_eq!(found(&binders, 2), None);
        assert_eq!(found(&binders, 3), None);
    }
}
