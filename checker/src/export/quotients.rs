//! Which variables only `/` constrains are written as variables, read off the types each use
//! instantiates them at.

use goat_cert::syntax::Atom;
use goat_cert::table::Node;
use std::collections::{BTreeSet, HashMap};

#[derive(Default)]
pub(super) struct Quotients {
    /// Variables some use instantiates at a type that is not a number.
    records: Vec<Atom>,
    /// The variables instantiated at each variable.
    instantiated_at: HashMap<Atom, Vec<Atom>>,
}

impl Quotients {
    /// Notes a use that instantiates `var` at `image`.
    pub(super) fn instantiated(&mut self, var: Atom, image: &Node) {
        match *image {
            Node::Var(at) => self.instantiated_at.entry(at).or_default().push(var),
            Node::Float | Node::Int => {}
            _ => self.records.push(var),
        }
    }

    /// The variables that must be able to take a record: those a use gives one, and those a use
    /// instantiates at one of these.
    pub(super) fn records(mut self) -> BTreeSet<Atom> {
        let mut found = BTreeSet::new();
        while let Some(var) = self.records.pop() {
            if found.insert(var) {
                let at = self.instantiated_at.remove(&var).unwrap_or_default();
                self.records.extend(at);
            }
        }
        found
    }
}
