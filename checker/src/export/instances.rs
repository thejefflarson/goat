//! The instances a program uses its generalized variables at. A type of a function that recurs
//! through a variable can have an instance no fold reaches; when every use agrees on the instance,
//! the function is typed at it instead.

use super::types::{EMPTY, RowMap, TypeMap, Types};
use goat_cert::syntax::Atom;
use goat_cert::table::{Id, Node};
use std::collections::{BTreeMap, BTreeSet};

/// What the uses of one generalized variable stand for.
enum Uses {
    One(Id),
    Several,
}

impl Uses {
    fn record(uses: &mut BTreeMap<Atom, Uses>, a: Atom, instance: Id) {
        let known = uses.entry(a).or_insert(Uses::One(instance));
        if !matches!(known, Uses::One(t) if *t == instance) {
            *known = Uses::Several;
        }
    }

    fn only(&self) -> Option<Id> {
        match self {
            Uses::One(t) => Some(*t),
            Uses::Several => None,
        }
    }
}

/// Whether an instance says nothing of the row: a use that reads none of those entries.
fn says_nothing(types: &Types, r: Id) -> bool {
    r == EMPTY || matches!(types.node(r), Node::RowVar(_))
}

#[derive(Default)]
pub(super) struct Instances {
    types: BTreeMap<Atom, Uses>,
    rows: BTreeMap<Atom, Uses>,
    /// Whether an instance that says nothing of a row yields to the others, rather than being
    /// one more instance of it.
    blanks_yield: bool,
    /// Whether a type variable is held to the same: an instance that is a variable says nothing
    /// of it, and is written as whatever it is fixed at.
    types_yield: bool,
    /// The instances that say nothing, which count only for a row with no other.
    blank_rows: BTreeMap<Atom, Uses>,
    /// Each variable with a variable it was instantiated to.
    aliases: BTreeSet<(Atom, Atom)>,
    /// The variables of each scheme with a use its instance could not be spelled for.
    unfit: BTreeSet<Atom>,
}

impl Instances {
    pub(super) fn new(blanks_yield: bool) -> Instances {
        Instances {
            blanks_yield,
            ..Instances::default()
        }
    }

    /// [`Instances::new`] with blank rows yielding, and type variables likewise.
    pub(super) fn yielding_types() -> Instances {
        Instances {
            types_yield: true,
            ..Instances::new(true)
        }
    }

    pub(super) fn yields_types(&self) -> bool {
        self.types_yield
    }

    pub(super) fn record(&mut self, types: &Types, cs: &TypeMap, cr: &RowMap, fits: bool) {
        for (a, t) in cs {
            match types.node(*t) {
                Node::Var(v) if self.types_yield => {
                    self.aliases.insert((*a, *v));
                }
                _ => Uses::record(&mut self.types, *a, *t),
            }
        }
        for (a, r) in cr {
            if let Node::RowVar(v) = types.node(*r)
                && self.blanks_yield
            {
                self.aliases.insert((*a, *v));
            }
            let rows = if self.blanks_yield && says_nothing(types, *r) {
                &mut self.blank_rows
            } else {
                &mut self.rows
            };
            Uses::record(rows, *a, *r);
        }
        if !fits {
            self.unfit.extend(cs.keys());
            self.unfit.extend(cr.keys());
        }
    }

    /// Adds the aliases of an earlier pass over the same program, whose variables a later pass
    /// may have grounded.
    pub(super) fn add_aliases(&mut self, earlier: &Instances) {
        self.aliases.extend(&earlier.aliases);
    }

    fn aliases_of(&self, a: Atom) -> impl Iterator<Item = Atom> {
        self.aliases
            .iter()
            .filter(move |(of, _)| *of == a)
            .map(|(_, v)| *v)
    }

    fn only_row(&self, a: Atom) -> Option<Id> {
        self.rows
            .get(&a)
            .or_else(|| self.blank_rows.get(&a))
            .and_then(Uses::only)
    }

    /// The unfit variables and those their instances mention: an instance pins what it mentions
    /// in the context, so an outer function can no longer generalize it.
    fn wanted(&self, types: &Types) -> BTreeSet<Atom> {
        let mut wanted = BTreeSet::new();
        let mut left = self.unfit.clone();
        while let Some(a) = left.pop_first() {
            if !wanted.insert(a) {
                continue;
            }
            let mut mentioned = BTreeSet::new();
            let instances = [self.types.get(&a).and_then(Uses::only), self.only_row(a)];
            for instance in instances.into_iter().flatten() {
                let mut rows = BTreeSet::new();
                types.free(instance, &mut mentioned, &mut rows);
                mentioned.extend(rows);
            }
            left.extend(mentioned.difference(&wanted));
        }
        wanted
    }
}

/// The variables written as the one instance they are used at. No variable of its domain occurs
/// in its range, so one application is enough.
#[derive(Clone, Default)]
pub(super) struct Fixed {
    types: TypeMap,
    rows: RowMap,
}

impl Fixed {
    pub(super) fn contains(&self, a: Atom) -> bool {
        self.types.contains_key(&a) || self.rows.contains_key(&a)
    }

    pub(super) fn apply(&self, types: &mut Types, t: Id) -> Id {
        types.ap(&self.types, &self.rows, t)
    }

    /// Fixes each variable of `instances` that keeps a use from fitting and has one instance.
    /// Whether it fixed any.
    pub(super) fn extend(&mut self, types: &mut Types, instances: &Instances) -> bool {
        let mut grew = false;
        for a in instances.wanted(types) {
            if self.contains(a) {
                continue;
            }
            if let Some(t) = instances.types.get(&a).and_then(Uses::only) {
                grew |= self.fix_type(types, a, t);
                if instances.types_yield {
                    for v in instances.aliases_of(a) {
                        grew |= !self.contains(v) && self.fix_type(types, v, t);
                    }
                }
            } else if let Some(r) = instances.only_row(a) {
                grew |= self.fix_row(types, a, r);
                if says_nothing(types, r) {
                    continue;
                }
                for v in instances.aliases_of(a) {
                    grew |= !self.contains(v) && self.fix_row(types, v, r);
                }
            }
        }
        grew
    }

    fn fix_type(&mut self, types: &mut Types, a: Atom, t: Id) -> bool {
        let t = self.apply(types, t);
        let mut free = BTreeSet::new();
        let mut rows = BTreeSet::new();
        types.free(t, &mut free, &mut rows);
        if free.contains(&a) {
            return false;
        }
        self.substitute(types, &TypeMap::from([(a, t)]), &RowMap::new());
        self.types.insert(a, t);
        true
    }

    fn fix_row(&mut self, types: &mut Types, a: Atom, r: Id) -> bool {
        let r = self.apply(types, r);
        let mut free = BTreeSet::new();
        let mut type_vars = BTreeSet::new();
        types.free(r, &mut type_vars, &mut free);
        if free.contains(&a) {
            return false;
        }
        self.substitute(types, &TypeMap::new(), &RowMap::from([(a, r)]));
        self.rows.insert(a, r);
        true
    }

    fn substitute(&mut self, types: &mut Types, cs: &TypeMap, cr: &RowMap) {
        for t in self.types.values_mut().chain(self.rows.values_mut()) {
            *t = types.ap(cs, cr, *t);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::export::types::{BOOL, INT};

    fn seen(types: &Types, uses: &[(Atom, Id)], fits: bool) -> Instances {
        let mut instances = Instances::default();
        for (a, t) in uses {
            instances.record(types, &TypeMap::from([(*a, *t)]), &RowMap::new(), fits);
        }
        instances
    }

    #[test]
    fn a_variable_of_one_instance_is_fixed_at_it() {
        let mut types = Types::new();
        let (mut fixed, var) = (Fixed::default(), types.var(1));
        let instances = seen(&types, &[(1, INT), (1, INT)], false);
        assert!(fixed.extend(&mut types, &instances));
        assert_eq!(fixed.apply(&mut types, var), INT);
    }

    #[test]
    fn a_variable_is_left_alone_when_it_fits_or_has_two_instances() {
        let mut types = Types::new();
        let mut fixed = Fixed::default();
        let fits = seen(&types, &[(1, INT)], true);
        assert!(!fixed.extend(&mut types, &fits));
        let two = seen(&types, &[(1, INT), (1, BOOL)], false);
        assert!(!fixed.extend(&mut types, &two));
    }

    #[test]
    fn a_use_that_says_nothing_of_a_row_takes_the_instance_of_the_others() {
        let mut types = Types::new();
        let entries = types.ext(3, INT, EMPTY);
        let mut instances = Instances::new(true);
        for row in [types.row_var(2), entries] {
            instances.record(&types, &TypeMap::new(), &RowMap::from([(1, row)]), false);
        }
        let mut fixed = Fixed::default();
        assert!(fixed.extend(&mut types, &instances));
        for row in [1, 2] {
            let var = types.row_var(row);
            assert_eq!(fixed.apply(&mut types, var), entries);
        }
    }

    #[test]
    fn a_variable_instance_of_a_type_takes_the_instance_of_the_others() {
        let mut types = Types::new();
        let mut instances = Instances::yielding_types();
        for t in [types.var(2), INT] {
            instances.record(&types, &TypeMap::from([(1, t)]), &RowMap::new(), false);
        }
        let mut fixed = Fixed::default();
        assert!(fixed.extend(&mut types, &instances));
        for var in [1, 2] {
            let var = types.var(var);
            assert_eq!(fixed.apply(&mut types, var), INT);
        }
    }

    #[test]
    fn instances_that_mention_each_other_are_fixed_once() {
        let mut types = Types::new();
        let mut fixed = Fixed::default();
        let (one, two) = (types.var(1), types.var(2));
        let instances = seen(&types, &[(1, two), (2, one)], false);
        assert!(fixed.extend(&mut types, &instances));
        assert!(!fixed.extend(&mut types, &instances));
        assert_eq!(fixed.apply(&mut types, one), fixed.apply(&mut types, two));
    }
}
