//! The instances a program uses its generalized variables at. A type of a function that recurs
//! through a variable can have an instance no fold reaches; when every use agrees on the instance,
//! the function is typed at it instead.

use super::free;
use super::subst::{RowMap, TypeMap, ap_row, ap_typ};
use goat_cert::syntax::{Atom, Row, Typ};
use std::collections::{BTreeMap, BTreeSet};

/// What the uses of one generalized variable stand for.
enum Uses<T> {
    One(T),
    Several,
}

impl<T: PartialEq + Clone> Uses<T> {
    fn record(uses: &mut BTreeMap<Atom, Uses<T>>, a: Atom, instance: &T) {
        let known = uses.entry(a).or_insert_with(|| Uses::One(instance.clone()));
        if !matches!(known, Uses::One(t) if t == instance) {
            *known = Uses::Several;
        }
    }

    fn only(&self) -> Option<&T> {
        match self {
            Uses::One(t) => Some(t),
            Uses::Several => None,
        }
    }
}

/// Whether an instance says nothing of the row: a use that reads none of those entries.
fn says_nothing(r: &Row) -> bool {
    matches!(r, Row::Var(_) | Row::Empty)
}

#[derive(Default)]
pub(super) struct Instances {
    types: BTreeMap<Atom, Uses<Typ>>,
    rows: BTreeMap<Atom, Uses<Row>>,
    /// Whether an instance that says nothing of a row yields to the others, rather than being
    /// one more instance of it.
    blanks_yield: bool,
    /// Whether a type variable is held to the same: an instance that is a variable says nothing
    /// of it, and is written as whatever it is fixed at.
    types_yield: bool,
    /// The instances that say nothing, which count only for a row with no other.
    blank_rows: BTreeMap<Atom, Uses<Row>>,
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

    pub(super) fn record(&mut self, cs: &TypeMap, cr: &RowMap, fits: bool) {
        for (a, t) in cs {
            match t {
                Typ::Var(v) if self.types_yield => {
                    self.aliases.insert((*a, *v));
                }
                _ => Uses::record(&mut self.types, *a, t),
            }
        }
        for (a, r) in cr {
            if let Row::Var(v) = r
                && self.blanks_yield
            {
                self.aliases.insert((*a, *v));
            }
            let rows = if self.blanks_yield && says_nothing(r) {
                &mut self.blank_rows
            } else {
                &mut self.rows
            };
            Uses::record(rows, *a, r);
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

    fn only_row(&self, a: Atom) -> Option<&Row> {
        self.rows
            .get(&a)
            .or_else(|| self.blank_rows.get(&a))
            .and_then(Uses::only)
    }

    /// The unfit variables and those their instances mention: an instance pins what it mentions
    /// in the context, so an outer function can no longer generalize it.
    fn wanted(&self) -> BTreeSet<Atom> {
        let mut wanted = BTreeSet::new();
        let mut left = self.unfit.clone();
        while let Some(a) = left.pop_first() {
            if !wanted.insert(a) {
                continue;
            }
            let mut mentioned = BTreeSet::new();
            if let Some(t) = self.types.get(&a).and_then(Uses::only) {
                let mut rows = BTreeSet::new();
                free::of_type(t, &mut mentioned, &mut rows);
                mentioned.extend(rows);
            }
            if let Some(r) = self.only_row(a) {
                let mut rows = BTreeSet::new();
                free::of_row(r, &mut mentioned, &mut rows);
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

    pub(super) fn apply(&self, t: Typ) -> Typ {
        ap_typ(&self.types, &self.rows, &t)
    }

    /// Fixes each variable of `instances` that keeps a use from fitting and has one instance.
    /// Whether it fixed any.
    pub(super) fn extend(&mut self, instances: &Instances) -> bool {
        let mut grew = false;
        for a in instances.wanted() {
            if self.contains(a) {
                continue;
            }
            if let Some(t) = instances.types.get(&a).and_then(Uses::only) {
                grew |= self.fix_type(a, t);
                if instances.types_yield {
                    for v in instances.aliases_of(a) {
                        grew |= !self.contains(v) && self.fix_type(v, t);
                    }
                }
            } else if let Some(r) = instances.only_row(a) {
                grew |= self.fix_row(a, r);
                if says_nothing(r) {
                    continue;
                }
                for v in instances.aliases_of(a) {
                    grew |= !self.contains(v) && self.fix_row(v, r);
                }
            }
        }
        grew
    }

    fn fix_type(&mut self, a: Atom, t: &Typ) -> bool {
        let t = ap_typ(&self.types, &self.rows, t);
        let mut free = BTreeSet::new();
        let mut rows = BTreeSet::new();
        free::of_type(&t, &mut free, &mut rows);
        if free.contains(&a) {
            return false;
        }
        self.substitute(&TypeMap::from([(a, t.clone())]), &RowMap::new());
        self.types.insert(a, t);
        true
    }

    fn fix_row(&mut self, a: Atom, r: &Row) -> bool {
        let r = ap_row(&self.types, &self.rows, r);
        let mut free = BTreeSet::new();
        let mut types = BTreeSet::new();
        free::of_row(&r, &mut types, &mut free);
        if free.contains(&a) {
            return false;
        }
        self.substitute(&TypeMap::new(), &RowMap::from([(a, r.clone())]));
        self.rows.insert(a, r);
        true
    }

    fn substitute(&mut self, cs: &TypeMap, cr: &RowMap) {
        for t in self.types.values_mut() {
            *t = ap_typ(cs, cr, t);
        }
        for r in self.rows.values_mut() {
            *r = ap_row(cs, cr, r);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seen(uses: &[(Atom, Typ)], fits: bool) -> Instances {
        let mut instances = Instances::default();
        for (a, t) in uses {
            instances.record(&TypeMap::from([(*a, t.clone())]), &RowMap::new(), fits);
        }
        instances
    }

    #[test]
    fn a_variable_of_one_instance_is_fixed_at_it() {
        let mut fixed = Fixed::default();
        assert!(fixed.extend(&seen(&[(1, Typ::Int), (1, Typ::Int)], false)));
        assert!(fixed.apply(Typ::Var(1)) == Typ::Int);
    }

    #[test]
    fn a_variable_is_left_alone_when_it_fits_or_has_two_instances() {
        let mut fixed = Fixed::default();
        assert!(!fixed.extend(&seen(&[(1, Typ::Int)], true)));
        assert!(!fixed.extend(&seen(&[(1, Typ::Int), (1, Typ::Bool)], false)));
    }

    #[test]
    fn a_use_that_says_nothing_of_a_row_takes_the_instance_of_the_others() {
        let entries = Row::ext(3, Typ::Int, Row::Empty);
        let mut instances = Instances::new(true);
        for row in [Row::Var(2), entries.clone()] {
            instances.record(&TypeMap::new(), &RowMap::from([(1, row)]), false);
        }
        let mut fixed = Fixed::default();
        assert!(fixed.extend(&instances));
        for row in [1, 2] {
            let fixed = fixed.apply(Typ::record(Row::Var(row)));
            assert!(fixed == Typ::record(entries.clone()));
        }
    }

    #[test]
    fn a_variable_instance_of_a_type_takes_the_instance_of_the_others() {
        let mut instances = Instances::yielding_types();
        for t in [Typ::Var(2), Typ::Int] {
            instances.record(&TypeMap::from([(1, t)]), &RowMap::new(), false);
        }
        let mut fixed = Fixed::default();
        assert!(fixed.extend(&instances));
        for var in [1, 2] {
            assert!(fixed.apply(Typ::Var(var)) == Typ::Int);
        }
    }

    #[test]
    fn instances_that_mention_each_other_are_fixed_once() {
        let mut fixed = Fixed::default();
        let instances = seen(&[(1, Typ::Var(2)), (2, Typ::Var(1))], false);
        assert!(fixed.extend(&instances));
        assert!(!fixed.extend(&instances));
        assert!(fixed.apply(Typ::Var(1)) == fixed.apply(Typ::Var(2)));
    }
}
