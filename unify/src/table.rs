//! A table from variables to values that keeps every earlier value, so it can be read as it
//! stood at a trail position. Each write takes the next position and nothing is deleted:
//! removing a variable writes an absence.
//!
//! This module sits outside `verus!`: Verus does not read it, and nothing here is verified yet.
//! It follows the style the verified store uses (a dense `Vec` indexed by variable, `Copy`
//! positions, no `Rc`, `RefCell` or `HashMap` of its own) so its operations can move inside
//! `verus!` once they have specifications. Only the rarely used `far` overflow is a `BTreeMap`.

use std::collections::BTreeMap;

/// A position on a table's trail: the number of writes made so far.
pub type Trail = u32;

struct Slot<V> {
    at: Trail,
    value: Option<V>,
}

struct Cell<V> {
    latest: Option<Slot<V>>,
    /// The slots `latest` replaced, oldest first.
    older: Vec<Slot<V>>,
}

pub struct Table<V> {
    /// The cell of variable `v` is `cells[v - base]` when that is within reach. Variables are
    /// handed out in increasing order, so the vector stays dense; a variable far from it, or
    /// below `base`, goes to `far`, which keeps one huge id from allocating a huge vector.
    base: u32,
    cells: Vec<Cell<V>>,
    far: BTreeMap<u32, Cell<V>>,
    newly_bound: Vec<u32>,
    tracks_newly_bound: bool,
    /// Variables whose latest write is a value, not an absence.
    live: usize,
    epoch: u64,
    trail: Trail,
    /// Writes at this position or later read as absent.
    horizon: Trail,
}

/// How far past the dense cells a write may land and still extend them.
const DENSE_REACH: usize = 4096;

impl<V> Cell<V> {
    fn empty() -> Self {
        Cell {
            latest: None,
            older: Vec::new(),
        }
    }
}

impl<V> Default for Table<V> {
    fn default() -> Self {
        Table {
            base: 0,
            cells: Vec::new(),
            far: BTreeMap::new(),
            newly_bound: Vec::new(),
            tracks_newly_bound: true,
            live: 0,
            epoch: 0,
            trail: 0,
            horizon: Trail::MAX,
        }
    }
}

impl<V> Table<V> {
    /// A table that does not list its writes for [`Table::take_newly_bound`], for a caller
    /// that never asks and would otherwise see the list grow without end.
    pub fn untracked() -> Self {
        Table {
            tracks_newly_bound: false,
            ..Table::default()
        }
    }

    /// Whether no variable holds a value now, whatever view is set.
    pub fn is_empty(&self) -> bool {
        self.live == 0
    }

    pub fn trail(&self) -> Trail {
        self.trail
    }

    /// A count that moves whenever a read could give a different answer.
    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    fn cell(&self, var: &u32) -> Option<&Cell<V>> {
        let dense = var
            .checked_sub(self.base)
            .and_then(|at| self.cells.get(at as usize));
        dense.or_else(|| self.far.get(var))
    }

    pub fn get(&self, var: &u32) -> Option<&V> {
        let cell = self.cell(var)?;
        let latest = cell.latest.as_ref()?;
        if latest.at < self.horizon {
            return latest.value.as_ref();
        }
        let mut at = cell.older.len();
        while at > 0 {
            at -= 1;
            if cell.older[at].at < self.horizon {
                return cell.older[at].value.as_ref();
            }
        }
        None
    }

    pub fn contains_key(&self, var: &u32) -> bool {
        self.get(var).is_some()
    }

    pub fn insert(&mut self, var: u32, value: V) {
        self.write(var, Some(value));
    }

    /// The variables with a value: the dense ones in increasing order, then the rest.
    pub fn iter(&self) -> impl Iterator<Item = (u32, &V)> {
        let dense = (0..self.cells.len()).map(|at| self.base + at as u32);
        dense
            .chain(self.far.keys().copied())
            .filter_map(|var| Some((var, self.get(&var)?)))
    }

    /// Read the table as it stood at trail position `at`, or as it is now for [`Trail::MAX`].
    /// The epoch moves so answers cached under another view are dropped.
    pub fn view(&mut self, at: Trail) {
        self.epoch += 1;
        self.horizon = at;
    }

    /// The variables written since the last call, in order. The list grows until it is taken.
    pub fn take_newly_bound(&mut self) -> Vec<u32> {
        std::mem::take(&mut self.newly_bound)
    }

    fn write(&mut self, var: u32, value: Option<V>) {
        self.epoch += 1;
        if self.tracks_newly_bound {
            self.newly_bound.push(var);
        }
        if self.cells.is_empty() && self.far.is_empty() {
            self.base = var;
        }
        let cell = match var.checked_sub(self.base) {
            Some(at) if (at as usize) < self.cells.len() + DENSE_REACH => {
                let at = at as usize;
                while self.cells.len() <= at {
                    self.cells.push(Cell::empty());
                }
                &mut self.cells[at]
            }
            _ => self.far.entry(var).or_insert_with(Cell::empty),
        };
        let slot = Slot {
            at: self.trail,
            value,
        };
        let now_live = slot.value.is_some();
        let was_live = match cell.latest.replace(slot) {
            Some(replaced) => {
                let was_live = replaced.value.is_some();
                cell.older.push(replaced);
                was_live
            }
            None => false,
        };
        self.live = self.live + usize::from(now_live) - usize::from(was_live);
        self.trail += 1;
    }
}

impl<V: Clone> Table<V> {
    /// Take the variable's value out, returning it. An absent variable writes nothing.
    pub fn remove(&mut self, var: &u32) -> Option<V> {
        let value = self.get(var).cloned()?;
        self.write(*var, None);
        Some(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_the_table_as_it_stood() {
        let mut table = Table::default();
        table.insert(3, 'a');
        let mark = table.trail();
        table.insert(3, 'b');
        table.insert(5, 'c');
        assert_eq!(table.get(&3), Some(&'b'));
        table.view(mark);
        assert_eq!(table.get(&3), Some(&'a'));
        assert_eq!(table.get(&5), None);
        table.view(0);
        assert_eq!(table.get(&3), None);
        table.view(Trail::MAX);
        assert_eq!(table.iter().collect::<Vec<_>>(), [(3, &'b'), (5, &'c')]);
    }

    #[test]
    fn removal_is_an_absence_on_the_trail() {
        let mut table = Table::default();
        table.insert(1, 10);
        let before = table.trail();
        assert_eq!(table.remove(&1), Some(10));
        assert_eq!(table.remove(&1), None);
        assert_eq!(table.trail(), before + 1);
        assert!(!table.contains_key(&1));
        table.view(before);
        assert_eq!(table.get(&1), Some(&10));
    }

    #[test]
    fn a_huge_variable_does_not_allocate_a_huge_vector() {
        let mut table = Table::default();
        table.insert(2, 'a');
        table.insert(u32::MAX, 'b');
        table.insert(u32::MAX - 1, 'c');
        assert_eq!(table.get(&(u32::MAX - 1)), Some(&'c'));
        assert_eq!(table.get(&u32::MAX), Some(&'b'));
        assert_eq!(table.get(&0), None);
        assert_eq!(table.iter().count(), 3);
    }

    #[test]
    fn a_write_below_the_first_variable_is_kept() {
        let mut table = Table::default();
        table.insert(4, 'a');
        table.insert(1, 'b');
        assert_eq!(table.get(&1), Some(&'b'));
        assert_eq!(table.get(&4), Some(&'a'));
        assert_eq!(table.iter().count(), 2);
    }

    #[test]
    fn newly_bound_lists_writes_once() {
        let mut table = Table::default();
        table.insert(2, ());
        table.insert(7, ());
        assert_eq!(table.take_newly_bound(), [2, 7]);
        assert!(table.take_newly_bound().is_empty());
    }

    #[test]
    fn is_empty_follows_values_not_writes() {
        let mut table = Table::default();
        assert!(table.is_empty());
        table.insert(1, 'a');
        table.insert(1, 'b');
        assert!(!table.is_empty());
        table.remove(&1);
        assert!(table.is_empty());
    }

    #[test]
    fn an_untracked_table_lists_no_writes() {
        let mut table = Table::untracked();
        table.insert(2, ());
        assert!(table.take_newly_bound().is_empty());
        assert!(table.contains_key(&2));
    }

    #[test]
    fn the_epoch_moves_with_writes_and_views() {
        let mut table = Table::default();
        let start = table.epoch();
        table.insert(0, ());
        let written = table.epoch();
        table.view(0);
        assert!(start < written && written < table.epoch());
    }
}
