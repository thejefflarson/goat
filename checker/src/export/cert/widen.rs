//! A function over an object with methods, `program(o) do o.peek() done`. The checker gives the
//! parameter a receiver of the one method the function calls, `mu s. {peek: s -> r | q}`, and each
//! use puts the object's other methods into `q`. Those take the object, which is then written one
//! unrolling deeper than the parameter, under a method's arrow where no conversion reaches. This
//! writing names them in the parameter, `mu s. {peek: s -> r, pair: s -> t | q}`: the checker's
//! type at that instance of `q`.

use super::extend::close;
use super::tie::each_receiver;
use super::*;

/// Stands for the parameter's type in the methods it is given.
pub(super) const SELF: Atom = FIRST_TAIL_VAR - 2;

/// A parameter's type, `mu binder. row`, where the row ends in a variable.
pub(super) struct Open {
    binder: TypeVar,
    receiver: Ty,
    methods: Vec<String>,
}

/// By the row variable the parameter's type ends in.
pub(super) type Widenings = HashMap<TypeVar, Open>;

/// Each receiver with a method whose row ends in a variable.
pub(super) fn widenings(typed: &Typed) -> Widenings {
    let mut found = Widenings::new();
    each_receiver(typed, &mut |receiver, binder, mut row| {
        let mut methods = Vec::new();
        while let Row::Extend {
            label, field, rest, ..
        } = row
        {
            if matches!(&**field, Ty::Func(params, _) if params.first() == Some(&Ty::Var(binder))) {
                methods.push(label.clone());
            }
            row = rest;
        }
        if let Row::Var(tail) = row
            && !methods.is_empty()
        {
            found.entry(*tail).or_insert_with(|| Open {
                binder,
                receiver: receiver.clone(),
                methods,
            });
        }
    });
    found
}

/// The entries of the record `method`'s receiver is, when they include the method itself.
fn receiver_of(object: &CRow, method: Label) -> Option<CRow> {
    let CTyp::Arrow(param, _) = unrolled(entry_type(object, method)?)? else {
        return None;
    };
    let CTyp::Mu(body) = &*param else {
        return None;
    };
    let CTyp::Record(row) = &**body else {
        return None;
    };
    entry_type(row, method)?;
    Some((**row).clone())
}

/// The entries of `row` that mention the record they are in, with [`SELF`] for it.
fn dependent(row: &CRow) -> Vec<(Label, CTyp)> {
    let mut found = Vec::new();
    let mut at = row;
    while let CRow::Ext(label, t, rest) = at {
        if let Some(opened) = open_typ(0, &CTyp::Var(SELF), t).filter(|opened| *opened != **t) {
            found.push((*label, opened));
        }
        at = rest;
    }
    found
}

impl Exporter<'_> {
    /// The methods the parameter `open` is given: those that every object in scope with its
    /// methods takes itself for, each taking [`SELF`].
    fn added_methods(&mut self, tail: TypeVar, open: &Open) -> Vec<(Label, CTyp)> {
        if let Some(added) = self.added.get(&tail) {
            return added.clone();
        }
        let named: Vec<Label> = open.methods.iter().map(|m| self.label(m)).collect();
        let receivers: Vec<CRow> = self
            .scope
            .iter()
            .filter_map(|entry| {
                let CTyp::Record(object) = &entry.scheme.body else {
                    return None;
                };
                let receiver = receiver_of(object, named[0])?;
                named
                    .iter()
                    .all(|l| entry_type(&receiver, *l).is_some())
                    .then_some(receiver)
            })
            .collect();
        let Some((first, others)) = receivers.split_first() else {
            return Vec::new();
        };
        let shared: Vec<BTreeSet<Label>> = others
            .iter()
            .map(|r| dependent(r).into_iter().map(|(l, _)| l).collect())
            .collect();
        let added: Vec<(Label, CTyp)> = dependent(first)
            .into_iter()
            .filter(|(l, _)| !named.contains(l) && shared.iter().all(|s| s.contains(l)))
            .map(|(label, t)| {
                let (ts, rs) = self.copies(&t);
                (label, ap_typ(&ts, &rs, &t))
            })
            .collect();
        self.added.insert(tail, added.clone());
        added
    }

    /// `rest`, the row variable `tail` or what it is grounded to, after the methods its parameter
    /// is given.
    pub(super) fn widened(&mut self, tail: TypeVar, rest: CRow) -> R<CRow> {
        let widenings = self.widenings;
        let Some(open) = widenings.and_then(|w| w.get(&tail)) else {
            return Ok(rest);
        };
        let added = self.added_methods(tail, open);
        if added.is_empty() {
            return Ok(rest);
        }
        let depth = self.binders.iter().rev().position(|b| *b == open.binder);
        let written: Vec<(Label, CTyp)> = match depth {
            Some(depth) => added
                .into_iter()
                .map(|(label, t)| (label, close(&t, SELF, depth as u32)))
                .collect(),
            None => {
                let receiver = self.translate(&open.receiver)?;
                added
                    .into_iter()
                    .map(|(label, t)| (label, replace(&t, &CTyp::Var(SELF), &receiver)))
                    .collect()
            }
        };
        Ok(written
            .into_iter()
            .rev()
            .fold(rest, |rest, (label, t)| CRow::ext(label, t, rest)))
    }
}
