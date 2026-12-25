//! The receiver of an object literal's methods, read back off a method's type.

use super::types::{EMPTY, Types};
use goat_cert::syntax::Label;
use goat_cert::table::{Id, Node};

/// The entries of a method's receiver past the labels of its literal, `fields`: the row that
/// lets a method run on a record with more fields than the literal wrote.
pub(super) fn receiver_tail<V>(types: &mut Types, method: Id, fields: &[(usize, V)]) -> Option<Id> {
    let method = types.unrolled(method);
    let Node::Arrow(param, _) = *types.node(method) else {
        return None;
    };
    let param = types.unrolled(param);
    let row = types.as_record(param)?;
    let read = types.entries(row);
    let past = read
        .entries
        .into_iter()
        .filter(|(label, ..)| !fields.iter().any(|(l, _)| *l as Label == *label));
    Some(
        past.rev()
            .fold(read.tail, |rest, (l, p, t)| types.entry(l, p, t, rest)),
    )
}

/// The type of the first field of `row` labelled `label` that is surely there.
pub(super) fn field_of(types: &Types, row: Id, label: Label) -> Option<Id> {
    if row == EMPTY {
        return None;
    }
    let read = types.entries(row);
    read.entries
        .into_iter()
        .find(|(l, presence, _)| *l == label && presence.is_none())
        .map(|(_, _, t)| t)
}
