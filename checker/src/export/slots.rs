//! The calculus's slot codes for tag groups, and the readings of a type's parts they need.

use crate::ty::{Group, Row, Ty, TypeVar};

/// The calculus's slot code of a payload type: 0 the group itself, 1 to 5 Int,
/// Float, Bool, Unit, String, and 6 + j the group's `j`th `_`. Any other type has
/// no code of its own.
fn slot_code(ty: &Ty, group: &Group) -> Option<usize> {
    match ty {
        Ty::Int => Some(1),
        Ty::Float => Some(2),
        Ty::Bool => Some(3),
        Ty::Unit => Some(4),
        Ty::Str => Some(5),
        Ty::Var(v) if *v == Group::SELF => Some(0),
        Ty::Var(v) if *v < Group::SELF && Group::SELF - 1 - *v < group.params as TypeVar => {
            Some(6 + (Group::SELF - 1 - *v) as usize)
        }
        _ => None,
    }
}

/// The fields of a closed row labelled `"0"`, `"1"`, ... in order, which is how a
/// tag with several values holds them; `None` for any other row.
fn positional_fields(row: &Row) -> Option<Vec<&Ty>> {
    let mut fields = Vec::new();
    let mut at = row;
    loop {
        match at {
            Row::Empty => break,
            Row::Extend {
                label, field, rest, ..
            } => {
                fields.push((label.as_str(), &**field));
                at = rest;
            }
            _ => return None,
        }
    }
    if fields.len() < 2 {
        return None;
    }
    (0..fields.len())
        .map(|i| {
            let label = i.to_string();
            fields.iter().find(|(l, _)| *l == label).map(|(_, ty)| *ty)
        })
        .collect()
}

/// The slot types of a tag's payload: none for a bare tag, one for a single
/// value, one for each positional field of several.
fn payload_slots(payload: &Ty) -> Vec<&Ty> {
    match payload {
        Ty::Unit => Vec::new(),
        Ty::Record(row) => positional_fields(row).unwrap_or_else(|| vec![payload]),
        single => vec![single],
    }
}

/// The slot codes of each tag of `group`. A slot of a type the calculus has no
/// code for (a list, a record) becomes a further parameter of the group, after the
/// declared ones, numbered in the order of the tags; its type is read off each use.
/// `None` for such a slot when `extend` is false, which is the differential's reading.
pub(super) fn group_slots(group: &Group, extend: bool) -> Option<Vec<Vec<usize>>> {
    let mut extra = group.params;
    group
        .tags
        .iter()
        .map(|(_, payload)| {
            payload_slots(payload)
                .into_iter()
                .map(|slot| match slot_code(slot, group) {
                    Some(code) => Some(code),
                    None if extend => {
                        extra += 1;
                        Some(6 + extra - 1)
                    }
                    None => None,
                })
                .collect()
        })
        .collect()
}

/// The fields of a closed row, in order; `None` when it is open or has a
/// presence entry.
pub fn closed_fields(row: &Row) -> Option<Vec<(&str, &Ty)>> {
    let mut fields = Vec::new();
    let mut at = row;
    loop {
        match at {
            Row::Empty => return Some(fields),
            Row::Extend {
                label, field, rest, ..
            } => {
                fields.push((label.as_str(), &**field));
                at = rest;
            }
            _ => return None,
        }
    }
}

/// The tags of a variant row, whatever it ends in.
pub(super) fn tags_before_tail(row: &Row) -> Vec<(&str, &Ty)> {
    let mut fields = Vec::new();
    let mut at = row;
    while let Row::Extend {
        label, field, rest, ..
    } = at
    {
        fields.push((label.as_str(), &**field));
        at = rest;
    }
    fields
}

/// The parts of `actual` that stand where `pattern`, a tag's payload type in a
/// group, holds one of the group's parameters.
pub fn read_params<'a>(pattern: &Ty, actual: &'a Ty, params: &mut [Option<&'a Ty>]) {
    match (pattern, actual) {
        (&Ty::Var(v), _) if v < Group::SELF && Group::SELF - 1 - v < params.len() as TypeVar => {
            params[(Group::SELF - 1 - v) as usize].get_or_insert(actual);
        }
        (Ty::Record(wanted), Ty::Record(given)) => {
            if let (Some(wanted), Some(given)) = (closed_fields(wanted), closed_fields(given)) {
                for (label, field) in wanted {
                    if let Some((_, part)) = given.iter().find(|(l, _)| *l == label) {
                        read_params(field, part, params);
                    }
                }
            }
        }
        _ => {}
    }
}

/// The types at a use of a tag's slots that have no code of their own, in the
/// order `group_slots` numbers them as further parameters.
pub(super) fn uncoded_slots<'a>(group: &Group, pattern: &Ty, actual: &'a Ty) -> Vec<&'a Ty> {
    let uses: Vec<&Ty> = match pattern {
        Ty::Unit => Vec::new(),
        Ty::Record(row) if positional_fields(row).is_some() => match actual {
            Ty::Record(given) => positional_fields(given).unwrap_or_default(),
            _ => Vec::new(),
        },
        _ => vec![actual],
    };
    payload_slots(pattern)
        .into_iter()
        .zip(uses)
        .filter(|(slot, _)| slot_code(slot, group).is_none())
        .map(|(_, used)| used)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(labels: &[&str]) -> Row {
        Row::of(labels.iter().map(|l| (l.to_string(), Ty::Int)))
    }

    #[test]
    fn positional_fields_need_two_or_more_dense_labels() {
        assert_eq!(positional_fields(&row(&[])), None);
        assert_eq!(positional_fields(&row(&["0"])), None);
        assert_eq!(
            positional_fields(&row(&["0", "1"])).map(|f| f.len()),
            Some(2)
        );
        assert_eq!(
            positional_fields(&row(&["1", "0"])).map(|f| f.len()),
            Some(2)
        );
        assert_eq!(positional_fields(&row(&["0", "2"])), None);
        assert_eq!(positional_fields(&row(&["a", "b"])), None);
    }

    #[test]
    fn a_one_field_positional_record_is_a_single_slot() {
        let payload = Ty::Record(row(&["0"]));
        assert_eq!(payload_slots(&payload), vec![&payload]);
        assert!(payload_slots(&Ty::Unit).is_empty());
    }
}
