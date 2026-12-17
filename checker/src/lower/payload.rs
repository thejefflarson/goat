//! The payload record of a tag with several values: one field per value,
//! labelled `"0"`, `"1"`, ... in argument order. A tag with one value holds it as
//! is, so a record is positional only from two fields up, and no source record can
//! spell these labels. Every reader and writer of that shape goes through here.

use crate::ty::{Row, Ty};

/// The label of the `index`th value of a multi-value payload.
pub fn label(index: usize) -> String {
    index.to_string()
}

/// The position a payload label names, `None` for a label that is not one.
pub fn index_of(label: &str) -> Option<usize> {
    let index = label.parse().ok()?;
    (self::label(index) == label).then_some(index)
}

/// `items` paired with their labels, in order.
pub fn positional<T>(items: impl IntoIterator<Item = T>) -> Vec<(String, T)> {
    items
        .into_iter()
        .enumerate()
        .map(|(i, item)| (label(i), item))
        .collect()
}

/// The values of a closed row labelled exactly `"0"` .. `"n-1"` with `n >= 2`,
/// in argument order; `None` for any other row.
pub fn positional_fields(row: &Row) -> Option<Vec<&Ty>> {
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
            let wanted = label(i);
            fields.iter().find(|(l, _)| *l == wanted).map(|(_, ty)| *ty)
        })
        .collect()
}

/// The slot types of a tag's payload: none for a bare tag, one for a single
/// value, one for each positional field of several.
pub fn payload_slots(payload: &Ty) -> Vec<&Ty> {
    match payload {
        Ty::Unit => Vec::new(),
        Ty::Record(row) => positional_fields(row).unwrap_or_else(|| vec![payload]),
        single => vec![single],
    }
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
        assert_eq!(positional_fields(&Row::Var(0)), None);
    }

    #[test]
    fn a_one_field_positional_record_is_a_single_slot() {
        let payload = Ty::Record(row(&["0"]));
        assert_eq!(payload_slots(&payload), vec![&payload]);
        assert!(payload_slots(&Ty::Unit).is_empty());
    }

    #[test]
    fn labels_round_trip_and_only_canonical_text_is_an_index() {
        assert_eq!(index_of(&label(12)), Some(12));
        assert_eq!(index_of("01"), None);
        assert_eq!(index_of("+1"), None);
        assert_eq!(index_of("x"), None);
    }

    #[test]
    fn positional_pairs_items_with_labels_in_order() {
        assert_eq!(
            positional(["a", "b"]),
            vec![("0".to_string(), "a"), ("1".to_string(), "b")]
        );
    }
}
