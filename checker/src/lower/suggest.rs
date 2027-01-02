//! The "did you mean" suggestions in diagnostics: the nearest known name within one edit.

use super::*;

/// Whether `a` becomes `b` by swapping two neighbors: `imgae` for `image`.
pub(super) fn one_swap_apart(a: &[char], b: &[char]) -> bool {
    a.len() == b.len()
        && a.iter().zip(b).position(|(x, y)| x != y).is_some_and(|i| {
            i + 1 < a.len() && a[i] == b[i + 1] && a[i + 1] == b[i] && a[i + 2..] == b[i + 2..]
        })
}

pub(super) fn within_one_edit(a: &[char], b: &[char]) -> bool {
    if a.len().abs_diff(b.len()) > 1 {
        return false;
    }
    let common = a.iter().zip(b).take_while(|(x, y)| x == y).count();
    let (a, b) = (&a[common..], &b[common..]);
    match a.len().cmp(&b.len()) {
        std::cmp::Ordering::Equal => a.is_empty() || a[1..] == b[1..],
        std::cmp::Ordering::Greater => a[1..] == *b,
        std::cmp::Ordering::Less => *a == b[1..],
    }
}

impl Tags {
    /// The declared tag closest to an unknown `name`: the same word in another
    /// case, or one edit away. goat's `Ok` is offered only for its own word,
    /// since one edit of two letters would offer it for `k` or `on`.
    pub(super) fn similar(&self, name: &str) -> Option<&str> {
        let name: Vec<char> = name.to_lowercase().chars().collect();
        let goats_ok = |tag: &str| tag == "Ok" && !self.replaced.contains(tag);
        self.by_name
            .keys()
            .filter(|tag| {
                let lower: Vec<char> = tag.to_lowercase().chars().collect();
                lower == name || (!goats_ok(tag) && within_one_edit(&lower, &name))
            })
            .min()
            .map(String::as_str)
    }
}

impl Names {
    /// The foreign type in scope closest to an unknown `name`: the same word in
    /// another case, or one edit away.
    pub(super) fn similar_foreign_type(&self, name: &str) -> Option<&str> {
        let name: Vec<char> = name.to_lowercase().chars().collect();
        self.scopes
            .visible
            .iter()
            .filter(|(_, bound)| {
                bound
                    .last()
                    .is_some_and(|(symbol, _)| self.foreign_types.contains_key(symbol))
            })
            .map(|(declared, _)| declared.as_str())
            .filter(|declared| {
                let declared: Vec<char> = declared.to_lowercase().chars().collect();
                within_one_edit(&declared, &name) || one_swap_apart(&declared, &name)
            })
            .min()
    }
}
