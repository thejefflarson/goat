//! What is suggested for an unknown name: the names a program could have meant
//! at that spot, and an index that keeps finding them cheap. Also which prelude
//! names and tags neither those messages nor completion offers.

use super::*;
use crate::suggest::{Nearest, lowercase};

/// The prelude definitions that only the prelude and the compiler call.
const PRELUDE_HELPERS: &[&str] = &[
    "nothing",
    "link",
    "reverse_onto",
    "length_from",
    "item_from",
    "change_each_onto",
    "keep_onto",
    "sum_from",
    "biggest_from",
    "smallest_from",
    "insert_sorted",
    "sort_onto",
    "char_inside",
    "sin_series",
    "cos_series",
    "dict_height",
    "dict_node",
    "dict_rotate_right",
    "dict_rotate_left",
    "dict_lean_left",
    "dict_lean_right",
    "dict_balance",
    "dict_insert",
    "dict_lookup",
    "dict_has",
    "dict_leftmost",
    "dict_without_leftmost",
    "dict_join",
    "dict_remove",
    "dict_keys_onto",
    "dict_values_onto",
    "dict_size",
    "dict_each",
    "write_closers",
    "write_items",
    "write_fields",
    "write_value",
    "queue_new",
    "queue_is_full",
    "queue_put",
    "queue_is_empty",
    "queue_first",
    "queue_rest",
    "queue_peek",
    "task_finished",
    "task_failed",
    "task_peek",
    "change_together_parts",
    "cut_front",
    "cut_parts",
    "collect_parts",
    "agent_loop",
];

/// The prelude's tags that only its own functions build and match.
const PRELUDE_INTERNAL_TAGS: &[&str] = &["DictLeaf", "DictNode"];

/// Whether the prelude's tag `name` is one nothing suggests.
pub(crate) fn is_internal_tag(name: &str) -> bool {
    PRELUDE_INTERNAL_TAGS.contains(&name)
}

/// Past this many characters a name is only matched in another case, since
/// indexing its spellings costs the square of its length.
const LONGEST_INDEXED: usize = 64;

/// The symbols of `scope`, the prelude's names, that nothing suggests.
pub(super) fn hidden_symbols(
    scope: &HashMap<String, Symbol>,
    decoders: &[&str],
) -> HashSet<Symbol> {
    PRELUDE_HELPERS
        .iter()
        .chain(decoders)
        .filter_map(|name| scope.get(*name).copied())
        .collect()
}

/// `name` in lowercase, and each way of dropping one of its characters. Two names
/// within one edit or swap of each other have one of these in common.
fn spellings(name: &str) -> impl Iterator<Item = String> + use<> {
    let chars = lowercase(name);
    let drops = if chars.len() <= LONGEST_INDEXED {
        chars.len()
    } else {
        0
    };
    let whole: String = chars.iter().collect();
    let dropped = (0..drops).map(move |skip| {
        let kept = chars.iter().enumerate().filter(|(i, _)| *i != skip);
        kept.map(|(_, c)| *c).collect()
    });
    std::iter::once(whole).chain(dropped)
}

/// Names by their spellings, built when the first unknown name is reported.
#[derive(Clone, Default)]
pub(super) struct Spellings {
    names: HashSet<String>,
    by_spelling: HashMap<String, Vec<String>>,
}

impl Spellings {
    pub(super) fn add(&mut self, name: &str) {
        if self.names.insert(name.to_string()) {
            for spelling in spellings(name) {
                let sharing = self.by_spelling.entry(spelling).or_default();
                sharing.push(name.to_string());
            }
        }
    }

    /// Every added name that may be close to `written`.
    fn near<'a>(&'a self, written: &str) -> impl Iterator<Item = &'a str> {
        spellings(written)
            .filter_map(|spelling| self.by_spelling.get(&spelling))
            .flatten()
            .map(String::as_str)
    }
}

impl Lower {
    /// The end of the message for the unknown `name`, naming what it may have meant.
    pub(super) fn did_you_mean(&mut self, name: &str) -> String {
        self.names.scopes.index_spellings();
        let mut nearest = Nearest::to(name);
        let spellings = self.names.scopes.spellings.iter();
        for candidate in spellings.flat_map(|spellings| spellings.near(name)) {
            let usable = match self.names.scopes.resolve(candidate) {
                Some(symbol) => {
                    !self.names.hidden.contains(&symbol)
                        && !self.names.foreign_types.contains_key(&symbol)
                        && candidate != DISCARD_NAME
                }
                None => Builtin::named(candidate).is_some(),
            };
            if usable {
                nearest.offer(candidate);
            }
        }
        for tag in self.tags.suggested() {
            nearest.offer(tag);
        }
        match nearest.pick() {
            Some(tag) if self.tags.by_name.contains_key(tag) => {
                format!(", did you mean the tag `{tag}`?")
            }
            Some(known) => format!(", did you mean `{known}`?"),
            None => String::new(),
        }
    }
}

impl PreludeLowered {
    /// Whether `symbol` is a prelude definition that nothing suggests.
    pub(crate) fn is_hidden(&self, symbol: Symbol) -> bool {
        self.ctx.names.hidden.contains(&symbol)
    }
}

impl Tags {
    /// The tags to offer: all but the prelude's internal ones, whose names are
    /// the program's once it declares them.
    fn suggested(&self) -> impl Iterator<Item = &str> {
        self.by_name.keys().map(String::as_str).filter(|name| {
            !is_internal_tag(name)
                || !self.prelude.contains_key(*name)
                || self.replaced.contains(*name)
        })
    }

    /// The declared tag to offer for an unknown `name`.
    pub(super) fn similar(&self, name: &str) -> Option<&str> {
        Nearest::among(name, self.suggested())
    }
}

impl Names {
    /// The foreign type in scope to offer for an unknown `name`.
    pub(super) fn similar_foreign_type(&self, name: &str) -> Option<&str> {
        let types = self.scopes.visible.iter().filter(|(_, bound)| {
            bound
                .last()
                .is_some_and(|(symbol, _)| self.foreign_types.contains_key(symbol))
        });
        Nearest::among(name, types.map(|(declared, _)| declared.as_str()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The standard library's definitions a program may call.
    const PUBLIC: &str = "reverse add join unwrap_or expect and_then ok_or unwrap to_option first \
        rest truncate item each change_each keep count sum biggest smallest has sort sqrt \
        byte_length byte_at char_count char_at join_text byte_slice floor ceil round sin cos tan \
        dict_by dict print length change_together agent";

    #[test]
    fn every_standard_definition_is_either_offered_or_a_helper() {
        let lowered = lower_prelude(crate::STDLIB, &Vocab::empty()).expect("the library lowers");
        let public: HashSet<&str> = PUBLIC.split_whitespace().collect();
        let helpers: HashSet<&str> = PRELUDE_HELPERS.iter().copied().collect();
        let defined: HashSet<&str> = lowered
            .ctx
            .names
            .prelude_scope
            .keys()
            .map(String::as_str)
            .filter(|name| *name != DISCARD_NAME)
            .collect();
        assert!(public.is_disjoint(&helpers));
        assert_eq!(defined, &public | &helpers);
    }

    /// The standard library's tags a program may build or match.
    const PUBLIC_TAGS: &str = "Empty Link None Some Ok Err ValNumber ValWhole ValText ValBool \
        ValUnit ValItems ValFields ValTag ValFunction";

    #[test]
    fn every_standard_tag_is_either_offered_or_internal() {
        let lowered = lower_prelude(crate::STDLIB, &Vocab::empty()).expect("the library lowers");
        let public: HashSet<&str> = PUBLIC_TAGS.split_whitespace().collect();
        let internal: HashSet<&str> = PRELUDE_INTERNAL_TAGS.iter().copied().collect();
        let defined: HashSet<&str> = lowered
            .ctx
            .tags
            .prelude
            .keys()
            .map(String::as_str)
            .collect();
        assert!(public.is_disjoint(&internal));
        assert_eq!(defined, &public | &internal);
    }
}
