//! What inference is told about the lowered tree so that a message can name what the source
//! wrote: which symbols are the prelude's own, and what a generated node stands for.

use super::*;

/// The prelude functions a diagnostic treats specially (ADR 0050).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PreludeFn {
    Item,
    /// `first`, `rest`, `biggest` and `smallest`, which find nothing in an empty list.
    End,
    CharAt,
    UnwrapOr,
    Expect,
    AndThen,
    OkOr,
    Unwrap,
    ToOption,
}

impl PreludeFn {
    const NAMES: [(&'static str, PreludeFn); 12] = [
        ("item", PreludeFn::Item),
        ("first", PreludeFn::End),
        ("rest", PreludeFn::End),
        ("biggest", PreludeFn::End),
        ("smallest", PreludeFn::End),
        ("char_at", PreludeFn::CharAt),
        ("unwrap_or", PreludeFn::UnwrapOr),
        ("expect", PreludeFn::Expect),
        ("and_then", PreludeFn::AndThen),
        ("ok_or", PreludeFn::OkOr),
        ("unwrap", PreludeFn::Unwrap),
        ("to_option", PreludeFn::ToOption),
    ];

    /// Each of these by the symbol the prelude binds it to.
    pub(super) fn bound_in(scope: &HashMap<String, Symbol>) -> HashMap<Symbol, PreludeFn> {
        Self::NAMES
            .iter()
            .filter_map(|(name, function)| Some((*scope.get(*name)?, *function)))
            .collect()
    }
}

#[derive(Clone, Debug, Default)]
pub struct Known {
    pub prelude: HashMap<Symbol, PreludeFn>,
    /// Generated nodes, by id, with where the value each stands for is written.
    pub stands_for: HashMap<ExprId, Span>,
    /// The call a list `match` is on, by the id of the name it was bound to so
    /// that an arm could read it again. What is wrong with it is said of the call.
    pub behind: HashMap<ExprId, Expr>,
    /// The first read of a list by an arm that runs after its `match` has
    /// picked it. The `match` has already said what is wrong with the list.
    pub rereads: HashSet<ExprId>,
    /// The start and end of each counted loop.
    pub loop_bounds: HashSet<ExprId>,
    /// The values the source drops: statements and loop bodies.
    pub dropped: HashSet<ExprId>,
    /// Each loop's function, with where it is entered.
    pub loops: Vec<(Symbol, ExprId)>,
    /// The prelude's `Option` and `Result` groups, which `?` takes apart whatever a program
    /// calls its own tags.
    pub option: Option<Arc<Group>>,
    pub result: Option<Arc<Group>>,
}

/// The tag that replaced a name the prelude no longer has.
pub(super) fn renamed(name: &str) -> Option<&'static str> {
    match name {
        "Found" => Some("Some"),
        "Missing" => Some("None"),
        _ => None,
    }
}

impl Lower {
    /// The tag now meant by `name`, after saying so, when `name` is one goat used to have and
    /// the program gives it no meaning of its own.
    pub(super) fn old_tag_name(&mut self, name: &str, span: Span) -> Option<&'static str> {
        let now = renamed(name)?;
        if self.resolve(name).is_some() || self.tags.by_name.contains_key(name) {
            return None;
        }
        self.diag.errors.push(GoatError::new(
            span,
            format!("`{name}` is called `{now}` now."),
        ));
        Some(now)
    }
}
