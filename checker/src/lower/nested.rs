//! A tag pattern inside a tag pattern, `Some(Ok(x))`, which goat has no syntax for: the parser
//! stops after the outer tag, and this says what to write instead.

use crate::error::GoatError;
use crate::hir::{FileId, Span};
use goat_parser::cst::Node;
use goat_parser::interp::Diagnostic;
use goat_parser::rule::Rule;

pub(super) fn nested_pattern(root: Node, found: &Diagnostic, file: FileId) -> Option<GoatError> {
    if found.message != "unexpected input, expected `then`" {
        return None;
    }
    let skipped = root.text().get(found.span.start..found.span.end)?;
    let inner = skipped.strip_prefix('(')?.trim_start();
    let after_name = inner.trim_start_matches(|c: char| c.is_alphanumeric() || c == '_');
    if after_name.len() == inner.len() || !after_name.trim_start().starts_with('(') {
        return None;
    }
    let outer = pattern_ending_at(root, found.span.start)?;
    let tag = outer.child(Rule::Name)?.text();
    Some(GoatError::new(
        Span::in_file(outer.span().start, found.span.end, file),
        format!(
            "An arm opens one tag at a time. Write `{tag}(answer) then`, and `match answer` \
             inside it."
        ),
    ))
}

fn pattern_ending_at(root: Node, end: usize) -> Option<Node> {
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        if node.is_rule(Rule::Pattern) && node.text().trim_end().len() + node.span().start == end {
            return Some(node);
        }
        pending.extend(
            node.children()
                .filter(|child| child.span().start < end && end <= child.span().end),
        );
    }
    None
}
