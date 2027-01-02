//! Which host vocabulary a program is written in, read from the names it uses.
//! The `goat` command and the Apple engine both choose a host this way.

use super::{HostKind, canvas, turtle};
use goat_checker::hir::Span;
use goat_checker::{GoatError, Vocab};
use goat_parser::cst::Cst;
use goat_parser::interp::parse_recovering;
use goat_parser::lexer::{Token, TokenKind, declared_tags, tokenize};
use goat_parser::rule::Rule;
use std::collections::HashSet;

/// What the names a program uses say about its vocabulary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Detected {
    /// It names a turtle event, shape or call, or neither vocabulary.
    Turtle,
    /// It names a canvas event or shape.
    Canvas,
    /// It names both: each vocabulary's names, in source order.
    Mixed {
        turtle: Vec<(String, Span)>,
        canvas: Vec<(String, Span)>,
    },
}

/// A host a program's names can choose: never the editor or the theme reader.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DetectedHost {
    Turtle,
    Canvas,
}

impl From<DetectedHost> for HostKind {
    fn from(host: DetectedHost) -> HostKind {
        match host {
            DetectedHost::Turtle => HostKind::Turtle,
            DetectedHost::Canvas => HostKind::Canvas,
        }
    }
}

impl Detected {
    /// The host the program is written for; a mixed program is the checker's
    /// error, at the first name of each vocabulary.
    pub fn host(self) -> Result<DetectedHost, GoatError> {
        match self {
            Detected::Turtle => Ok(DetectedHost::Turtle),
            Detected::Canvas => Ok(DetectedHost::Canvas),
            Detected::Mixed { turtle, canvas } => {
                Err(goat_checker::error::mixed_vocabularies(&turtle, &canvas))
            }
        }
    }
}

/// The names only one vocabulary knows: event and shape tags from its `Vocab`,
/// and for the turtle the calls its prelude declares. A name both know says
/// nothing about which is meant.
struct Names {
    turtle_tags: HashSet<String>,
    canvas_tags: HashSet<String>,
    turtle_calls: HashSet<String>,
}

impl Names {
    fn new() -> Names {
        let tags =
            |vocab: &Vocab| -> HashSet<String> { vocab.tag_names().map(str::to_string).collect() };
        let (turtle, canvas) = (tags(&turtle::vocab()), tags(&canvas::vocab()));
        Names {
            turtle_tags: turtle.difference(&canvas).cloned().collect(),
            canvas_tags: canvas.difference(&turtle).cloned().collect(),
            turtle_calls: declared_calls(turtle::DECLARATIONS),
        }
    }
}

/// The names `source` binds to a `foreign` function: `forward = foreign ...`.
fn declared_calls(source: &str) -> HashSet<String> {
    let tokens = tokenize(source);
    tokens
        .windows(3)
        .filter(|w| w[0].kind == TokenKind::Name && is_punct(source, &w[1], "="))
        .filter(|w| text(source, &w[2]) == "foreign")
        .map(|w| text(source, &w[0]).to_string())
        .collect()
}

fn text<'a>(source: &'a str, token: &Token) -> &'a str {
    &source[token.start..token.end]
}

fn is_punct(source: &str, token: &Token, punct: &str) -> bool {
    token.kind == TokenKind::Punct && text(source, token) == punct
}

/// A name that may be a host's, where `source` uses it.
struct Mention<'a> {
    name: &'a str,
    span: Span,
    /// Called, and so possibly a host's function.
    called: bool,
}

/// The names in a parsed program that aren't its own: not a record's label or a
/// field, and not bound or declared anywhere in it, whatever the scope. A
/// pattern's head is a tag even when a binding shares its name, so only the
/// program's own tag takes it away from the host.
fn mentions_in_tree(cst: &Cst) -> Vec<Mention<'_>> {
    let (mut bound, mut tags) = (HashSet::new(), HashSet::new());
    let (mut uses, mut heads) = (Vec::new(), Vec::new());
    let mut pending = vec![cst.root()];
    while let Some(node) = pending.pop() {
        let mut children = node.children().peekable();
        while let Some(child) = children.next() {
            if !child.is_rule(Rule::Name) {
                pending.push(child);
                continue;
            }
            let name = child.text();
            let mention = |called| Mention {
                name,
                span: Span::new(child.span().start, child.span().end),
                called,
            };
            match node.rule() {
                Some(
                    Rule::Declaration
                    | Rule::RecordPattern
                    | Rule::ListPattern
                    | Rule::RestBinding
                    | Rule::Params
                    | Rule::Labels
                    | Rule::CountLoop
                    | Rule::EachLoop,
                ) => {
                    bound.insert(name);
                }
                Some(Rule::TagCase) => {
                    tags.insert(name);
                }
                Some(
                    Rule::Field
                    | Rule::Access
                    | Rule::Take
                    | Rule::FieldType
                    | Rule::GroupName
                    | Rule::ForeignName,
                ) => {}
                Some(Rule::Pattern) => heads.push(mention(false)),
                _ => uses.push(mention(
                    children.peek().is_some_and(|next| next.is_rule(Rule::Call)),
                )),
            }
        }
    }
    uses.retain(|used| !bound.contains(used.name));
    uses.append(&mut heads);
    uses.retain(|used| !tags.contains(used.name));
    uses.sort_by_key(|used| used.span.start);
    uses
}

/// The names in a program that doesn't parse, read from its tokens: all but
/// its own tags and what follows a `.`, where a name it binds is still a
/// host's tag but not a host's function.
fn mentions_in_tokens(source: &str) -> Vec<Mention<'_>> {
    let tokens = tokenize(source);
    let own_tags: HashSet<&str> = declared_tags(source, &tokens).into_iter().collect();
    let bound: HashSet<&str> = tokens
        .windows(2)
        .filter(|w| w[0].kind == TokenKind::Name && is_punct(source, &w[1], "="))
        .map(|w| text(source, &w[0]))
        .collect();
    let mut mentions = Vec::new();
    for (i, token) in tokens.iter().enumerate() {
        let name = text(source, token);
        let after_dot = i > 0 && is_punct(source, &tokens[i - 1], ".");
        if token.kind != TokenKind::Name || own_tags.contains(name) || after_dot {
            continue;
        }
        let called = tokens
            .get(i + 1)
            .is_some_and(|after| is_punct(source, after, "("));
        mentions.push(Mention {
            name,
            span: Span::new(token.start, token.end),
            called: called && !bound.contains(name),
        });
    }
    mentions
}

/// The vocabulary `source` is written in: the canvas's when it names a canvas
/// event or shape, the turtle's when it names a turtle one or calls a turtle
/// function, and the turtle's when it names neither.
pub fn detect(source: &str) -> Detected {
    let names = Names::new();
    let parsed = parse_recovering(source);
    let mentions = if parsed.diagnostics.is_empty() {
        mentions_in_tree(&parsed.cst)
    } else {
        mentions_in_tokens(source)
    };
    let (mut turtle, mut canvas) = (Vec::new(), Vec::new());
    for Mention { name, span, called } in mentions {
        let used = (name.to_string(), span);
        if names.canvas_tags.contains(name) {
            canvas.push(used);
        } else if names.turtle_tags.contains(name) || (called && names.turtle_calls.contains(name))
        {
            turtle.push(used);
        }
    }
    match (turtle.is_empty(), canvas.is_empty()) {
        (_, true) => Detected::Turtle,
        (true, false) => Detected::Canvas,
        (false, false) => Detected::Mixed { turtle, canvas },
    }
}
