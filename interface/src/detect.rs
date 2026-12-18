//! Which host vocabulary a program is written in, read from the names it uses.
//! The `goat` command and the Apple engine both choose a host this way.

use super::{HostKind, canvas, turtle};
use goat_checker::hir::Span;
use goat_checker::{GoatError, Vocab};
use goat_parser::lexer::{Token, TokenKind, declared_tags, tokenize};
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

/// The vocabulary `source` is written in: the canvas's when it names a canvas
/// event or shape, the turtle's when it names a turtle one or calls a turtle
/// function, and the turtle's when it names neither.
pub fn detect(source: &str) -> Detected {
    let names = Names::new();
    let tokens = tokenize(source);
    let own_tags: HashSet<&str> = declared_tags(source, &tokens).into_iter().collect();
    let bound: HashSet<&str> = tokens
        .windows(2)
        .filter(|w| w[0].kind == TokenKind::Name && is_punct(source, &w[1], "="))
        .map(|w| text(source, &w[0]))
        .collect();
    let (mut turtle, mut canvas) = (Vec::new(), Vec::new());
    for (i, token) in tokens.iter().enumerate() {
        let name = text(source, token);
        let after_dot = i > 0 && is_punct(source, &tokens[i - 1], ".");
        if token.kind != TokenKind::Name || own_tags.contains(name) || after_dot {
            continue;
        }
        let called = tokens
            .get(i + 1)
            .is_some_and(|after| is_punct(source, after, "("));
        let used = (name.to_string(), Span::new(token.start, token.end));
        if names.canvas_tags.contains(name) {
            canvas.push(used);
        } else if names.turtle_tags.contains(name)
            || (called && names.turtle_calls.contains(name) && !bound.contains(name))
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
