//! Diagnostics produced by lowering and type inference, carrying a source span
//! so they can be rendered with a caret pointing at the offending text.

use crate::hir::Span;
use std::fmt;

/// What an error is about, for the callers that treat a class of errors
/// differently from the rest (the corpus reader skips them).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ErrorKind {
    #[default]
    Other,
    /// A method used as a plain function or the reverse: the dot or `::` met a
    /// field of the other flag, which the calculus does not track.
    MethodFlag,
    /// A "program too complex" diagnostic: a resource bound, not a type error.
    ResourceLimit,
    /// Two types that do not agree, or a type that is not the kind a position
    /// needs.
    Mismatch,
    /// A type or record that would have to contain itself.
    Cycle,
    /// A record that lacks a field the other side needs; the error's subject
    /// is the field.
    MissingField,
    /// A list or group literal whose items are not all of one kind; the
    /// error's subject is the group.
    ItemClash,
}

/// The message for a type that is not the one a position needs.
pub fn mismatch_message(expected: &str, found: &str) -> String {
    format!("type mismatch: expected `{expected}`, found `{found}`")
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GoatError {
    pub span: Span,
    pub message: String,
    pub kind: ErrorKind,
    /// What a [`ErrorKind::MissingField`] or [`ErrorKind::ItemClash`] error is
    /// about.
    pub subject: Option<Box<str>>,
    /// Other places that explain the error, each with what it says there.
    pub labels: Vec<Label>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Label {
    pub span: Span,
    pub message: String,
}

impl GoatError {
    pub fn new(span: Span, message: impl Into<String>) -> GoatError {
        GoatError {
            span,
            message: message.into(),
            kind: ErrorKind::Other,
            subject: None,
            labels: Vec::new(),
        }
    }

    pub fn of_kind(self, kind: ErrorKind) -> GoatError {
        GoatError { kind, ..self }
    }

    pub fn about(self, kind: ErrorKind, subject: &str) -> GoatError {
        GoatError {
            kind,
            subject: Some(subject.into()),
            ..self
        }
    }

    /// A resource-limit diagnostic.
    pub fn too_complex(span: Span, message: impl Into<String>) -> GoatError {
        GoatError::new(span, message).of_kind(ErrorKind::ResourceLimit)
    }

    pub fn with_label(mut self, span: Span, message: impl Into<String>) -> GoatError {
        self.labels.push(Label {
            span,
            message: message.into(),
        });
        self
    }

    /// Blame the user's `site` for an error raised inside the prelude, so the
    /// user is pointed at their own code rather than at text they never wrote.
    pub fn at_call_site(self, site: Span) -> GoatError {
        if self.span.in_prelude() {
            GoatError { span: site, ..self }
        } else {
            self
        }
    }

    /// Render the error against the source it came from: `line:col: message`,
    /// then the offending line with a caret underline. `source` is the user's
    /// program and `prelude` the text it was checked against; an error still
    /// inside the prelude renders against that.
    pub fn render(&self, source: &str, prelude: &str) -> String {
        let mut out = snippet(source, prelude, self.span, &self.message);
        for label in &self.labels {
            out.push('\n');
            out.push_str(&snippet(
                source,
                prelude,
                label.span,
                &format!("note: {}", label.message),
            ));
        }
        out
    }
}

/// `line:col: message`, then the line with a caret underline under `span`.
fn snippet(source: &str, prelude: &str, span: Span, message: &str) -> String {
    let (source, origin) = if span.in_prelude() {
        (prelude, "in the prelude, ")
    } else {
        (source, "")
    };
    let (start, end) = clamp_range(source, span.start, span.end);
    let (line, col, line_text) = locate(source, start);
    let caret_pad = " ".repeat(col.saturating_sub(1));
    let to_line_end = line_text
        .chars()
        .skip(col - 1)
        .map(char::len_utf8)
        .sum::<usize>();
    let caret = "^".repeat((end - start).min(to_line_end).max(1));
    format!("{origin}{line}:{col}: {message}\n  {line_text}\n  {caret_pad}{caret}")
}

/// The error for a program that names the turtle's vocabulary and the
/// canvas's, which no one host knows: blamed on the first turtle name, with the
/// first canvas name as a label. Each list is the names in source order.
pub fn mixed_vocabularies(turtle: &[(String, Span)], canvas: &[(String, Span)]) -> GoatError {
    let list = |used: &[(String, Span)]| -> String {
        let mut seen: Vec<&str> = Vec::new();
        for (name, _) in used {
            if !seen.contains(&name.as_str()) {
                seen.push(name);
            }
        }
        seen.iter()
            .map(|name| format!("`{name}`"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let first = |used: &[(String, Span)]| used.first().map_or(Span::new(0, 0), |(_, span)| *span);
    GoatError::new(
        first(turtle),
        format!(
            "this program uses the turtle's {} and the canvas's {}, which no one host knows; \
             pass --turtle or --canvas to say which you mean",
            list(turtle),
            list(canvas)
        ),
    )
    .with_label(first(canvas), "the canvas's vocabulary starts here")
}

impl fmt::Display for GoatError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} (at byte {})", self.message, self.span.start)
    }
}

/// `start..end` made safe to slice `source` with: both ends inside it and on
/// character boundaries, and `end` no earlier than `start`. A span from the
/// compiler is already so; one read from a module's `goat.sites` section need
/// not be.
fn clamp_range(source: &str, start: usize, end: usize) -> (usize, usize) {
    let boundary = |at: usize| {
        (0..=at.min(source.len()))
            .rev()
            .find(|&i| source.is_char_boundary(i))
            .unwrap_or(0)
    };
    let start = boundary(start);
    (start, boundary(end).max(start))
}

/// Map a byte offset, already clamped into `source`, to a 1-based line and
/// column and the text of that line.
fn locate(source: &str, offset: usize) -> (usize, usize, &str) {
    let mut line_start = 0;
    let mut line_no = 1;
    for (i, b) in source.bytes().enumerate() {
        if i >= offset {
            break;
        }
        if b == b'\n' {
            line_no += 1;
            line_start = i + 1;
        }
    }
    let line_end = source[line_start..]
        .find('\n')
        .map(|n| line_start + n)
        .unwrap_or(source.len());
    let col = source[line_start..offset].chars().count() + 1;
    (line_no, col, &source[line_start..line_end])
}

#[cfg(test)]
mod tests {
    use super::*;

    const SOURCE: &str = "let x = 1\nprint(\"héllo\")";

    fn render(start: usize, end: usize) -> String {
        GoatError::new(Span::new(start, end), "boom").render(SOURCE, "")
    }

    #[test]
    fn a_compiler_span_renders_as_written() {
        assert_eq!(render(4, 5), "1:5: boom\n  let x = 1\n      ^");
    }

    #[test]
    fn forged_ranges_render_bounded_output() {
        for (start, end) in [
            (5, 2),
            (0, usize::MAX),
            (usize::MAX, usize::MAX),
            (SOURCE.len() + 10, 3),
            (0, 0),
            (17, 18),
            (10, 4_000_000_000),
        ] {
            let out = render(start, end);
            assert!(out.len() < 2 * SOURCE.len() + 40, "{start}..{end}: {out}");
        }
    }

    #[test]
    fn the_caret_stops_at_the_end_of_the_line() {
        assert_eq!(render(4, usize::MAX), "1:5: boom\n  let x = 1\n      ^^^^^");
    }

    #[test]
    fn clamping_lands_on_character_boundaries() {
        let mid_e_acute = SOURCE.find('é').unwrap() + 1;
        let (start, end) = clamp_range(SOURCE, mid_e_acute, mid_e_acute + 5);
        assert!(SOURCE.is_char_boundary(start) && SOURCE.is_char_boundary(end));
        assert_eq!(clamp_range(SOURCE, 7, 2), (7, 7));
        assert_eq!(
            clamp_range(SOURCE, usize::MAX, 0),
            (SOURCE.len(), SOURCE.len())
        );
    }
}
