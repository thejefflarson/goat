//! The hosts a goat program can be written for: the `foreign` functions each
//! offers and the closed set of events, shapes and keys `update` and `draw`
//! speak in (ADR 0020).

pub mod canvas;
pub mod detect;
pub mod editor;
pub mod turtle;

use goat_checker::Vocab;

/// A host goat ships.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HostKind {
    /// The turtle the CLI and the web player implement.
    Turtle,
    /// The p5-style canvas.
    Canvas,
    /// A text editor: its events and style spans.
    Editor,
    /// A reader of color themes: its swatches.
    Theme,
}

/// What a host provides: the `foreign` functions a program may call, declared
/// in goat source ahead of the program, and its vocabulary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostInterface {
    prelude: String,
    vocab: Vocab,
}

impl HostInterface {
    /// The interface of the host goat ships as `kind`.
    pub fn of(kind: HostKind) -> Self {
        match kind {
            HostKind::Turtle => Self::with_stdlib(turtle::DECLARATIONS),
            HostKind::Canvas => Self::with_vocab(goat_checker::STDLIB, canvas::vocab()),
            HostKind::Editor => Self::with_vocab(goat_checker::STDLIB, editor::vocab()),
            HostKind::Theme => Self::with_vocab(goat_checker::STDLIB, editor::theme()),
        }
    }

    /// A host with the turtle's events, shapes and keys, whose complete prelude
    /// is `prelude`, standard library included or not.
    pub fn new(prelude: impl Into<String>) -> Self {
        Self::with_vocab(prelude, turtle::vocab())
    }

    /// A host with its own `vocab`, whose complete prelude is `prelude`
    /// followed by the decoders `vocab` carries.
    pub fn with_vocab(prelude: impl Into<String>, vocab: Vocab) -> Self {
        HostInterface {
            prelude: format!("{}\n{}", prelude.into(), vocab.prelude),
            vocab,
        }
    }

    /// A host that offers the standard library plus `declarations`, goat
    /// source made of `foreign` bindings.
    ///
    /// `declarations` must not shadow any name already defined in the standard
    /// library; debug builds assert this to catch mistakes early.
    pub fn with_stdlib(declarations: &str) -> Self {
        debug_assert!(
            !shadows_stdlib(declarations),
            "declarations shadow a stdlib name"
        );
        Self::new(format!("{}\n{declarations}", goat_checker::STDLIB))
    }

    pub fn prelude(&self) -> &str {
        &self.prelude
    }

    pub fn vocab(&self) -> &Vocab {
        &self.vocab
    }
}

/// True if any top-level binding name in `declarations` is already defined in
/// the standard library. Uses a lightweight line scan: the first identifier on
/// a non-comment, non-empty, non-keyword line is treated as the binding name.
fn shadows_stdlib(declarations: &str) -> bool {
    use std::collections::HashSet;
    // Keywords that open a construct but are not binding names.
    const KW: &[&str] = &[
        "tag", "if", "then", "else", "done", "do", "program", "foreign", "match",
    ];
    fn binding_names(src: &str) -> HashSet<&str> {
        src.lines()
            .filter_map(|line| {
                let t = line.trim_start();
                if t.starts_with("//") || t.is_empty() {
                    return None;
                }
                let name = t.split(|c: char| !c.is_alphanumeric() && c != '_').next()?;
                if name.is_empty() || KW.contains(&name) {
                    None
                } else {
                    Some(name)
                }
            })
            .collect()
    }
    let stdlib = binding_names(goat_checker::STDLIB);
    binding_names(declarations)
        .iter()
        .any(|n| stdlib.contains(n))
}
