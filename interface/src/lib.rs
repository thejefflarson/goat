//! The hosts a goat program can be written for: the `foreign` functions each
//! offers and the closed set of events, shapes and keys `update` and `draw`
//! speak in (ADR 0020).

pub mod board;
pub mod canvas;
pub mod detect;
pub mod editor;
pub mod turtle;

use goat_checker::board::{BoardFunction, refuse_missing};
use goat_checker::lower::PreludeLowered;
use goat_checker::{Checked, GoatError, Vocab};
use std::sync::{Arc, OnceLock};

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
    /// A text editor whose program owns the document (ADR 0047).
    Document,
    /// A microcontroller: the events of its interrupt queue (ADR 0052).
    Board,
}

/// What a host provides: the `foreign` functions a program may call, declared
/// in goat source ahead of the program, and its vocabulary.
#[derive(Clone)]
pub struct HostInterface {
    prelude: String,
    vocab: Vocab,
    /// When set, the only `foreign` functions a program may name.
    board: Option<Arc<[BoardFunction]>>,
    /// The prelude lowered on first use and shared by every clone.
    lowered: Arc<OnceLock<Result<PreludeLowered, Vec<GoatError>>>>,
}

impl std::fmt::Debug for HostInterface {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("HostInterface")
            .field("prelude", &self.prelude)
            .field("vocab", &self.vocab)
            .finish_non_exhaustive()
    }
}

impl PartialEq for HostInterface {
    fn eq(&self, other: &Self) -> bool {
        self.prelude == other.prelude && self.vocab == other.vocab && self.board == other.board
    }
}

impl Eq for HostInterface {}

impl HostInterface {
    /// The interface of the host goat ships as `kind`.
    pub fn of(kind: HostKind) -> Self {
        match kind {
            HostKind::Turtle => Self::with_stdlib(turtle::DECLARATIONS),
            HostKind::Canvas => Self::with_vocab(goat_checker::STDLIB, canvas::vocab()),
            HostKind::Editor => Self::with_vocab(goat_checker::STDLIB, editor::vocab()),
            HostKind::Theme => Self::with_vocab(goat_checker::STDLIB, editor::theme()),
            HostKind::Document => Self::with_vocab(goat_checker::STDLIB, editor::document()),
            // The turtle's functions are declared so that naming one is refused
            // by name on a board (`Self::providing`), and builds without one.
            HostKind::Board => Self::with_vocab(
                format!("{}\n{}", goat_checker::STDLIB, turtle::DECLARATIONS),
                board::vocab(),
            ),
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
            board: None,
            lowered: Arc::default(),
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

    /// This host on a board that provides `functions` and no other `foreign`
    /// one: a program that names another is refused.
    pub fn providing(mut self, functions: impl Into<Arc<[BoardFunction]>>) -> Self {
        self.board = Some(functions.into());
        self
    }

    pub fn prelude(&self) -> &str {
        &self.prelude
    }

    pub fn vocab(&self) -> &Vocab {
        &self.vocab
    }

    /// Check `source` under this host's prelude and vocabulary, lowering the
    /// prelude on the first call only.
    pub fn check(&self, source: &str) -> Result<Checked, Vec<GoatError>> {
        let checked = goat_checker::check(
            source,
            &goat_checker::CheckOptions::new(self.lowered()?),
            &mut Default::default(),
        )?;
        if let Some(functions) = &self.board {
            refuse_missing(&checked, functions)?;
        }
        Ok(checked)
    }

    /// The prelude lowered against the vocabulary, on the first call only.
    pub fn lowered(&self) -> Result<&PreludeLowered, Vec<GoatError>> {
        self.lowered
            .get_or_init(|| goat_checker::lower_prelude(&self.prelude, &self.vocab))
            .as_ref()
            .map_err(Clone::clone)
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
