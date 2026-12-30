//! A program file and the host it is written for, as every subcommand that compiles one sees it.

use crate::board_build::BoardTarget;
use goat::hosts::detect::detect;
use goat::{Compiled, GoatError, HostInterface, HostKind, Target};
use goat_checker::Checked;
use std::fs;

pub struct Program<'a> {
    pub file: &'a str,
    pub source: String,
    pub host: HostKind,
    /// The board `--board` names, which limits the `foreign` functions.
    pub board: Option<BoardTarget>,
}

impl<'a> Program<'a> {
    /// Reads `file` for the host `--turtle` or `--canvas` in `flags` names, else the one its
    /// names say.
    pub fn read(file: &'a str, flags: &[String]) -> Result<Self, String> {
        let source = read(file)?;
        let has = |flag: &str| flags.iter().any(|a| a == flag);
        let host = match (has("--turtle"), has("--canvas")) {
            (true, true) => return Err("--turtle and --canvas conflict: pick one".to_string()),
            (true, false) => HostKind::Turtle,
            (false, true) => HostKind::Canvas,
            (false, false) => match detect(&source).host() {
                Ok(host) => host.into(),
                Err(error) => {
                    let turtle = HostInterface::of(HostKind::Turtle);
                    return Err(render_errors(file, &source, turtle.prelude(), &[error]));
                }
            },
        };
        Ok(Program {
            file,
            source,
            host,
            board: None,
        })
    }

    /// Reads `file` for a board's vocabulary; with a `board`, for its functions too.
    pub fn for_board(file: &'a str, board: Option<BoardTarget>) -> Result<Self, String> {
        Ok(Program {
            file,
            source: read(file)?,
            host: HostKind::Board,
            board,
        })
    }

    /// Compiles for a board, which offers its own vocabulary and no other.
    pub fn compile_for_board(
        file: &'a str,
        flags: &[String],
        board: Option<BoardTarget>,
        target: Target,
    ) -> Result<Compiled, String> {
        Program::for_board(file, board)?
            .compile(target)
            .map_err(|errors| match Program::read(file, flags) {
                Ok(program) if program.host == HostKind::Canvas => format!(
                    "{file} is a canvas program, and canvas programs can't be built for a board yet"
                ),
                _ => errors,
            })
    }

    /// Type-checks the program and prints its warnings.
    pub fn check(&self) -> Result<Checked, String> {
        let checked = self
            .interface()
            .check(&self.source)
            .map_err(|errors| self.render(&errors))?;
        self.warn(&checked.typed.warnings);
        Ok(checked)
    }

    /// Compiles the program for `target` and prints its warnings.
    pub fn compile(&self, target: Target) -> Result<Compiled, String> {
        let compiled = goat::compile(&self.source, target, &self.interface())
            .map_err(|errors| self.render(&errors))?;
        self.warn(&compiled.warnings);
        Ok(compiled)
    }

    fn interface(&self) -> HostInterface {
        let host = HostInterface::of(self.host);
        match &self.board {
            Some(board) => host.providing(board.functions()),
            None => host,
        }
    }

    pub fn render(&self, errors: &[GoatError]) -> String {
        let host = HostInterface::of(self.host);
        render_errors(self.file, &self.source, host.prelude(), errors)
    }

    fn warn(&self, warnings: &[GoatError]) {
        let host = HostInterface::of(self.host);
        for warning in warnings {
            let rendered = warning.render(&self.source, host.prelude());
            eprintln!("warning in {}: {rendered}", self.file);
        }
    }
}

pub fn read(file: &str) -> Result<String, String> {
    fs::read_to_string(file).map_err(|e| format!("cannot read {file}: {e}"))
}

fn render_errors(file: &str, source: &str, prelude: &str, errors: &[GoatError]) -> String {
    let rendered: Vec<String> = errors.iter().map(|e| e.render(source, prelude)).collect();
    format!(
        "{} error(s) in {file}:\n{}",
        errors.len(),
        rendered.join("\n")
    )
}
