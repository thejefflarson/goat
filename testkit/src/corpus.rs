//! The sources the corpus tests read: every `.goat` file in the repo, and the
//! text of the string literals in its Rust sources, which holds the goat
//! programs the tests quote.

use crate::turtle;
use goat_checker::{Checked, ErrorKind, GoatError};
use goat_interface::{HostInterface, HostKind};
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::LazyLock;

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

pub fn files_with(extension: &str) -> Vec<PathBuf> {
    fn walk(dir: &Path, extension: &str, out: &mut Vec<PathBuf>) {
        let Ok(entries) = fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            let name = entry.file_name();
            if path.is_dir() {
                let skip = name.to_str().is_some_and(|n| {
                    n.starts_with('.')
                        || matches!(n, "target" | "node_modules" | "proofs" | "papers")
                });
                if !skip {
                    walk(&path, extension, out);
                }
            } else if path.extension().is_some_and(|e| e == extension) {
                out.push(path);
            }
        }
    }
    let mut out = Vec::new();
    walk(&repo(), extension, &mut out);
    out.sort();
    out
}

pub fn goat_programs() -> Vec<String> {
    files_with("goat")
        .iter()
        .map(|p| fs::read_to_string(p).expect("readable"))
        .collect()
}

/// The text of every string literal in some Rust source: ordinary and raw,
/// escapes resolved. A rough scan is enough, since a stray fragment is one more
/// input the parser must handle.
pub fn string_literals(rust: &str) -> Vec<String> {
    let chars: Vec<char> = rust.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        match chars[i] {
            '/' if chars.get(i + 1) == Some(&'/') => {
                while i < chars.len() && chars[i] != '\n' {
                    i += 1;
                }
            }
            '\'' if chars.get(i + 2) == Some(&'\'') => i += 3,
            '\'' if chars.get(i + 1) == Some(&'\\') && chars.get(i + 3) == Some(&'\'') => i += 4,
            'r' if matches!(chars.get(i + 1), Some('"' | '#'))
                && (i == 0 || !chars[i - 1].is_alphanumeric()) =>
            {
                let hashes = chars[i + 1..].iter().take_while(|&&c| c == '#').count();
                if chars.get(i + 1 + hashes) != Some(&'"') {
                    i += 1;
                    continue;
                }
                let start = i + 2 + hashes;
                let close: Vec<char> = std::iter::once('"')
                    .chain(std::iter::repeat_n('#', hashes))
                    .collect();
                let Some(len) = chars[start..].windows(close.len()).position(|w| w == close) else {
                    break;
                };
                out.push(chars[start..start + len].iter().collect());
                i = start + len + close.len();
            }
            '"' => {
                let mut text = String::new();
                i += 1;
                while i < chars.len() && chars[i] != '"' {
                    if chars[i] != '\\' {
                        text.push(chars[i]);
                        i += 1;
                        continue;
                    }
                    i += 1;
                    match chars.get(i) {
                        Some('n') => text.push('\n'),
                        Some('t') => text.push('\t'),
                        Some('r') => text.push('\r'),
                        Some('0') => text.push('\0'),
                        Some('\n') => {
                            while chars.get(i + 1).is_some_and(|c| c.is_whitespace()) {
                                i += 1;
                            }
                        }
                        Some(&c) => text.push(c),
                        None => {}
                    }
                    i += 1;
                }
                out.push(text);
                i += 1;
            }
            _ => i += 1,
        }
    }
    out
}

/// The text of each `const NAME: &str` of a Rust source.
fn string_constants(rust: &str) -> HashMap<&str, String> {
    rust.split("const ")
        .skip(1)
        .filter_map(|declaration| {
            let (name, value) = declaration.split_once(": &str =")?;
            let value = value.trim_start();
            if !value.starts_with(['"', 'r']) {
                return None;
            }
            Some((name, string_literals(value).into_iter().next()?))
        })
        .collect()
}

/// `literal` as `format!` writes it when each `{NAME}` it holds names a constant.
fn formatted(literal: &str, constants: &HashMap<&str, String>) -> String {
    let mut out = String::new();
    let mut rest = literal;
    while let Some(at) = rest.find(['{', '}']) {
        out.push_str(&rest[..at]);
        let brace = &rest[at..at + 1];
        rest = &rest[at + 1..];
        if let Some(after) = rest.strip_prefix(brace) {
            rest = after;
        } else if brace == "{"
            && let Some((name, after)) = rest.split_once('}')
            && let Some(value) = constants.get(name)
        {
            out.push_str(value);
            rest = after;
            continue;
        }
        out.push_str(brace);
    }
    out + rest
}

/// The programs a Rust source quotes: its string literals, and those `format!` builds out of
/// its string constants.
pub fn quoted_programs(rust: &str) -> Vec<String> {
    let constants = string_constants(rust);
    let mut programs = Vec::new();
    for literal in string_literals(rust) {
        let built = formatted(&literal, &constants);
        if built != literal {
            programs.push(built);
        }
        programs.push(literal);
    }
    programs
}

/// The programs of the test directories outside `checker/` and `parser/`, whose sources the
/// corpus reads whole.
pub fn other_test_programs() -> Vec<String> {
    let tests = |extension| {
        files_with(extension).into_iter().filter(|path| {
            let path = path.strip_prefix(repo()).expect("a file of the repo");
            !path.starts_with("checker")
                && !path.starts_with("parser")
                && (path.starts_with("conformance")
                    || path.components().any(|part| part.as_os_str() == "tests"))
        })
    };
    let read = |path: PathBuf| fs::read_to_string(path).expect("readable");
    tests("goat")
        .map(read)
        .chain(tests("rs").flat_map(|path| quoted_programs(&read(path))))
        .collect()
}

/// `source` as the first of the hosts that accepts it checks it, the turtle first: `None` when
/// every host rejects it, and the refusal when a host would accept it but for a bug in goat.
pub fn check_under_a_host(source: &str) -> Option<Result<Checked, GoatError>> {
    static OTHERS: LazyLock<[HostInterface; 4]> = LazyLock::new(|| {
        [
            HostKind::Canvas,
            HostKind::Editor,
            HostKind::Theme,
            HostKind::Document,
        ]
        .map(HostInterface::of)
    });
    let verdict = |checked: Result<Checked, Vec<GoatError>>| match checked {
        Ok(checked) => Some(Ok(checked)),
        Err(errors) => errors
            .into_iter()
            .find(|e| e.kind == ErrorKind::GoatBug)
            .map(Err),
    };
    verdict(turtle::check(source))
        .or_else(|| OTHERS.iter().find_map(|host| verdict(host.check(source))))
}

pub fn rust_sources() -> Vec<String> {
    files_with("rs")
        .iter()
        .map(|p| fs::read_to_string(p).expect("readable"))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_program_formatted_from_a_constant_is_quoted_as_it_runs() {
        let rust = r##"const F: &str = "f = program(x) do {v: x} done\n";
            fn t() { run(&format!("{F}print({{a: f(1)}})")); }"##;
        let built = "f = program(x) do {v: x} done\nprint({a: f(1)})";
        assert!(quoted_programs(rust).iter().any(|p| p == built));
    }
}
