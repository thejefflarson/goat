//! The checker's observable output over a fixed corpus must not move: every
//! diagnostic (message, span, labels) and every top-level type is compared with
//! `tests/equivalence.baseline`. A change to the substitution store or the
//! unifier (ADR 0044) that alters what a user sees fails here with a diff.
//!
//! The corpus is every `.goat` file under `examples/`, `prelude/`, `editor/` and
//! `goat/src/host/`, plus the rejected programs in `tests/equivalence/`.
//!
//! After an intended change, regenerate the baseline and review the diff:
//! `GOAT_BLESS=1 cargo nextest run -p goat_checker --test equivalence`.

use goat_checker::GoatError;
use goat_checker::hir::{Expr, ExprKind, FileId, Span};
use goat_testkit::turtle::check;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

const BASELINE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/equivalence.baseline");
const ROOTS: [&str; 5] = [
    "examples",
    "prelude",
    "editor",
    "goat/src/host",
    "checker/tests/equivalence",
];

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

fn corpus() -> Vec<PathBuf> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for entry in entries.map(|e| e.unwrap().path()) {
            if entry.is_dir() {
                walk(&entry, out);
            } else if entry.extension().is_some_and(|ext| ext == "goat") {
                out.push(entry);
            }
        }
    }
    let mut files = Vec::new();
    for root in ROOTS {
        walk(&workspace().join(root), &mut files);
    }
    files.sort();
    files
}

fn span(span: Span) -> String {
    let file = match span.file {
        FileId::User => "user",
        FileId::Prelude => "prelude",
    };
    format!("{file}:{}..{}", span.start, span.end)
}

fn diagnostic(label: &str, error: &GoatError) -> String {
    let mut line = format!(
        "{label} {} {:?}: {}",
        span(error.span),
        error.kind,
        error.message
    );
    for note in &error.labels {
        write!(line, "\n    note {}: {}", span(note.span), note.message).unwrap();
    }
    line
}

/// The program's own top-level bindings, outermost first.
fn top_level(root: &Expr) -> Vec<(&str, &Expr)> {
    let mut found = Vec::new();
    let mut at = root;
    while let ExprKind::Let {
        name, value, rest, ..
    } = &at.kind
    {
        if at.span.file == FileId::User {
            found.push((name.as_str(), &**value));
        }
        match rest {
            Some(rest) => at = rest,
            None => break,
        }
    }
    found
}

fn describe(source: &str) -> String {
    let mut out = String::new();
    match check(source) {
        Err(errors) => {
            for error in &errors {
                writeln!(out, "{}", diagnostic("error", error)).unwrap();
            }
        }
        Ok(checked) => {
            let typed = &checked.typed;
            for (name, value) in top_level(&checked.root) {
                if let Some(ty) = typed.node_types.get(&value.id) {
                    writeln!(out, "let {name}: {}", typed.show(ty)).unwrap();
                }
            }
            writeln!(out, "type {}", typed.show(&typed.root_ty)).unwrap();
            for warning in &typed.warnings {
                writeln!(out, "{}", diagnostic("warning", warning)).unwrap();
            }
        }
    }
    out
}

fn snapshot() -> String {
    let files = corpus();
    assert!(files.len() > 60, "corpus not found: {} files", files.len());
    let mut out = String::new();
    for path in files {
        let source = std::fs::read_to_string(&path).unwrap();
        let name = path
            .strip_prefix(workspace())
            .unwrap()
            .display()
            .to_string();
        let body = std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(move || describe(&source))
            .unwrap()
            .join()
            .unwrap();
        writeln!(out, "== {name}\n{body}").unwrap();
    }
    out
}

/// A line diff of `old` against `new`: `-` for baseline-only lines, `+` for new
/// ones, each change headed by the corpus file it falls in.
fn diff(old: &str, new: &str) -> String {
    let (a, b): (Vec<_>, Vec<_>) = (old.lines().collect(), new.lines().collect());
    let mut lcs = vec![vec![0u32; b.len() + 1]; a.len() + 1];
    for i in (0..a.len()).rev() {
        for j in (0..b.len()).rev() {
            lcs[i][j] = if a[i] == b[j] {
                lcs[i + 1][j + 1] + 1
            } else {
                lcs[i + 1][j].max(lcs[i][j + 1])
            };
        }
    }
    let (mut i, mut j) = (0, 0);
    let (mut out, mut header, mut shown) = (String::new(), "", "");
    while i < a.len() || j < b.len() {
        if i < a.len() && j < b.len() && a[i] == b[j] {
            if a[i].starts_with("== ") {
                header = a[i];
            }
            i += 1;
            j += 1;
            continue;
        }
        if header != shown {
            writeln!(out, "{header}").unwrap();
            shown = header;
        }
        if j == b.len() || (i < a.len() && lcs[i + 1][j] >= lcs[i][j + 1]) {
            writeln!(out, "-{}", a[i]).unwrap();
            i += 1;
        } else {
            writeln!(out, "+{}", b[j]).unwrap();
            j += 1;
        }
    }
    out
}

#[test]
fn diagnostics_and_types_match_the_baseline() {
    let actual = snapshot();
    if std::env::var_os("GOAT_BLESS").is_some() {
        std::fs::write(BASELINE, &actual).unwrap();
        return;
    }
    let expected = std::fs::read_to_string(BASELINE)
        .expect("tests/equivalence.baseline is missing; run with GOAT_BLESS=1 to create it");
    assert!(
        actual == expected,
        "the checker's output moved ('-' baseline, '+' now); if intended, rerun with GOAT_BLESS=1:\n{}",
        diff(&expected, &actual)
    );
}
