//! How much of the record traffic the checker sends through the verified plain unifier: the
//! equivalence corpus is checked and the record pairs `unify_plain` kept whole are counted
//! against those it handed to `Unifier::unify_row`. Run with `--no-capture` to see the numbers.

use goat_checker::check;
use goat_unify::stats::{self, Escape};
use std::path::{Path, PathBuf};

const ROOTS: [&str; 5] = [
    "examples",
    "prelude",
    "editor",
    "canvas/src",
    "checker/tests/equivalence",
];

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
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut files = Vec::new();
    for dir in ROOTS {
        walk(&root.join(dir), &mut files);
    }
    files.sort();
    files
}

#[test]
#[cfg(debug_assertions)]
fn the_corpus_reports_how_much_record_traffic_stays_plain() {
    for path in corpus() {
        let source = std::fs::read_to_string(&path).unwrap();
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(move || drop(check(&source)))
            .unwrap()
            .join()
            .unwrap();
    }
    let (rows, plain, escapes) = stats::snapshot();
    println!("record pairs: {rows}, kept plain: {plain}");
    for (why, count) in &escapes {
        println!("  escape {why:?}: {count}");
    }
    for (why, count) in escapes {
        if matches!(why, Escape::LabelsDiffer | Escape::ClosedAgainstEntry) {
            assert_eq!(
                count, 0,
                "{why:?} escapes: a closed row's missing label is raised plain"
            );
        }
        if matches!(why, Escape::Presence) {
            assert_eq!(
                count, 0,
                "{why:?} escapes: a kinded row variable grows for an entry of uncertain presence"
            );
        }
    }
    assert!(rows > 0);
}
