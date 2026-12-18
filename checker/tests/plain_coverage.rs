//! How much of the record traffic the checker sends through the verified plain unifier: the
//! equivalence corpus is checked and the record pairs `unify_plain` kept whole are counted
//! against those it handed to `Unifier::unify_row`. Run with `--no-capture` to see the numbers.

use goat_checker::check_with_stats;
use goat_testkit::turtle;
use goat_unify::stats::{CallClass, Escape, Stats};
use std::path::{Path, PathBuf};

const ROOTS: [&str; 5] = [
    "examples",
    "prelude",
    "editor",
    "interface/src",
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
    let mut stats = Stats::classing_calls();
    let mut programs = 0;
    let mut reaching_maybe = Vec::new();
    for path in corpus() {
        let before = stats.calls(CallClass::Maybe);
        let source = std::fs::read_to_string(&path).unwrap();
        stats = std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(move || {
                let mut stats = stats;
                drop(check_with_stats(
                    turtle::PRELUDE,
                    &turtle::vocab(),
                    &source,
                    &mut stats,
                ));
                stats
            })
            .unwrap()
            .join()
            .unwrap();
        programs += 1;
        if stats.calls(CallClass::Maybe) > before {
            reaching_maybe.push(path);
        }
    }
    let ((rows, plain), escapes) = (stats.rows(), stats.escapes());
    println!("record pairs: {rows}, kept plain: {plain}");
    let (covered, maybe) = (
        stats.calls(CallClass::Covered),
        stats.calls(CallClass::Maybe),
    );
    println!(
        "top-level unify calls: {covered} in mg_arm; outside it, {maybe} with an entry of \
         uncertain presence, {} with a recursive type, {} too large to read",
        stats.calls(CallClass::Rec),
        stats.calls(CallClass::Large)
    );
    println!(
        "programs: {programs}, of which {} make a call outside mg_arm with an entry of uncertain \
         presence",
        reaching_maybe.len()
    );
    for path in &reaching_maybe {
        println!("  {}", path.display());
    }
    assert!(covered > 0 && maybe > 0);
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
