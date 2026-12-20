//! Inferring only the prelude a program reaches changes no result a program
//! checks to, and no diagnostic.

use goat_checker::hir;
use goat_checker::hir::walk::for_each_node;
use goat_checker::ty::Ty;
use goat_checker::{CheckOptions, Checked, GoatError, check, lower_prelude};
use goat_testkit::turtle::{self, PRELUDE};
use goat_unify::stats::Stats;

fn checked(source: &str, prune: bool, stats: &mut Stats) -> Result<Checked, Vec<GoatError>> {
    let lowered = lower_prelude(PRELUDE, &turtle::vocab()).unwrap();
    check(
        source,
        &CheckOptions {
            prelude: &lowered,
            prune,
        },
        stats,
    )
}

fn full(source: &str) -> Result<Checked, Vec<GoatError>> {
    checked(source, false, &mut Stats::default())
}

fn pruned(source: &str) -> Result<Checked, Vec<GoatError>> {
    checked(source, true, &mut Stats::default())
}

fn bound_names(checked: &Checked) -> Vec<String> {
    let mut names = Vec::new();
    for_each_node(&checked.root, &mut |e| {
        if let hir::ExprKind::Let { name, .. } = &e.kind {
            names.push(name.clone());
        }
    });
    names
}

/// `ty` with its type variables renumbered by first appearance: pruning
/// leaves fewer variables in play, so their ids shift.
fn canonical(ty: Option<&Ty>) -> Option<String> {
    let text = ty?.to_string();
    let mut out = String::new();
    let mut seen: Vec<String> = Vec::new();
    let mut rest = text.as_str();
    while let Some(at) = rest.find('t') {
        let (before, after) = rest.split_at(at);
        let digits: String = after[1..]
            .chars()
            .take_while(char::is_ascii_digit)
            .collect();
        let boundary = !before.ends_with(|c: char| (c.is_alphanumeric() && c != 'μ') || c == '_');
        out.push_str(before);
        if boundary && !digits.is_empty() {
            let at = seen.iter().position(|d| *d == digits).unwrap_or_else(|| {
                seen.push(digits.clone());
                seen.len() - 1
            });
            out.push_str(&format!("t{at}"));
            rest = &after[1 + digits.len()..];
        } else {
            out.push('t');
            rest = &after[1..];
        }
    }
    out.push_str(rest);
    Some(out)
}

fn assert_same_result(label: &str, source: &str) {
    match (full(source), pruned(source)) {
        (Ok(full), Ok(pruned)) => {
            assert_eq!(full.typed.warnings, pruned.typed.warnings, "{label}");
            assert_eq!(
                canonical(Some(&full.typed.root_ty)),
                canonical(Some(&pruned.typed.root_ty)),
                "{label}"
            );
            let mut compared = 0;
            for_each_node(&pruned.root, &mut |e| {
                if e.span.file == hir::FileId::User {
                    compared += 1;
                    assert_eq!(
                        canonical(full.typed.node_types.get(&e.id)),
                        canonical(pruned.typed.node_types.get(&e.id)),
                        "{label}: node at {:?}",
                        e.span
                    );
                }
            });
            assert!(compared > 0 || source.trim().is_empty(), "{label}");
        }
        (Err(full), Err(pruned)) => assert_eq!(full, pruned, "{label}"),
        (full, pruned) => panic!(
            "{label}: full {:?}, pruned {:?}",
            full.map(|_| ()),
            pruned.map(|_| ())
        ),
    }
}

#[test]
fn pruning_changes_nothing_a_program_checks_to() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples");
    let mut sources = Vec::new();
    for dir in [dir.clone(), dir.join("canvas")] {
        for entry in std::fs::read_dir(dir).expect("examples dir") {
            let path = entry.expect("entry").path();
            if path.extension().is_some_and(|ext| ext == "goat") {
                sources.push((
                    path.display().to_string(),
                    std::fs::read_to_string(&path).expect("example reads"),
                ));
            }
        }
    }
    assert!(sources.len() > 20, "found {} examples", sources.len());
    for (label, source) in sources {
        assert_same_result(&label, &source);
    }
}

#[test]
fn pruning_changes_no_diagnostic() {
    let cases = [
        ("unused tag", "Typo"),
        (
            "matched tag",
            "tag T = A | B\nmatch A do A then 1 B then 2 done",
        ),
        ("prelude tag", "Some(1)"),
        ("type error", "1 + \"a\""),
        ("type error through the prelude", "map(1, 2)"),
        ("unbound", "nope(1)"),
        ("shadowed prelude name", "dict = 5\ndict + 1"),
        (
            "shadowed prelude function",
            "map = program(x) do x done\nmap(2)",
        ),
        ("dict", "d = dict()\nd.set(1, 2).get(1)"),
    ];
    for (label, source) in cases {
        assert_same_result(label, source);
    }
}

#[test]
fn a_tag_only_unreached_prelude_code_matches_is_not_reported_unused() {
    let source = "Found(1)";
    let warnings = pruned(source).unwrap().typed.warnings;
    assert!(warnings.is_empty(), "{warnings:?}");
    assert_eq!(full(source).unwrap().typed.warnings, warnings);
}

#[test]
fn a_program_infers_only_the_prelude_it_reaches() {
    let hello = pruned("\"hello\"").unwrap();
    assert!(!bound_names(&hello).iter().any(|n| n == "dict"));
    let with_dict = pruned("dict()").unwrap();
    assert!(bound_names(&with_dict).iter().any(|n| n == "dict"));
    assert!(hello.typed.node_types.len() * 4 < full("\"hello\"").unwrap().typed.node_types.len());
}

#[test]
fn a_program_that_reaches_nothing_checks_faster_than_the_whole_prelude() {
    let work = |prune: bool| {
        let mut stats = Stats::classing_calls();
        checked("\"hello\"", prune, &mut stats).unwrap();
        turtle::unify_work_of(&stats)
    };
    let (whole, reached) = (work(false), work(true));
    assert!(
        !cfg!(debug_assertions) || whole > 0,
        "the unifier counted no work"
    );
    assert!(
        reached < whole || whole == 0,
        "pruned {reached}, whole {whole}"
    );
}
