//! Certified acceptance (ADR 0045): every accepted example is exported to a certificate and
//! verified by `goat_cert`, and the programs the calculus has no rule for are pinned by count.

use goat_checker::check;
use goat_checker::export::{Failure, certify};
use std::path::Path;

fn certified(source: &str) -> Result<(), Failure> {
    certify(&check(source).expect("the program is accepted"))
}

#[test]
fn programs_without_a_builtin_certify() {
    for source in [
        "1 + 2",
        "x = 1\nx + 1",
        "id = program(a) do a done\nid(1) + (if id(true) then 1 else 2 done)",
        "f = program(a, b) do a + b done\nf(1, 2.5)",
        "{x: 1, y: 2}.x",
        "p = {x: 1}\n{...p, x: 3}.x",
        "tag Maybe = Nothing | Just(_)\nmatch Just(1) do Just(v) then v Nothing then 0 done",
        "fact = program(n) do if n < 2 then 1 else n * fact(n - 1) done done\nfact(5)",
        "program() do 1 done()",
    ] {
        if let Err(failure) = certified(source) {
            panic!("{source:?} does not certify: {failure}");
        }
    }
}

#[test]
fn a_program_the_prelude_shows_needs_describe_and_has_no_rule() {
    let failure = certified("tag Color = Red | Green\nRed").unwrap_err();
    assert!(matches!(failure, Failure::Gap(_)), "{failure}");
}

#[test]
fn the_examples_certify_by_count() {
    let mut dir: Vec<_> =
        std::fs::read_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples"))
            .unwrap()
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|e| e == "goat"))
            .collect();
    dir.sort();
    let (mut accepted, mut ok, mut gap, mut other) = (0, 0, 0, 0);
    for path in dir {
        let source = std::fs::read_to_string(path).unwrap();
        let Ok(checked) = check(&source) else {
            continue;
        };
        accepted += 1;
        match certify(&checked) {
            Ok(()) => ok += 1,
            Err(Failure::Gap(_) | Failure::Recursive(_)) => gap += 1,
            Err(_) => other += 1,
        }
    }
    assert_eq!((accepted, ok, gap, other), PINNED_EXAMPLES);
}

/// accepted, certified, no rule or recursive type, and any other failure.
const PINNED_EXAMPLES: (usize, usize, usize, usize) = (36, 15, 21, 0);
