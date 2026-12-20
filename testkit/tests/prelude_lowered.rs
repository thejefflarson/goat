//! A prelude lowered once and reused gives the same result as lowering it
//! afresh for every program.

use goat_checker::lower::lower_with_vocab;
use goat_checker::{CheckOptions, check, lower_prelude};
use goat_testkit::turtle::{PRELUDE, check_with_vocab, vocab};
use goat_unify::stats::Stats;

const PROGRAMS: &[&str] = &[
    "1 + 2",
    "{a: 1, b: 2}",
    "forward(10)\n1",
    "[1, 2, 3]",
    "1 + true",
    "this is not goat (",
    "x = y",
];

#[test]
fn checking_against_a_reused_prelude_matches_checking_afresh() {
    let lowered = lower_prelude(PRELUDE, &vocab()).expect("the prelude lowers");
    for source in PROGRAMS.iter().chain(PROGRAMS) {
        let reused = check(source, &CheckOptions::new(&lowered), &mut Stats::default());
        let fresh = check_with_vocab(PRELUDE, &vocab(), source);
        match (reused, fresh) {
            (Ok(a), Ok(b)) => {
                assert_eq!(a.typed.root_ty.to_string(), b.typed.root_ty.to_string());
                assert_eq!(a.typed.warnings, b.typed.warnings, "{source}");
                assert_eq!(format!("{:?}", a.root), format!("{:?}", b.root), "{source}");
            }
            (Err(a), Err(b)) => assert_eq!(a, b, "{source}"),
            _ => panic!("one checked and the other did not: {source}"),
        }
    }
}

#[test]
fn lowering_a_program_leaves_the_prelude_untouched() {
    let lowered = lower_prelude(PRELUDE, &vocab()).expect("the prelude lowers");
    let first = lowered.lower_user("x = 1\nx").expect("lowers");
    lowered.lower_user("tag Extra = Extra\n1").expect("lowers");
    let again = lowered.lower_user("x = 1\nx").expect("lowers");
    let fresh = lower_with_vocab(PRELUDE, &vocab(), "x = 1\nx").expect("lowers");
    assert_eq!(format!("{:?}", first.root), format!("{:?}", again.root));
    assert_eq!(format!("{:?}", first.root), format!("{:?}", fresh.root));
    assert_eq!(first.tag_ranks, fresh.tag_ranks);
    assert_eq!(first.errors, fresh.errors);
}

#[test]
fn a_prelude_that_does_not_parse_is_an_error_not_a_panic() {
    assert!(lower_prelude("this is not goat (", &vocab()).is_err());
}
