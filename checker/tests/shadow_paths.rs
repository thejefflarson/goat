//! Certification shadowing sees every program that any checking path accepts.

use goat_checker::export::shadow_counts;
use goat_checker::{CheckOptions, check, lower_prelude};
use goat_testkit::turtle::{self, PRELUDE};
use goat_unify::stats::Stats;

fn shadowed() -> usize {
    let (certified, uncertified) = shadow_counts();
    certified + uncertified
}

fn sees_one_program(path: &str, run: impl FnOnce()) {
    let before = shadowed();
    run();
    assert_eq!(shadowed(), before + 1, "{path}");
}

// One test, so nothing else in the process reads the variable before it is set.
#[test]
fn every_entry_path_shows_its_accepted_programs_to_the_shadow() {
    // SAFETY: the only test in this binary, and it sets the variable before any check.
    unsafe { std::env::set_var("GOAT_CERT_SHADOW", "1") };
    let lowered = lower_prelude(PRELUDE, &turtle::vocab()).unwrap();

    sees_one_program("check, pruned", || {
        check("1 + 2", &CheckOptions::new(&lowered), &mut Stats::default()).unwrap();
    });
    sees_one_program("check, whole prelude", || {
        let options = CheckOptions {
            prelude: &lowered,
            prune: false,
        };
        check("1 + 2", &options, &mut Stats::default()).unwrap();
    });
    sees_one_program("check, a shown program checked twice", || {
        check(
            "{a: 1}",
            &CheckOptions::new(&lowered),
            &mut Stats::default(),
        )
        .unwrap();
    });
    sees_one_program("testkit, the turtle prelude", || {
        turtle::check("1 + 2").unwrap();
    });
    sees_one_program("testkit, another prelude", || {
        turtle::check_with_prelude("", "1 + 2").unwrap();
    });
    sees_one_program("testkit, a vocabulary", || {
        turtle::check_with_vocab("", &turtle::vocab(), "1 + 2").unwrap();
    });
    sees_one_program("host interface", || {
        turtle::interface().check("1 + 2").unwrap();
    });

    let before = shadowed();
    assert!(turtle::check("1 + true").is_err());
    assert_eq!(shadowed(), before, "a rejected program is not certified");
}
