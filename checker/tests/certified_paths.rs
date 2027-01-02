//! Every path that accepts a program certifies it once (ADR 0045).

use goat_checker::export::certifications;
use goat_checker::query::complete;
use goat_checker::{CheckOptions, check, lower_prelude};
use goat_testkit::turtle::{self, PRELUDE};
use goat_unify::stats::Stats;

fn certifies(times: usize, path: &str, run: impl FnOnce()) {
    let before = certifications();
    run();
    assert_eq!(certifications() - before, times, "{path}");
}

#[test]
fn every_entry_path_certifies_an_accepted_program_once() {
    let lowered = lower_prelude(PRELUDE, &turtle::vocab()).unwrap();

    certifies(1, "check, pruned", || {
        check("1 + 2", &CheckOptions::new(&lowered), &mut Stats::default()).unwrap();
    });
    certifies(1, "check, whole prelude", || {
        let options = CheckOptions {
            prelude: &lowered,
            prune: false,
        };
        check("1 + 2", &options, &mut Stats::default()).unwrap();
    });
    certifies(1, "check, a shown program checked twice", || {
        check(
            "{a: 1}",
            &CheckOptions::new(&lowered),
            &mut Stats::default(),
        )
        .unwrap();
    });
    certifies(1, "testkit, the turtle prelude", || {
        turtle::check("1 + 2").unwrap();
    });
    certifies(1, "testkit, another prelude", || {
        turtle::check_with_prelude("", "1 + 2").unwrap();
    });
    certifies(1, "testkit, a vocabulary", || {
        turtle::check_with_vocab("", &turtle::vocab(), "1 + 2").unwrap();
    });
    certifies(1, "host interface", || {
        turtle::interface().check("1 + 2").unwrap();
    });
}

#[test]
fn a_rejected_program_is_not_certified() {
    certifies(0, "a rejected program", || {
        assert!(turtle::check("1 + true").is_err());
    });
}

#[test]
fn completion_does_not_certify() {
    let lowered = lower_prelude(PRELUDE, &turtle::vocab()).unwrap();
    for source in ["x = {a: 1}\nx.", "x = 1\nx"] {
        certifies(0, source, || {
            complete(PRELUDE, &lowered, source, source.len()).expect("something completes");
        });
    }
}
