//! A tag's payload at 0, 1 and several values: the checker accepts each and the
//! certificate export reads each into the same slots.

use goat_checker::export::certify;
use goat_testkit::turtle::check;

const PROGRAMS: [&str; 3] = [
    "tag T = Bare | One(Number) | Two(Number, Number) | Three(Number, Number, Number)\n\
     match Three(1, 2, 3) do Bare then 0 One(a) then a Two(a, b) then a + b Three(a, b, c) then a + b + c done",
    "tag T = Wrap({x: Number, y: Number})\n\
     match Wrap({x: 3, y: 4}) do Wrap(p) then p.x + p.y done",
    "tag Chain = Stop | More(Number, Chain)\n\
     match More(1, More(2, Stop)) do Stop then 0 More(n, rest) then n done",
];

#[test]
fn payloads_of_every_arity_check_and_certify() {
    for source in PROGRAMS {
        let checked = check(source).unwrap_or_else(|e| panic!("{source:?} is rejected: {e:?}"));
        if let Err(failure) = certify(&checked) {
            panic!("{source:?} does not certify: {failure}");
        }
    }
}

#[test]
fn rebuilding_a_multi_value_tag_from_its_whole_payload_checks_but_does_not_certify() {
    let source = "tag T = Pair(Number, Number)\n\
                  match (match Pair(4, 2) do Pair(p) then Pair(p) done) do Pair(a, b) then a * 10 + b done";
    let checked = check(source).expect("the program is accepted");
    let failure = certify(&checked).expect_err("the calculus has no rule for it");
    assert_eq!(
        failure.to_string(),
        "no rule: a tag with an unwritable payload"
    );
}

#[test]
fn no_source_record_can_be_labelled_positionally() {
    assert!(check("tag T = Wrap({0: Number})\n1").is_err());
    assert!(check("p = {0: 1}\n1").is_err());
}
