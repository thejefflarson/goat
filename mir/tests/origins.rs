//! A backend blames a function it cannot emit on the literal that wrote it.

use goat_mir::*;
use goat_testkit::turtle::check_with_prelude;

#[test]
fn a_borrowing_version_keeps_its_functions_origin() {
    let src = "name = program(r) do r.n done \
               apply = program(f) do f({n: \"b\"}) done \
               kept = {n: \"a\"} one = name(kept); two = apply(name); \
               kept.n";
    let checked = check_with_prelude("", src).expect("checks");
    let program = mono(&checked).expect("lowers");
    let named: Vec<_> = program
        .origins
        .values()
        .filter(|&&(start, end)| {
            src.get(start..end)
                .is_some_and(|s| s.starts_with("program(r)"))
        })
        .collect();
    assert_eq!(named.len(), 2, "the function and its borrowing version");
}
