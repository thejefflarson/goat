//! Spread programs in which one step settles a presence that another step still holds as
//! undecided. Each gets a verdict with spans, never a panic for binding a variable twice.

use goat_checker::GoatError;

use goat_testkit::turtle::check_with_prelude;

fn errors(source: &str) -> Vec<GoatError> {
    let errors = check_with_prelude("", source).err().unwrap_or_default();
    for error in &errors {
        assert!(
            error.span.start < error.span.end && error.span.end <= source.len(),
            "{:?} has no span inside the source",
            error.message
        );
    }
    errors
}

#[test]
fn a_clash_on_a_presence_an_applied_equation_settled_is_an_error() {
    let source = "f = program(u, w, q) do v0 = {...q, l: w}\n v1 = {...w, k: w}\n v2 = if true then q else u done\n v3 = {...v2, l: q}\n v4 = {...v0, k: true}\n v6 = {...v3, l: v4} done\nf";
    assert!(!errors(source).is_empty());
}

#[test]
fn an_entry_taken_absent_through_a_joined_presence_is_an_error() {
    let source = "f = program(u, w, q) do v0 = {...u, l: w}\n v1 = {...v0, k: w}\n {l, ...v2} = v0\n {k, ...v3} = u\n v4 = if true then v2 else u done\n {k, ...v5} = q\n v6 = if true then v0 else u done\n {f0: u, f1: w, f2: q, f3: v0, f4: v1, f5: v2, f6: v3, f7: v4, f8: v5, f9: v6} done\nf";
    assert!(!errors(source).is_empty());
}

#[test]
fn a_cycle_through_a_presence_settled_present_gets_a_verdict() {
    // The retired Rocq model of the checker accepted this with `q`'s `k` absent; the checker rejecting it is #958.
    let source = "f = program(u, w, q) do v0 = {...q, k: u}\n v1 = {...w, l: u}\n {l, ...v2} = u\n v3 = {...q, k: v1}\n {k, ...v4} = u\n {k, ...v5} = v0\n v6 = {...w, k: v0}\n {f0: u, f1: w, f2: q, f3: v0, f4: v1, f5: v2, f6: v3, f7: v4, f8: v5, f9: v6} done\nf";
    errors(source);
}

#[test]
fn spreads_that_settle_presences_out_of_order_type_check() {
    let source = "f = program(u, w, q) do v0 = {...w, k: q}\n v1 = {...w, k: u}\n v2 = {...q, l: u}\n v3 = {...u, k: 1}\n {f0: u, f1: w, f2: q, f3: v0, f4: v1, f5: v2, f6: v3} done\nf";
    assert!(errors(source).is_empty());
}
