//! A tag value nested many levels deep, through each way one can hold another,
//! builds and prints the same on every backend.

use conformance::Runtime;
use conformance::run;

const DEPTH: usize = 30;

const LIST: (&str, &str) = ("A([", "])");
const RECORD: (&str, &str) = ("B([{v: ", "}])");
const BARE: (&str, &str) = ("E(", ")");

fn prints_what_was_written(runtime: Runtime, wraps: &[(&str, &str)]) {
    let value = wraps
        .iter()
        .cycle()
        .take(DEPTH)
        .fold("1".to_string(), |inner, (open, close)| {
            format!("{open}{inner}{close}")
        });
    let src = format!("tag P = A([_]) | B([{{v: _}}]) | E(_) print({value});");
    assert_eq!(run(runtime, &src), value);
}

fn a_tag_nested_through_lists_runs(runtime: Runtime) {
    prints_what_was_written(runtime, &[LIST]);
}

fn a_tag_nested_through_lists_of_records_runs(runtime: Runtime) {
    prints_what_was_written(runtime, &[RECORD]);
}

fn a_tag_nested_in_itself_runs(runtime: Runtime) {
    prints_what_was_written(runtime, &[BARE]);
}

fn a_tag_nested_through_all_three_runs(runtime: Runtime) {
    prints_what_was_written(runtime, &[LIST, BARE, RECORD]);
}

conformance::suite!(Wasmtime Wamr Native; a_tag_nested_through_lists_runs a_tag_nested_through_lists_of_records_runs a_tag_nested_in_itself_runs a_tag_nested_through_all_three_runs);
