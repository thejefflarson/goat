//! A block that unpacks more often than it could nest runs as a short one does.

use conformance::{Runtime, run};

/// More than the 256 levels an expression may nest.
const COUNT: usize = 300;

fn a_long_run_of_unpackings_runs(runtime: Runtime) {
    let unpackings =
        "[a, b, ...more] = xs;\n[c, ...rest] = xs;\n{v} = {v: a + b + c};\nx = x + v\n";
    let source = format!(
        "f = program(xs) do\nx = 0\n{}print(x);\nprint(rest)\ndone\nf([1, 2, 3])",
        unpackings.repeat(COUNT)
    );
    assert_eq!(run(runtime, &source), format!("{}\n[2, 3]", COUNT * 4));
}

fn a_short_list_stops_a_long_run_where_it_is_unpacked(runtime: Runtime) {
    let source = format!(
        "f = program(xs, ys) do\n{}[c, d] = ys;\nprint(c)\ndone\nf([1, 2], [3])",
        "[a, b] = xs;\n".repeat(COUNT)
    );
    assert_eq!(
        conformance::trap_text(runtime, &source),
        "trap: this list has 1 item but the pattern takes 2"
    );
}

conformance::suite!(Wasmtime Wamr Native; a_long_run_of_unpackings_runs a_short_list_stops_a_long_run_where_it_is_unpacked);
