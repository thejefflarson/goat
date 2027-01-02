//! Checking work grows linearly with the number of statements in a block, so a
//! generated program of many thousands of them cannot hang the checker.
//!
//! Growth is measured in unifier work (top-level unifications plus the record pairs they
//! unified), which does not depend on machine load; wall-clock ratios failed under parallel
//! tests. Two shapes do their work outside those counts (generalizing against the environment
//! index, and failing on depth), so they assert a budget of unifier steps instead
//! ([`goat_unify::stats::Stats::steps`], which counts index lookups too).

use goat_testkit::turtle::{PRELUDE, check_with_stats, unify_work_of};
use goat_unify::stats::Stats;

const SMALL: usize = 2_000;
const LARGE: usize = 8_000;

/// Unifier steps one binding may cost in `many_bindings_that_share_one_variable`, which the work
/// count cannot see. Measured at 7.0; a pass over the environment per binding takes thousands.
const SHARED_STEPS_PER_BINDING: u64 = 8;

/// The same for `bindings_that_keep_failing`, where each binding's depth walk visits a type nested
/// up to the depth limit. Measured at 654.85 for 1,000 and 2,000 bindings alike; a walk that
/// revisits earlier bindings grows it with the count.
const FAILING_STEPS_PER_BINDING: u64 = 655;

/// The same for `many_functions_that_divide_a_whole_number`, over both runs of inference. Measured
/// at 43.08; an operand or a numeral that waits past its function costs a step per later binding.
const DIVIDING_STEPS_PER_BINDING: u64 = 44;

/// Unifier steps one function may cost in `many_functions_that_pass_a_whole_number_to_a_float`,
/// over both runs.
const PASSING_STEPS_PER_BINDING: u64 = 46;

struct Run {
    work: u64,
    steps: u64,
    result: Result<(), usize>,
}

/// Check `source` on a stack big enough for the parser's nesting.
fn run(source: String) -> Run {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || {
            let mut stats = Stats::classing_calls();
            let checked = check_with_stats(PRELUDE, &source, &mut stats);
            let (work, steps) = (unify_work_of(&stats), stats.steps());
            let result = checked.map(|_| ()).map_err(|errors| errors.len());
            Run {
                work,
                steps,
                result,
            }
        })
        .unwrap()
        .join()
        .unwrap()
}

fn repeated(count: usize, statement: impl Fn(usize) -> String) -> String {
    (0..count).map(statement).collect::<Vec<_>>().join("\n")
}

/// Quadratic growth would multiply the work by `(LARGE / SMALL)^2 = 16`; linear growth by 4
/// plus the fixed work of the prelude, which only lowers the ratio. The bound sits between.
fn assert_work_grows_linearly(small: &Run, large: &Run) {
    if cfg!(debug_assertions) {
        assert!(small.work > 0, "the unifier counted no work");
        assert!(
            large.work <= small.work * 5,
            "{} unifications for the small run, {} for the large",
            small.work,
            large.work
        );
    }
}

fn assert_steps_within_budget(run: &Run, bindings: usize, per_binding: u64) {
    if cfg!(debug_assertions) {
        assert!(run.steps > 0, "the unifier counted no steps");
        let budget = per_binding * bindings as u64;
        assert!(
            run.steps <= budget,
            "{} unifier steps for {bindings} bindings, more than the budget of {budget}",
            run.steps
        );
    }
}

fn assert_scales_linearly(shape: impl Fn(usize) -> String, one_error_per_statement: bool) {
    let expected = |n| {
        if one_error_per_statement {
            Err(n)
        } else {
            Ok(())
        }
    };
    let small = run(shape(SMALL));
    assert_eq!(small.result, expected(SMALL));
    let large = run(shape(LARGE));
    assert_eq!(large.result, expected(LARGE));
    assert_work_grows_linearly(&small, &large);
}

#[test]
fn a_chain_of_bindings_scales_linearly() {
    assert_scales_linearly(
        |n| {
            let chain = repeated(n, |i| format!("a{} = a{i} + 1", i + 1));
            format!("a0 = 0\n{chain}\na{n}")
        },
        false,
    );
}

#[test]
fn a_run_of_statements_scales_linearly() {
    assert_scales_linearly(|n| format!("{}1", "print(1); ".repeat(n)), false);
}

#[test]
fn a_run_of_functions_scales_linearly() {
    assert_scales_linearly(
        |n| {
            format!(
                "{}\n1",
                repeated(n, |i| format!("f{i} = program(x) do x + 1 done"))
            )
        },
        false,
    );
}

#[test]
fn far_away_names_resolve_in_constant_time() {
    assert_scales_linearly(
        |n| {
            let uses = repeated(n, |i| format!("a{i} = r.x\nprint(a{i});"));
            format!("r = {{x: 1}}\n{uses}\n1")
        },
        false,
    );
}

/// Each binding wraps the one before it, so its type nests one level deeper
/// until it passes the depth limit and the binding fails; the next binding then
/// nests again from nothing. Every binding stays open (its literals are still
/// undecided), which made generalizing each one rescan every binding before it.
fn nested_bindings(count: usize) -> String {
    let chain = repeated(count, |i| format!("a{} = {{w: a{i}, v: {i}}}", i + 1));
    format!("a0 = 0\n{chain}\n1")
}

#[test]
fn bindings_that_keep_failing_scale_linearly() {
    let run = run(nested_bindings(SMALL));
    assert!(matches!(run.result, Err(n) if n > 0));
    assert_steps_within_budget(&run, SMALL, FAILING_STEPS_PER_BINDING);
}

#[test]
fn every_error_of_a_run_of_failing_bindings_is_spanned() {
    let source = nested_bindings(1_000);
    let errors = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn({
            let source = source.clone();
            move || goat_testkit::turtle::check(&source).err().expect("errors")
        })
        .unwrap()
        .join()
        .unwrap();
    assert!(!errors.is_empty());
    for error in &errors {
        assert!(error.span.start < error.span.end && error.span.end <= source.len());
        assert!(error.message.starts_with("program too complex"));
    }
}

#[test]
fn a_run_of_erroring_field_reads_scales_linearly() {
    assert_scales_linearly(|n| format!("r = {{x: 1}}\n{}1", "r.y; ".repeat(n)), true);
}

/// `count` functions that each call the next, the last calling the first: one
/// group the checker generalizes after all of them are inferred.
fn cyclic_functions(count: usize) -> String {
    let functions = repeated(count, |i| {
        format!("f{i} = program(x) do f{}(x) done", (i + 1) % count)
    });
    format!("{functions}\nf0(true)")
}

/// A group in which each function mentions three others, spread across it.
fn dense_group(count: usize) -> String {
    let functions = repeated(count, |i| {
        let [a, b, c] = [1, 7, 13].map(|step| (i + step) % count);
        format!(
            "f{i} = program(x) do if true then f{a}(x) else if true then f{b}(x) else f{c}(x) done done done"
        )
    });
    format!("{functions}\nf0(true)")
}

#[test]
fn a_cyclic_group_scales_linearly() {
    assert_scales_linearly(cyclic_functions, false);
}

#[test]
fn a_dense_group_scales_linearly() {
    assert_scales_linearly(dense_group, false);
}

#[test]
fn a_group_of_two_thousand_functions_checks_quickly() {
    for source in [cyclic_functions(SMALL), dense_group(SMALL)] {
        let run = run(source);
        assert_eq!(run.result, Ok(()));
        let budget = 10 * SMALL as u64;
        assert!(
            run.work <= budget,
            "{} unifications, over {budget}",
            run.work
        );
    }
}

#[test]
fn a_chain_of_sums_ending_in_a_record_scales_linearly() {
    assert_scales_linearly(
        |n| {
            let sums = repeated(n, |i| format!("a{} = a{i} + a{i}", i + 1));
            format!("a0 = 1\n{sums}\n{{x: a{n}}}")
        },
        false,
    );
}

/// Each `{v: x}` is an open, non-lone symbol mentioning the parameter's variable, so the
/// environment index lists all of them under that one variable (checked at 1,500+ users).
#[test]
fn many_bindings_that_share_one_variable_scale_linearly() {
    let bindings = repeated(LARGE, |i| format!("  a{i} = {{v: x}}"));
    let run = run(format!("f = fn(x) do\n{bindings}\n  x\ndone\nf(1)"));
    assert_eq!(run.result, Ok(()));
    assert_steps_within_budget(&run, LARGE, SHARED_STEPS_PER_BINDING);
}

/// Each function spreads onto its parameter, so each `let` that generalizes frees a held
/// equation and sets a checkpoint of the unifier's state first.
#[test]
fn many_functions_that_spread_onto_a_parameter_scale_linearly() {
    assert_scales_linearly(
        |n| {
            let functions = repeated(n, |i| format!("f{i} = fn(r) do {{...r, a: {i}}} done"));
            format!("{functions}\nf0({{a: 1}})")
        },
        false,
    );
}

/// Each function's operand waits for a later statement to make it an `Int`, so the program is
/// inferred twice, and every numeral and operand of the functions before it must stop waiting.
#[test]
fn many_functions_that_divide_a_whole_number_scale_linearly() {
    let shape = |n| {
        let functions = repeated(n, |i| {
            format!("f{i} = fn(x, y) do b = x / 2 + x / (y + 1)\n byte_at(\"a\", x) + b done")
        });
        format!("{functions}\nf0(0, 1)")
    };
    assert_scales_linearly(shape, false);
    let run = run(shape(LARGE));
    assert_steps_within_budget(&run, LARGE, DIVIDING_STEPS_PER_BINDING);
}

/// Each function passes arguments to a `Float` parameter before a later statement makes one an
/// `Int`, so the program is inferred twice. The arguments that are a numeral or a sum are
/// variables no binding generalizes, which must not wait through the functions after theirs.
#[test]
fn many_functions_that_pass_a_whole_number_to_a_float_scale_linearly() {
    let shape = |n| {
        let functions = repeated(n, |i| {
            format!(
                "f{i} = fn(x, y) do b = sqrt(x) + sqrt(y + 1) + sqrt(2)\n byte_at(\"a\", x) + b done"
            )
        });
        format!("{functions}\nf0(0, 1)")
    };
    assert_scales_linearly(shape, false);
    let run = run(shape(LARGE));
    assert_steps_within_budget(&run, LARGE, PASSING_STEPS_PER_BINDING);
}

/// Every spread of a parameter that may already hold `v` waits on one presence, and each
/// binding looks through all that wait. Looking through them once per binding makes the steps
/// grow with the square of the spreads, 16-fold here; comparing them in pairs, with the cube.
#[test]
fn spreads_waiting_on_one_presence_are_not_compared_in_pairs() {
    for spread in [
        "{...x, v: 1.5}",
        "{...x, v: 1.5} / {...y, v: 2.5}",
        "{...x, v: 1}",
        "{...x, v: {a: 1}}",
    ] {
        let steps = |n| {
            let body = repeated(n, |i| format!("  q{i} = {spread}"));
            let run = run(format!("f = program(x, y) do\n{body}\n  0\ndone"));
            assert_eq!(run.result, Ok(()));
            run.steps
        };
        let (small, large) = (steps(100), steps(400));
        if cfg!(debug_assertions) {
            assert!(
                large <= small * 20,
                "`{spread}`: {small} steps for 100 spreads, {large} for 400"
            );
        }
    }
}

/// Unifier steps one function may cost in the chains below, where every function waits for the
/// one written after it. Measured at 9.0.
const CHAIN_STEPS_PER_BINDING: u64 = 10;

fn chain_of_functions(n: usize, after_the_first: &str) -> String {
    let rest = repeated(n, |i| {
        format!("f{} = program(x) do f{}(x) done", i + 1, i + 2)
    });
    format!(
        "f0 = program(x) do f1(x) done\n{after_the_first}\n{rest}\n\
         f{} = program(x) do x done\nf0(1)",
        n + 1
    )
}

#[test]
fn a_chain_of_functions_defined_from_its_near_end_scales_linearly() {
    for after_the_first in ["", "a = f0(2)"] {
        let shape = |n| chain_of_functions(n, after_the_first);
        assert_scales_linearly(shape, false);
        let run = run(shape(LARGE));
        assert_steps_within_budget(&run, LARGE, CHAIN_STEPS_PER_BINDING);
    }
}

/// Unifier steps one function and one failing function may cost together in
/// `failures_beside_many_joins_scale_linearly`. Measured at 16.03.
const EXPLAINING_STEPS_PER_PAIR: u64 = 17;

/// Each failure asks whether its value flows into what it is asked to be, which must not read
/// the flows of every join before it.
#[test]
fn failures_beside_many_joins_scale_linearly() {
    let joins = repeated(SMALL, |i| {
        format!("j{i} = program(x) do y = if true then x else 1 done\n 1 == {{k: y}} done")
    });
    let run = run(format!("{joins}\n1"));
    assert_eq!(run.result, Err(SMALL));
    assert_steps_within_budget(&run, SMALL, EXPLAINING_STEPS_PER_PAIR);
}

/// Check that the steps of `shape` grow with its number of lists, not with the square of it. The
/// types of the elements differ, so no two lists are one type.
fn assert_steps_grow_with_the_lists(shape: impl Fn(usize) -> String) {
    let steps = |lists| {
        let run = run(shape(lists));
        assert_eq!(run.result, Ok(()));
        run.steps
    };
    let (small, large) = (steps(40), steps(160));
    if cfg!(debug_assertions) {
        assert!(small > 0, "the unifier counted no steps");
        assert!(
            large <= small * 5,
            "{small} steps for 40 lists, {large} for 160"
        );
    }
}

fn lists(count: usize) -> Vec<String> {
    (0..count).map(|i| format!("[{i}]")).collect()
}

#[test]
fn a_record_of_many_lists_spread_many_times_takes_steps_for_each_list_once() {
    assert_steps_grow_with_the_lists(|count| {
        let fields = lists(count).into_iter().enumerate();
        let fields: Vec<String> = fields.map(|(i, list)| format!("f{i}: {list}")).collect();
        let spreads = repeated(20, |i| format!("s{i} = {{...r, f0: [{i}]}}"));
        format!("r = {{{}}}\n{spreads}\n1", fields.join(", "))
    });
}

#[test]
fn a_function_of_many_lists_called_many_times_takes_steps_for_each_list_once() {
    assert_steps_grow_with_the_lists(|count| {
        let params: Vec<String> = (0..count).map(|i| format!("a{i}")).collect();
        let calls = repeated(20, |i| format!("g{i} = f({})", lists(count).join(", ")));
        format!("f = fn({}) do 1 done\n{calls}\n1", params.join(", "))
    });
}
