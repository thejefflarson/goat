//! How much stack checking takes on the programs that recurse deepest.

use goat_testkit::turtle::check;

/// The stack Rust gives a thread, and the one the Apple app checks on.
const THREAD_STACK: usize = 2 << 20;

/// These recurse too deeply for [`THREAD_STACK`].
const DEEP_STACK: usize = 4 << 20;
const REORDERED_RING_STACK: usize = 3 << 20;

fn assert_checks_on_a_stack_of(bytes: usize, source: &str) {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(bytes)
            .spawn_scoped(scope, || assert!(check(source).is_ok()))
            .unwrap()
            .join()
            .unwrap()
    });
}

fn repeated(count: usize, part: impl Fn(usize) -> String, between: &str) -> String {
    (0..count).map(part).collect::<Vec<_>>().join(between)
}

fn ring(name: &str, length: usize, fields: impl Fn(&str) -> String) -> String {
    repeated(
        length,
        |i| {
            let next = format!("{name}{}", (i + 1) % length);
            format!("{name}{i} = program(x) do {{{}}} done", fields(&next))
        },
        "\n",
    )
}

/// Comparing two rings visits each pair of their positions, one level deeper each time.
fn two_rings(length: usize, reorder: bool) -> String {
    let first = ring("f", length, |next| format!("next: {next}, v: x"));
    let second = ring("g", length + 1, |next| {
        if reorder {
            format!("v: x, next: {next}")
        } else {
            format!("next: {next}, v: x")
        }
    });
    format!("{first}\n{second}\nprint([f0, g0])")
}

#[test]
fn two_rings_of_coprime_lengths() {
    assert_checks_on_a_stack_of(DEEP_STACK, &two_rings(61, false));
}

#[test]
fn two_rings_that_list_their_fields_in_different_orders() {
    assert_checks_on_a_stack_of(REORDERED_RING_STACK, &two_rings(40, true));
}

#[test]
fn the_deepest_nest_of_loops() {
    let loops = repeated(252, |i| format!("for i{i} in [1] do"), "\n");
    let ends = repeated(252, |_| "done;".to_string(), "\n");
    assert_checks_on_a_stack_of(
        DEEP_STACK,
        &format!("s = 0\n{loops}\ns = s + i0\n{ends}\nprint(s)"),
    );
}

#[test]
fn the_deepest_nest_of_records() {
    let source = format!("r = {}1{}\nprint(r)", "{a: ".repeat(192), "}".repeat(192));
    assert_checks_on_a_stack_of(THREAD_STACK, &source);
}

#[test]
fn a_long_chain_of_method_calls() {
    let calls = ".inc()".repeat(252);
    let source = format!("o = {{inc: program(self) do self done, v: 1}}\nprint(o{calls}.v)");
    assert_checks_on_a_stack_of(THREAD_STACK, &source);
}

#[test]
fn a_long_chain_of_operators() {
    let source = format!("print(1{})", " + 1".repeat(250));
    assert_checks_on_a_stack_of(THREAD_STACK, &source);
}

#[test]
fn deeply_nested_calls() {
    let source = format!(
        "f = program(x) do x done\nprint({}1{})",
        "f(".repeat(126),
        ")".repeat(126)
    );
    assert_checks_on_a_stack_of(THREAD_STACK, &source);
}
