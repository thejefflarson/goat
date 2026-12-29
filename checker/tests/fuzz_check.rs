//! Property tests for the frontend. `bolero::check!` runs as an ordinary
//! randomized test under `cargo test`; the same targets run coverage-guided
//! via `cargo bolero`.

use bolero::check;
use goat_testkit::assert_no_goat_bug;

const ITERATIONS: usize = 2_000;
const MAX_STRING_BYTES: usize = 4_096;

fn check_one(source: &str) {
    assert_no_goat_bug(source, &goat_testkit::turtle::check(source));
}

#[test]
fn check_never_panics_on_utf8() {
    check!()
        .with_iterations(ITERATIONS)
        .with_max_len(256)
        .for_each(|data: &[u8]| {
            if let Ok(source) = std::str::from_utf8(data) {
                check_one(source);
            }
        });
}

#[test]
fn check_never_panics_on_strings() {
    check!()
        .with_iterations(ITERATIONS)
        .with_max_len(MAX_STRING_BYTES)
        .with_type::<String>()
        .for_each(|source| check_one(source));
}

fn assert_clean_error(source: &str) {
    let errors = goat_testkit::turtle::check(source)
        .err()
        .expect("deeply nested input must be rejected");
    assert!(!errors.is_empty());
}

// The grammar interpreter spends about 10 KB of stack per level of call nesting
// in a debug build, so 256 levels do not fit libtest's 2 MB threads.
#[test]
fn deep_nesting_is_a_clean_error() {
    std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(|| {
            let depth = 100_000;
            assert_clean_error(&format!("{}1{}", "(".repeat(depth), ")".repeat(depth)));
            assert_clean_error(&format!("{}1", "-".repeat(depth)));
            assert_clean_error(&"f(".repeat(depth));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn a_long_block_is_checked_and_dropped_without_overflowing_the_stack() {
    let length = 30_000;
    let statements = format!("{}1", "1; ".repeat(length));
    assert!(goat_testkit::turtle::check(&statements).is_ok());
    let bindings = (0..length)
        .map(|i| format!("a{i} = 1\n"))
        .collect::<String>();
    assert!(goat_testkit::turtle::check(&format!("{bindings}a0")).is_ok());
    assert_clean_error(&format!("{bindings}missing"));
}

#[test]
fn a_long_block_is_cloned_and_debug_printed_without_overflowing_the_stack() {
    let length = 30_000;
    let bindings = (0..length)
        .map(|i| format!("a{i} = 1\n"))
        .collect::<String>();
    let checked = goat_testkit::turtle::check(&format!("{bindings}a0")).unwrap();
    let copy = checked.root.clone();
    let printed = format!("{:?}", checked.root);
    assert_eq!(printed, format!("{copy:?}"));
    assert!(printed.matches("symbol").count() >= length);
    assert!(format!("{copy:#?}").len() > printed.len());
}
