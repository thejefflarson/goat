//! A record literal's methods share one receiver variable (ADR 0034), so a
//! record of many methods checks in time and type size that grow gently with
//! the method count, and methods may call each other through `self`.

use goat_testkit::turtle::{check_with_prelude, unify_work};
use std::time::{Duration, Instant};

/// Unifier work to check `source`, which must be accepted. The count is deterministic, so a
/// budget on it holds under any machine load; it is zero in a release build.
fn work_to_check(source: &str) -> u64 {
    let (checked, work) = unify_work("", source);
    if let Err(errors) = checked {
        panic!("should check: {source}\n{errors:?}");
    }
    work
}

/// Work per method, with a fixed allowance for the record around them. A method that tied its
/// own knot would make the work grow faster than the method count.
fn assert_within_methods_budget(work: u64, methods: u64) {
    let budget = 12 * methods + 50;
    assert!(
        work <= budget,
        "{work} unifications, over {budget} for {methods} methods"
    );
}

/// `r = {x: 0, m0: …, m1: …}` and a call of the last method. With `callers`,
/// every odd method calls the even one before it through `self`; the rest
/// return `{...self, x: self.x + 1}`.
fn record_of_methods(count: usize, callers: bool) -> String {
    let mut fields = vec!["x: 0".to_string()];
    for i in 0..count {
        let body = if callers && i % 2 == 1 {
            format!("self.m{}()", i - 1)
        } else {
            "{...self, x: self.x + 1}".to_string()
        };
        fields.push(format!("m{i}: program(self) do {body} done"));
    }
    format!("r = {{{}}}\nr.m{}().x", fields.join(", "), count - 1)
}

#[test]
fn thirty_methods_half_of_them_calling_siblings_check() {
    assert_within_methods_budget(work_to_check(&record_of_methods(30, true)), 30);
}

#[test]
fn thirty_updating_methods_check() {
    assert_within_methods_budget(work_to_check(&record_of_methods(30, false)), 30);
}

#[test]
fn the_three_method_model_checks_in_about_a_hundred_unifications() {
    let source = "init = program() do {x: 0, y: 1,
            update: program(self) do {...self, x: self.x + 1} done,
            nudge: program(self) do {...self, y: self.y + 1} done,
            draw: program(self) do self.x done} done
        run = program(m, n) do if n == 0 then m else run(m.update(), n - 1) done done
        m = run(init(), 4)
        m.nudge().update().draw()";
    let work = work_to_check(source);
    assert!(work <= 100, "{work} unifications");
}

#[test]
fn a_record_with_far_too_many_methods_is_refused_not_hung() {
    let source = record_of_methods(120, false);
    let start = Instant::now();
    let Err(errors) = check_with_prelude("", &source) else {
        panic!("a record of 120 methods should not check");
    };
    assert!(errors[0].message.starts_with("program too complex"));
    assert!(
        start.elapsed() < Duration::from_secs(10),
        "{:?}",
        start.elapsed()
    );
}

#[test]
fn a_method_called_on_a_siblings_result_checks_quickly() {
    let source = "counter = {n: 0,
        bump: program(self) do {...self, n: self.n + 1} done,
        twice: program(self) do self.bump().bump() done,
        thrice: program(self) do self.twice().bump() done,
        total: program(self) do self.thrice().twice().n done}
        counter.total()";
    let work = work_to_check(source);
    assert!(work <= 100, "{work} unifications");
}
