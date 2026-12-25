//! What certifying repeats, counted (`certify_counting`), so no bound depends on the clock.

use goat_checker::export::{Work, certify_counting};
use goat_testkit::turtle::check;

fn work_of(source: &str) -> Work {
    let checked = check(source).expect("the program is accepted");
    let mut work = Work::default();
    certify_counting(&checked, &mut work).expect("the program certifies");
    work
}

#[test]
fn a_program_with_nothing_to_ground_is_typed_once() {
    let source = "double = fn(x) do x * 2 done\nid = fn(x) do x done\nid(double(3))";
    assert_eq!(work_of(source).exports, 1);
}

#[test]
fn a_program_with_a_variable_no_let_generalizes_is_typed_twice() {
    let source = "fail = fn(x) do fail(x) done\nif false then fail(fail(1)) else 2 done";
    assert_eq!(work_of(source).exports, 2);
}

fn methods_called(times: usize) -> String {
    let calls = (0..times)
        .map(|i| format!("c{} = c{i}.bump().bump()", i + 1))
        .collect::<Vec<_>>()
        .join("\n");
    format!(
        "c0 = {{n: 0, bump: program(self) do {{...self, n: self.n + 1}} done}}\n{calls}\nc{times}.n"
    )
}

#[test]
fn a_recursive_type_is_spelled_once_however_often_it_is_written() {
    let few = work_of(&methods_called(5));
    let many = work_of(&methods_called(40));
    assert!(few.spellings > 0, "no type was spelled");
    assert_eq!(few, many);
}

#[test]
fn a_type_is_listed_once_however_often_the_program_writes_it() {
    let few = work_of(&methods_called(5));
    assert!(few.listed > 0, "no type was listed");
    assert!(
        few.listed < 100,
        "one object's types took {} numbers",
        few.listed
    );
}

#[test]
fn an_attempt_that_would_write_the_same_certificate_again_is_not_exported() {
    let source = "a = {x: 1, both: program(self, o) do {...self, x: o.x} done}\n\
                  b = {...a, peek: program(self) do self.x done}\n\
                  c = {...b, me: program(self) do self done}\n\
                  c.both(c).peek() + a.both(c).x";
    assert_eq!(work_of(source).exports, 17);
}

/// `n` objects, each with a method of its own, given to one function.
fn method_sets(n: usize) -> String {
    let peek = "peek: program(self) do self.x done";
    let objects: String = (0..n)
        .map(|i| format!("o{i} = {{x: {i}, {peek}, m{i}: program(self) do self.x done}}\n"))
        .collect();
    let calls: String = (0..n).map(|i| format!("r{i} = f(o{i})\n")).collect();
    format!("a = {{x: 1, {peek}}}\n{objects}f = program(o) do o.peek() done\nr = f(a)\n{calls}r")
}

#[test]
fn one_type_for_every_object_is_not_tried_past_its_size() {
    let exports = |n| {
        let checked = check(&method_sets(n)).expect("the program is accepted");
        let mut work = Work::default();
        let certified = certify_counting(&checked, &mut work).is_ok();
        (certified, work.exports)
    };
    let (small, tried) = exports(10);
    let (large, skipped) = exports(80);
    assert!(small && !large);
    assert!(skipped < tried, "{skipped} exports against {tried}");
}
