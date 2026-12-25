//! What certifying repeats, counted (`certify_counting`), so no bound depends on the clock.

use goat_checker::export::{Work, certify_counting};
use goat_checker::ty::Ty;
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
fn a_program_that_does_not_certify_is_not_written_another_way() {
    let source = "a = {x: 1, both: program(self, o) do {...self, x: o.x} done}\n\
                  b = {...a, peek: program(self) do self.x done}\n\
                  c = {...b, me: program(self) do self done}\n\
                  c.both(c).peek() + a.both(c).x";
    let mut checked = check(source).expect("the program is accepted");
    checked.typed.root_ty = Ty::Str;
    let mut work = Work::default();
    certify_counting(&checked, &mut work).expect_err("the program has no such type");
    assert_eq!(work.exports, 2);
}

#[test]
fn a_program_with_a_variable_only_division_constrains_is_written_both_ways() {
    let source = "half = program(a, b) do a / b done\nhalf({x: 1.5}, {x: 2.5})";
    let checked = check(source).expect("the program is accepted");
    let mut work = Work::default();
    certify_counting(&checked, &mut work).expect("the program certifies");
    assert_eq!(work.exports, 2);
}
