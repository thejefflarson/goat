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

/// [`work_of`] without the reading of each binding's own type, which grows with the program.
fn types_of(source: &str) -> Work {
    Work {
        bodies: 0,
        ..work_of(source)
    }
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

#[test]
fn a_trap_whose_type_has_only_unconstrained_variables_is_typed_once() {
    let source = "x = 1\ntrap(\"stop here\")";
    assert_eq!(work_of(source).exports, 1);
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
    let few = types_of(&methods_called(5));
    let many = types_of(&methods_called(40));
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

fn repeated(count: usize, statement: impl Fn(usize) -> String) -> String {
    (0..count).map(statement).collect::<Vec<_>>().join("\n")
}

fn assert_lists_no_more_types(program: impl Fn(usize) -> String) {
    let (few, many) = (types_of(&program(5)), types_of(&program(40)));
    assert_eq!(few, many);
}

#[test]
fn objects_that_differ_only_in_their_variables_are_listed_once() {
    assert_lists_no_more_types(|count| {
        let objects = repeated(count, |i| {
            format!("o{i} = {{x: {i}, me: program(self) do self done}}")
        });
        format!("{objects}\no0.me().x")
    });
}

#[test]
fn functions_that_differ_only_in_their_variables_are_listed_once() {
    assert_lists_no_more_types(|count| {
        let spreads = repeated(count, |i| format!("f{i} = fn(r) do {{...r, a: {i}}} done"));
        format!("{spreads}\nf0({{a: 1}})")
    });
}

#[test]
fn a_recursive_function_adds_only_the_record_of_its_group_to_the_types() {
    let listed = |count| {
        let functions = repeated(count, |i| {
            format!("f{i} = program(x) do if false then f{i}(x) else x done done")
        });
        work_of(&format!("{functions}\nf0(1)")).listed
    };
    // The group's record names the function, so it has a row and a record of its own.
    assert_eq!(listed(40) - listed(5), 2 * 35);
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

/// `count` functions that divide records and as many that divide by a number's variable.
fn divisions(count: usize) -> String {
    let functions = (0..count).map(|i| {
        format!("half{i} = program(a, b) do a / b done\nlit{i} = program(a) do 1 / a done")
    });
    let uses = (0..count).map(|i| format!("p{i} = half{i}({{x: 1}}, {{x: 2}})\nq{i} = lit{i}(2)"));
    functions
        .chain(uses)
        .chain(["q0".into()])
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn a_division_is_typed_no_more_often_however_many_functions_divide() {
    assert_eq!(work_of(&divisions(1)).exports, 1);
    assert_eq!(work_of(&divisions(40)).exports, 1);
}

#[test]
fn a_refused_program_that_divides_is_not_written_another_way() {
    let mut checked = check(&divisions(10)).expect("the program is accepted");
    checked.typed.root_ty = Ty::Str;
    let mut work = Work::default();
    certify_counting(&checked, &mut work).expect_err("the program has no such type");
    assert_eq!(work.exports, 1);
}

/// Each object's methods return themselves, and one returns the object before it.
fn nested_objects(levels: usize, methods: usize) -> String {
    let own = repeated_fields(methods, |i| format!("m{i}: program(self) do self done"));
    let objects = (1..=levels)
        .map(|i| {
            let before = i - 1;
            format!("o{i} = {{x: 1, {own}, inner: program(self) do o{before} done}}")
        })
        .collect::<Vec<_>>()
        .join("\n");
    let calls = ".inner()".repeat(levels);
    format!("o0 = {{x: 1, {own}}}\n{objects}\no{levels}{calls}.m0().x")
}

fn repeated_fields(count: usize, field: impl Fn(usize) -> String) -> String {
    (0..count).map(field).collect::<Vec<_>>().join(", ")
}

#[test]
fn an_objects_type_is_read_once_however_many_methods_mention_it() {
    let bodies = |methods| work_of(&nested_objects(2, methods)).bodies;
    assert!(bodies(4) > 0, "no recursive type was read");
    assert_eq!(bodies(4), bodies(16));
}
