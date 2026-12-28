//! A record literal's methods share one receiver variable (ADR 0034), so a
//! record of many methods checks in time and type size that grow gently with
//! the method count, and methods may call each other through `self`.

use goat_testkit::turtle::{PRELUDE, check_with_prelude, check_with_stats, unify_work};
use goat_unify::stats::Stats;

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
fn a_hundred_and_fifty_methods_check_within_the_same_budget_per_method() {
    for callers in [false, true] {
        assert_within_methods_budget(work_to_check(&record_of_methods(150, callers)), 150);
    }
}

/// A field takes a level of the type's depth, so the depth limit, 384, allows this many methods
/// that return `self`.
const MOST_METHODS: usize = 187;

fn record_of_self_methods(count: usize) -> String {
    let methods: Vec<String> = (0..count)
        .map(|i| format!("m{i}: program(self) do self done"))
        .collect();
    format!("r = {{x: 0, {}}}\nr.m0().x", methods.join(", "))
}

#[test]
fn a_record_certifies_with_as_many_methods_as_a_type_is_deep() {
    for methods in [32, 100, MOST_METHODS] {
        for source in [
            record_of_self_methods(methods),
            record_of_methods(methods, false),
        ] {
            let checked = check_with_prelude("", &source).expect("accepted");
            goat_checker::export::certify(&checked).expect("certified");
        }
    }
}

/// The unifier steps it took to refuse `source` as too complex. Like [`work_to_check`], the
/// count does not depend on the machine.
fn steps_to_refuse(source: &str) -> u64 {
    let mut stats = Stats::default();
    let Err(errors) = check_with_stats("", source, &mut stats) else {
        panic!("should be refused: {source}");
    };
    assert_eq!(
        errors[0].message,
        "program too complex: the type of this expression is larger than the checker handles"
    );
    stats.steps()
}

#[test]
fn a_type_that_outgrows_the_checker_is_reported_once() {
    let spreads: String = (0..400)
        .map(|i| format!("  r{i} = {{...p, l{i}: {i}}};\n"))
        .collect();
    let source = format!("f = program(p) do\n{spreads}  1\ndone\nf({{z: 1}})");
    let Err(errors) = check_with_prelude("", &source) else {
        panic!("should be refused");
    };
    assert_eq!(errors.len(), 1, "{errors:?}");
}

#[test]
fn a_record_with_one_method_more_is_refused() {
    steps_to_refuse(&record_of_self_methods(MOST_METHODS + 1));
    steps_to_refuse(&record_of_methods(MOST_METHODS + 1, false));
}

#[test]
fn a_record_with_far_too_many_methods_is_refused_without_more_work_for_each() {
    let steps = |methods| steps_to_refuse(&record_of_methods(methods, false));
    let (some, more) = (steps(250), steps(1000));
    assert!(more <= 5 * some, "{some} steps, then {more}");
}

/// Each object's methods return the one before it, at two instances of its type, so the last
/// type holds 2ⁿ objects that share nothing.
fn doubling_objects(levels: usize) -> String {
    let objects: Vec<String> = (1..=levels)
        .map(|i| {
            let before = format!("program(self) do o{} done", i - 1);
            format!("o{i} = {{x: 1, a: {before}, b: {before}}}")
        })
        .collect();
    format!(
        "o0 = {{x: 1, m: program(self) do self done}}\n{}\no{levels}.x",
        objects.join("\n")
    )
}

#[test]
fn objects_that_double_through_their_methods_are_refused_before_the_work_doubles() {
    let steps = |levels| steps_to_refuse(&doubling_objects(levels));
    let (some, more) = (steps(12), steps(24));
    assert!(more <= 3 * some, "{some} steps, then {more}");
}

/// Each object's methods return it, and one returns the object before it. The last type is small
/// as a graph, but written out it grows by the square of the method count at each level.
fn nested_objects(levels: usize, methods: usize) -> String {
    let own: Vec<String> = (0..methods)
        .map(|i| format!("m{i}: program(self) do self done"))
        .collect();
    let own = own.join(", ");
    let objects: Vec<String> = (1..=levels)
        .map(|i| {
            let before = i - 1;
            format!("o{i} = {{x: 1, {own}, inner: program(self) do o{before} done}}")
        })
        .collect();
    format!("o0 = {{x: 1, {own}}}\n{}\no{levels}.x", objects.join("\n"))
}

#[test]
fn nested_objects_are_refused_before_a_walk_of_the_type_written_out() {
    let steps = |levels| steps_to_refuse(&nested_objects(levels, 20));
    let (some, more) = (steps(4), steps(8));
    assert!(more <= 3 * some, "{some} steps, then {more}");
}

#[test]
fn an_object_spread_into_another_with_methods_that_return_either_checks() {
    let source = "a = {x: 1, twice: program(self, k) do self.x * k done,
            me: program(self) do self done,
            moved: program(self) do {...self, x: self.x + 1} done}
        b = {...a, x: 7, both: program(self, o) do {...self, x: o.x} done}
        b.moved().both(b).x + a.moved().me().twice(2)";
    let checked = check_with_prelude("", source).expect("accepted");
    goat_checker::export::certify(&checked).expect("certified");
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

/// Every list a `tag` payload declares is bound by the same variable, so a budget that told
/// recursive types apart by their binder would charge for one of these lists only.
#[test]
fn the_order_of_a_tags_alternatives_does_not_decide_whether_it_is_too_large() {
    let record = |name: &str, fields: usize| {
        let fields: Vec<String> = (0..fields).map(|i| format!("{name}{i}: Int")).collect();
        format!("{{{}}}", fields.join(", "))
    };
    let records = |name: &str, count: usize| {
        let fields: Vec<String> = (0..count)
            .map(|i| format!("{name}{i}: {}", record(&format!("{name}{i}_"), 100)))
            .collect();
        format!("{{{}}}", fields.join(", "))
    };
    let plain = format!("Plain({})", records("p", 18));
    let large = format!("Large([{}])", records("l", 24));
    let small = format!("Small([{}])", record("s", 30));
    for order in [
        [&plain, &large, &small],
        [&plain, &small, &large],
        [&large, &small, &plain],
        [&small, &large, &plain],
    ] {
        let source = format!(
            "tag Sizes = {} | {} | {} | None\nmatch None do None then 1 else 2 done",
            order[0], order[1], order[2]
        );
        let Err(errors) = check_with_prelude("", &source) else {
            panic!("a type of 9,000 terms should not check");
        };
        assert!(errors[0].message.starts_with("program too complex"));
    }
}

/// Records spread into records and their methods called: the bindings and recursive bodies of
/// these types are reached along a great many paths, and a walk that followed each path took
/// millions of steps here, and CPU minutes on a few lines more.
#[test]
fn methods_of_spread_records_are_checked_without_walking_every_path() {
    let source = "a={x:1,moved:program(self) do {...self} done}
b = {...a, n: 3, moved: program(self) do {...self, x: self.x + 1} done, twice: program(self, k) do self.x * k done}()
c = {...b, twice: program(self, k) do self.x * k done, x: 7}
d = {...b, moved: program(self) do {...self, x: self.x + 1} done, peek: program(self) do done}
f = program(o) do o.me() done
c.moved().twice(2) + b.self().moved()";
    let mut stats = Stats::default();
    let Err(errors) = check_with_stats(PRELUDE, source, &mut stats) else {
        panic!("a record is called, so this is refused");
    };
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0]
            .message
            .contains("is not a function and can't be called"),
        "{errors:?}"
    );
    let steps = stats.steps();
    assert!(steps <= 200_000, "{steps} unifier steps");
}
