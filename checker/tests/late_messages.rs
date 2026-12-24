//! What a refused program is told where the checker learns a type late: a flow joins two types
//! after other statements have been typed (ADR 0040).

use goat_testkit::turtle::check;

fn messages(source: &str) -> Vec<String> {
    let errors = check(source).err().expect("refused");
    errors.into_iter().map(|e| e.message).collect()
}

fn cycle(through: &str) -> String {
    format!("this value would have to contain itself (through {through}), which can't be built")
}

#[test]
fn a_value_that_would_contain_itself_is_not_a_mismatch() {
    let through_its_result = "
g1 = program(p2) do
  g3 = program(p4) do
    if p4 // 2 < 1 then 0 // 1 else g1(p4 // 2) done
  done
  g3
done
g1(1 // 1)";
    assert_eq!(messages(through_its_result), [cycle("its result")]);
    let through_a_field = "
g1 = program(p3) do
  if p3 // 2 < 1 then 0 // 1 else g2(p3 // 2) done
done
g2 = program(p4) do {lab0: p4, lab1: g1(p4)} done
g1";
    assert_eq!(messages(through_a_field), [cycle("its `lab1` field")]);
}

#[test]
fn one_mistake_reaching_both_branches_is_said_once() {
    let source = "
g1 = program(p3) do g2(p3).lab1 done
g2 = program(p4) do
  if true then g1(p4) else g1(p4) done
done
g1";
    assert_eq!(messages(source), [cycle("its `lab1` field")]);
}

/// A program whose parameter goes into `Some`, is used as `inside` there, and meets an option
/// only afterwards.
fn boxed_then(arms: &str, item: &str, meet: &str) -> String {
    format!(
        "f = program(p) do
  a = match Some(p) do Some(v) then {arms} done
  inner = program(x) do x == p done
  u = item([{item}], 0)
  b = {meet}
  a
done
f"
    )
}

#[test]
fn an_option_met_after_a_boxed_parameter_keeps_its_advice() {
    let as_number = "`u` is `Some(…)` or `None`, not a number. Write `unwrap_or(u, 0)` to use 0 \
                     when it's `None`, or `expect(u, \"why it's there\")` to stop the program.";
    for inside in ["v + 1", "sqrt(v)", "v / 2"] {
        let arms = format!("{inside} None then 0");
        assert_eq!(
            messages(&boxed_then(&arms, "1", "inner(u)")),
            [as_number],
            "{inside}"
        );
    }
    let compared = "`u` is `Some(…)` or `None`. To compare it with p, write `u == Some(p)`.";
    for (arms, item) in [
        ("v + 1 None then 0", "1"),
        ("join_text(v, \"!\") None then \"\"", "\"a\""),
        ("if v then 1 else 2 done None then 0", "true"),
    ] {
        assert_eq!(
            messages(&boxed_then(arms, item, "p == u")),
            [compared],
            "{arms}"
        );
    }
}

#[test]
fn a_record_met_after_a_boxed_parameter_keeps_its_advice() {
    let item = "{size: 1}";
    let arms = "v.size None then 0";
    let not_a_record = "`u` is `Some(…)` or `None`, not a record. `match` it, or write \
                        `expect(u, \"why it's there\")` to stop the program.";
    assert_eq!(
        messages(&boxed_then(arms, item, "inner(u)")),
        [not_a_record]
    );
    let compared = "`u` is `Some(…)` or `None`. To compare it with p, write `u == Some(p)`.";
    assert_eq!(messages(&boxed_then(arms, item, "p == u")), [compared]);
}

#[test]
fn a_value_wrong_at_two_calls_is_said_once() {
    let one_value = "
v = true
g1 = program(p) do if p // 2 < 1 then 0 // 1 else g3(p // 2) done done
g2 = program(p) do if true then g1(p) else g3(p) done done
g3 = program(p) do g2(v) done
g3(1 // 1)";
    let mismatch = "type mismatch: expected `Number`, found `Bool`";
    assert_eq!(messages(one_value), [mismatch]);
}

#[test]
fn two_values_wrong_the_same_way_are_said_twice() {
    let source = "
g = program(p, q) do
  a = if true then p else 1 done
  b = if true then q else 1 done
  x = p == \"s\"
  y = q == \"s\"
  a
done
g";
    let mismatch = "type mismatch: expected `Number`, found `String`";
    assert_eq!(messages(source), [mismatch, mismatch]);
}

#[test]
fn an_option_of_another_type_than_the_boxed_parameter_keeps_its_advice() {
    let source = boxed_then("if v then 1 else 2 done None then 0", "1", "inner(u)");
    let as_bool = "`u` is `Some(…)` or `None`, not a Bool. Write `unwrap_or(u, 0)` to use 0 \
                   when it's `None`, or `expect(u, \"why it's there\")` to stop the program.";
    assert_eq!(messages(&source), [as_bool]);
}
