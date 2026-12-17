//! Binding order: a function may not run before a value it reads is defined, in
//! any scope.

use goat_testkit::{LISTS_AND_PRINT, errors_of, exact_type_of, type_of};

/// The single error of a program rejected for use before definition: its
/// message and the source text its span covers.
fn order_error(source: &str) -> (String, &str) {
    let errors = errors_of(LISTS_AND_PRINT, source);
    assert_eq!(errors.len(), 1, "{errors:?}");
    let span = errors[0].span;
    (errors[0].message.clone(), &source[span.start..span.end])
}

#[test]
fn a_value_between_group_members_leaves_the_group_generic() {
    for src in [
        "show = program(x) do describe(x) done  n = show(5)  \
         describe = program(x) do x done  describe(\"hi\")",
        "show = program(x) do describe(x) done  describe = program(x) do x done  \
         n = show(5)  describe(\"hi\")",
    ] {
        assert_eq!(type_of(LISTS_AND_PRINT, src), "String", "{src}");
    }
}

#[test]
fn a_value_reading_a_group_still_types_what_it_reads() {
    let src = "show = program(x) do describe(x) done  n = show(5)  \
               describe = program(x) do x done  n + 1";
    assert_eq!(exact_type_of(LISTS_AND_PRINT, src), "Int");
    let src = "show = program(x) do describe(x) done  n = show(5)  \
               describe = program(x) do x done  show(n) + n";
    assert_eq!(exact_type_of(LISTS_AND_PRINT, src), "Int");
}

#[test]
fn a_group_member_reading_the_value_that_calls_the_group_is_a_cycle() {
    let src = "show = program(x) do describe(x) done  n = show(5)  \
               describe = program(x) do n done  n";
    assert_eq!(
        order_error(src),
        ("`show` uses `n` before it is defined".to_string(), "show")
    );
}

#[test]
fn function_run_before_a_value_it_reads_is_rejected() {
    let src = "f = program() do g() done  x = f()  m = 5  g = program() do m done  x";
    let errors = errors_of(LISTS_AND_PRINT, src);
    assert_eq!(errors.len(), 1);
    assert_eq!(errors[0].message, "`f` uses `m` before it is defined");
    assert_eq!(errors[0].span.start, src.find("f()  m").unwrap());
    assert_eq!(errors[0].span.end, errors[0].span.start + 1);
}

#[test]
fn function_value_taken_before_a_value_it_reads_is_rejected() {
    let src = "f = program() do g() done  h = f  m = 5  g = program() do m done  h()";
    assert_eq!(
        order_error(src),
        ("`f` uses `m` before it is defined".to_string(), "f")
    );
}

#[test]
fn program_literal_built_before_a_value_it_reads_is_rejected() {
    let src = "apply = program(h) do h() done \
               z = apply(program() do g() done) \
               m = 5 \
               g = program() do m done \
               z";
    assert_eq!(
        order_error(src),
        (
            "this program uses `m` before it is defined".to_string(),
            "program() do g() done"
        )
    );
}

#[test]
fn order_is_checked_in_every_scope() {
    let src = "outer = program() do \
                 f = program() do g() done \
                 x = f() \
                 m = 5 \
                 g = program() do m done \
                 x \
               done \
               outer()";
    assert_eq!(
        order_error(src),
        ("`f` uses `m` before it is defined".to_string(), "f")
    );
}

#[test]
fn function_run_before_a_generalized_value_it_reads_is_rejected() {
    let src = "f = program() do g() done  x = f()  \
               m = {y: program(s) do s done}  \
               g = program() do (m.y)(1) done  x";
    assert_eq!(
        order_error(src),
        ("`f` uses `m` before it is defined".to_string(), "f")
    );
}

#[test]
fn functions_may_run_once_their_values_are_defined() {
    for src in [
        "f = program() do g() done  m = 5  g = program() do m done  f()",
        "m = 5  f = program() do g() done  g = program() do m done  f()",
        "m = 5  g = program() do m done  f = program() do g() done  f()",
        "f = program() do g() done  m = 5  g = program() do m done  x = f()  x",
        "g = program() do 0 done  m = 5  x = f()  f = program() do m done  x",
        "f = program() do g() done  g = program() do 1 done  f()",
        "m = 5  f = program() do g() done  h = f  g = program() do m done  h()",
        "outer = program() do \
           f = program() do g() done \
           m = 5 \
           g = program() do m done \
           f() \
         done \
         outer()",
    ] {
        assert_eq!(type_of(LISTS_AND_PRINT, src), "Number", "{src}");
    }
}

#[test]
fn mutual_recursion_with_earlier_values_still_checks() {
    let src = "limit = 4 \
               is_even = program(n) do if n < 1 then true else is_odd(n - 1) done done \
               is_odd = program(n) do if n < 1 then false else is_even(n - 1) done done \
               is_even(limit)";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "Bool");
}

#[test]
fn mutual_recursion_spans_a_destructure() {
    let src = "is_even = program(n) do if n < 1 then true else is_odd(n - 1) done done \
               {a} = {a: 1} \
               is_odd = program(n) do if n < 1 then false else is_even(n - 1) done done \
               is_even(a + 3)";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "Bool");
}
