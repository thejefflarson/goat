//! A statement does not split a scope's functions: a program with one between
//! two functions gets the verdict of the same program with a value binding
//! there (ADR 0003).

use goat_testkit::{accepted, spanned_error, type_or_error};

const PRELUDE: &str = "tag List = Empty | Link(_, List)\n\
                       print = program(x) do done\n\
                       length = program(xs) do 0 done";

const SEPARATORS: [&str; 2] = ["0;", "y = 0"];

const CASES: [&str; 5] = [
    "ping = program() do pong() done  STMT  pong = program() do 2 done  ping()",
    "pong = program() do 1 done  \
     outer = program() do \
       ping = program() do pong() done  STMT  pong = program() do 2 done  ping() \
     done  \
     outer()",
    "show = program(xs) do length(xs) done  STMT  \
     length = program(xs) do \"mine\" done  show([1])",
    "x = 1  a = program() do x + 1 done  STMT  x = program() do 2 done  x()",
    "g = program() do 1 done  STMT  h = program() do g() done  \
     g = program() do \"two\" done  h()",
];

fn nested(source: &str) -> String {
    format!("wrap = program() do {source} done  wrap()")
}

#[test]
fn a_statement_and_a_value_binding_give_one_verdict() {
    for case in CASES {
        for source in [case.to_string(), nested(case)] {
            let [statement, binding] = SEPARATORS
                .map(|separator| type_or_error(PRELUDE, &source.replace("STMT", separator)));
            assert_eq!(statement, binding, "{source}");
        }
    }
}

#[test]
fn a_later_function_is_the_one_an_earlier_function_calls() {
    let shadowed = CASES[2].replace("STMT", "0;");
    assert_eq!(type_or_error(PRELUDE, &shadowed), Ok("String".to_string()));
    let redefined = CASES[4].replace("STMT", "0;");
    assert_eq!(type_or_error(PRELUDE, &redefined), Ok("Number".to_string()));
}

#[test]
fn a_function_wins_over_an_earlier_value_of_its_name() {
    let source = CASES[3].replace("STMT", "0;");
    let (message, at) = spanned_error(PRELUDE, &source);
    assert_eq!(
        message,
        "`+` needs numbers or records of numbers, but this is `() -> Number`"
    );
    assert_eq!(at, "x");
}

#[test]
fn statements_between_mutually_recursive_functions_keep_them_together() {
    let source = "even = program(n) do if n == 0 then true else odd(n - 1) done done  \
                  print(1);  print(2);  v = 3  print(v);  \
                  odd = program(n) do if n == 0 then false else even(n - 1) done done  \
                  even(4)";
    accepted(PRELUDE, source);
    accepted(PRELUDE, &nested(source));
}

#[test]
fn a_destructured_binding_and_statements_keep_functions_together() {
    let source = "a = program() do d() done  print(1);  {n} = {n: 1}  print(n);  \
                  b = program() do 2 done  [m] = [3]  print(m);  d = program() do b() done  a()";
    accepted(PRELUDE, source);
    accepted(PRELUDE, &nested(source));
}

#[test]
fn running_a_function_before_a_value_it_reads_is_still_rejected() {
    for call in ["f();", "x = f()", "h = f"] {
        let source = format!(
            "f = program() do g() done  {call}  m = 5  print(m);  \
             g = program() do m done  f()"
        );
        for source in [source.clone(), nested(&source)] {
            let (message, at) = spanned_error(PRELUDE, &source);
            assert_eq!(message, "`f` uses `m` before it is defined", "{source}");
            assert_eq!(at, "f", "{source}");
        }
    }
}
