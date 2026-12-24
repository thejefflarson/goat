//! Functions of one scope see each other across statements (ADR 0003), and a
//! statement between them prints what a value binding there prints.

use conformance::Runtime;
use conformance::run;

const SEPARATORS: [&str; 2] = ["0;", "y = 0"];

fn nested(source: &str) -> String {
    format!("wrap = program() do\n{source}\ndone\nwrap()")
}

fn both_forms(runtime: Runtime, source: &str, printed: &str) {
    for source in [source.to_string(), nested(source)] {
        for separator in SEPARATORS {
            let source = source.replace("STMT", separator);
            assert_eq!(run(runtime, &source), printed, "{source}");
        }
    }
}

fn a_function_calls_one_defined_after_a_statement(runtime: Runtime) {
    let source = "ping = program() do pong() done\n\
                  print(1);\n\
                  pong = program() do 2 done\n\
                  print(ping())";
    assert_eq!(run(runtime, source), "1\n2");
    assert_eq!(run(runtime, &nested(source)), "1\n2");
}

fn a_later_function_shadows_an_outer_one(runtime: Runtime) {
    let source = "pong = program() do 1 done\n\
                  outer = program() do\n\
                    ping = program() do pong() done\n\
                    STMT\n\
                    pong = program() do 2 done\n\
                    print(ping())\n\
                  done\n\
                  outer()";
    both_forms(runtime, source, "2");
}

fn a_later_function_shadows_a_prelude_one(runtime: Runtime) {
    let source = "show = program(xs) do sum(xs) done\n\
                  STMT\n\
                  sum = program(xs) do 100 done\n\
                  print(show([1, 2]));\n\
                  print(sum([1]))";
    both_forms(runtime, source, "100\n100");
}

fn a_redefinition_leaves_earlier_functions_the_first_one(runtime: Runtime) {
    let source = "g = program() do 1 done\n\
                  STMT\n\
                  h = program() do g() done\n\
                  g = program() do 2 done\n\
                  print(h());\n\
                  print(g())";
    both_forms(runtime, source, "1\n2");
}

fn a_redefinition_after_a_statement_replaces_what_follows(runtime: Runtime) {
    let source = "f = program() do 1 done\n\
                  h = program() do f() done\n\
                  print(f());\n\
                  print(h());\n\
                  f = program() do 2 done\n\
                  print(h());\n\
                  print(f())";
    assert_eq!(run(runtime, source), "1\n1\n1\n2");
    assert_eq!(run(runtime, &nested(source)), "1\n1\n1\n2");
}

fn mutual_recursion_crosses_several_statements(runtime: Runtime) {
    let source = "even = program(n) do if n == 0 then true else odd(n - 1) done done\n\
                  print(1);\n\
                  print(2);\n\
                  three = 3\n\
                  print(three);\n\
                  odd = program(n) do if n == 0 then false else even(n - 1) done done\n\
                  print(even(4))";
    assert_eq!(run(runtime, source), "1\n2\n3\ntrue");
    assert_eq!(run(runtime, &nested(source)), "1\n2\n3\ntrue");
}

fn functions_reading_values_call_across_statements(runtime: Runtime) {
    let source = "x = 1\n\
                  a = program() do x + b() done\n\
                  STMT\n\
                  b = program() do x done\n\
                  print(a())";
    both_forms(runtime, source, "2");
}

conformance::suite!(Wasmtime Wamr Native;
    a_function_calls_one_defined_after_a_statement
    a_later_function_shadows_an_outer_one
    a_later_function_shadows_a_prelude_one
    a_redefinition_leaves_earlier_functions_the_first_one
    a_redefinition_after_a_statement_replaces_what_follows
    mutual_recursion_crosses_several_statements
    functions_reading_values_call_across_statements);
