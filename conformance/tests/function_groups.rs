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

fn lines_above_the_first_function_call_it(runtime: Runtime) {
    for first in ["", "a = program() do 9 done\n"] {
        for call in ["x = b()", "x = 0\nprint(b());"] {
            let printed = if call == "x = b()" { "2" } else { "2\n0" };
            let source = format!("{first}{call}\nb = program() do 2 done\nprint(x)");
            assert_eq!(run(runtime, &source), printed, "{source}");
            assert_eq!(run(runtime, &nested(&source)), printed, "{source}");
        }
    }
    let captured = "k = 3\n\
                    print(b());\n\
                    y = if true then b() else 0 done\n\
                    j = 4\n\
                    b = program() do k done\n\
                    print(y + j)";
    assert_eq!(run(runtime, captured), "3\n7");
    assert_eq!(run(runtime, &nested(captured)), "3\n7");
}

fn a_value_shadows_a_later_function_of_its_name(runtime: Runtime) {
    let source = "print(x());\n\
                  x = 1\n\
                  a = program() do x done\n\
                  print(x);\n\
                  x = program() do 2 done\n\
                  print(a());\n\
                  print(x())";
    assert_eq!(run(runtime, source), "2\n1\n1\n2");
    assert_eq!(run(runtime, &nested(source)), "2\n1\n1\n2");
}

fn plain_lines_call_across_a_list_destructuring(runtime: Runtime) {
    let source = "x = b()\n\
                  print(b());\n\
                  xs = [3, 4]\n\
                  [m, ...rest] = xs\n\
                  print(m);\n\
                  b = program() do 2 done\n\
                  print(x + 1)";
    assert_eq!(run(runtime, source), "2\n3\n3");
    assert_eq!(run(runtime, &nested(source)), "2\n3\n3");
}

conformance::suite!(Wasmtime Wamr Native;
    plain_lines_call_across_a_list_destructuring
    lines_above_the_first_function_call_it
    a_value_shadows_a_later_function_of_its_name
    a_function_calls_one_defined_after_a_statement
    a_later_function_shadows_an_outer_one
    a_later_function_shadows_a_prelude_one
    a_redefinition_leaves_earlier_functions_the_first_one
    a_redefinition_after_a_statement_replaces_what_follows
    mutual_recursion_crosses_several_statements
    functions_reading_values_call_across_statements);
