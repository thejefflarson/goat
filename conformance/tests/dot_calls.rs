//! Dot calls end to end (ADR 0031): `r.f(a)` passes `r` first, through the
//! interpreter and through wasm.

use conformance::Runtime;
use conformance::run;

fn a_method_reads_its_record(runtime: Runtime) {
    let src = "ball = {x: 3, moved: program(self) do self.x + 1 done};\n\
               print(ball.moved())";
    assert_eq!(run(runtime, src), "4");
}

fn a_method_takes_arguments_after_the_record(runtime: Runtime) {
    let src = "ball = {x: 3, shifted: program(self, dx, dy) do self.x + dx * dy done};\n\
               print(ball.shifted(2, 5))";
    assert_eq!(run(runtime, src), "13");
}

fn a_method_on_a_nested_record_gets_the_nested_record(runtime: Runtime) {
    let src = "o = {inner: {x: 4, y: program(self) do self.x done}};\n\
               print(o.inner.y())";
    assert_eq!(run(runtime, src), "4");
}

fn a_spread_of_values_is_used_at_two_types(runtime: Runtime) {
    let src = "b = {id: program(v) do v done, n: 1};\n\
               a = {...b, k: 5};\n\
               print((a.id)(1));\n\
               print((a.id)(true))";
    assert_eq!(run(runtime, src), "1\ntrue");
}

fn a_parenthesised_projection_calls_without_the_record(runtime: Runtime) {
    let src = "r = {n: 2, f: program(x) do x * 10 done};\n\
               print((r.f)(4));\n\
               print(r.n)";
    assert_eq!(run(runtime, src), "40\n2");
}

fn a_dot_call_can_return_a_function_to_call_again(runtime: Runtime) {
    let src = "r = {n: 1, f: program(self, a) do program(b) do self.n + a + b done done};\n\
               print(r.f(10)(100))";
    assert_eq!(run(runtime, src), "111");
}

fn a_negated_dot_call(runtime: Runtime) {
    let src = "r = {n: 1, f: program(self, a) do self.n + a done};\n\
               print(-r.f(2))";
    assert_eq!(run(runtime, src), "-3");
}

fn a_take_calls_without_the_record(runtime: Runtime) {
    let src = "r = {n: 2, f: program(x) do x * 10 done};\n\
               print(r::f(4));\n\
               print(r.n)";
    assert_eq!(run(runtime, src), "40\n2");
}

fn a_record_of_tools_is_called_with_a_double_colon(runtime: Runtime) {
    let src = "math = {clamp: program(x, lo, hi) do if x < lo then lo else if x > hi then hi else x done done done,
                 double: program(n) do n * 2 done};\n\
               print(math::clamp(12, 0, 10));\n\
               print(math::double(5))";
    assert_eq!(run(runtime, src), "10\n10");
}

fn a_record_mixes_a_method_and_a_tool(runtime: Runtime) {
    let src = "ball = {pos: 1, x: program(self) do self.pos done,
                 clamp: program(v) do if v > 2 then 2 else v done done};\n\
               print(ball.x());\n\
               print(ball::clamp(3))";
    assert_eq!(run(runtime, src), "1\n2");
}

fn a_bare_take_is_a_function_value(runtime: Runtime) {
    let src = "r = {f: program(x) do x + 1 done};\n\
               g = r::f;\n\
               print(g(1))";
    assert_eq!(run(runtime, src), "2");
}

conformance::suite!(Wasmtime Native; a_method_reads_its_record a_method_takes_arguments_after_the_record a_method_on_a_nested_record_gets_the_nested_record a_spread_of_values_is_used_at_two_types a_parenthesised_projection_calls_without_the_record a_dot_call_can_return_a_function_to_call_again a_negated_dot_call a_take_calls_without_the_record a_record_of_tools_is_called_with_a_double_colon a_record_mixes_a_method_and_a_tool a_bare_take_is_a_function_value);
