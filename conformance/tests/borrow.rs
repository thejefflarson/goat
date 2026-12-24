//! A leaf function borrows what it only reads (ADR 0004). These run the callers of one, steps by
//! the million, on each runtime, which must print the same lines and leave no heap object live.

use conformance::Runtime;
use conformance::run;

const NORM: &str = "norm = program(r) do r.v.x + r.w.x done
add = program(a, b) do a.x + b.x done\n";

fn a_tail_loop_of_millions_of_steps_lends_at_each_one(runtime: Runtime) {
    let src = format!(
        "{NORM}count = program(n, acc, r) do
  if n == 0 then acc else count(n - 1, acc + norm(r) + add(r.v, r.w), r) done
done
r = {{v: {{x: 1}}, w: {{x: 2}}}};
print(count(3000000, 0, r));
print(norm(r))"
    );
    assert_eq!(run(runtime, &src), "18000000\n3");
}

fn mutual_recursion_lends_at_each_step(runtime: Runtime) {
    let src = format!(
        "{NORM}even = program(n, acc, r) do
  if n == 0 then acc else odd(n - 1, acc + norm(r), r) done
done
odd = program(n, acc, r) do
  if n == 0 then acc else even(n - 1, acc - add(r.v, r.v), r) done
done
print(even(3000000, 0, {{v: {{x: 1}}, w: {{x: 2}}}}))"
    );
    assert_eq!(run(runtime, &src), "1500000");
}

fn a_loop_that_lends_records_it_has_just_built_holds_none_of_them(runtime: Runtime) {
    let src = format!(
        "{NORM}count = program(n, acc) do
  if n == 0 then acc else
    r = {{v: {{x: n}}, w: {{x: 1}}}}
    a = norm(r)
    b = add(r.v, {{x: 2}})
    count(n - 1, acc + a - b)
  done
done
print(count(200000, 0))"
    );
    assert_eq!(run(runtime, &src), "-200000");
}

conformance::suite!(Wasmtime Wamr Native; a_tail_loop_of_millions_of_steps_lends_at_each_one mutual_recursion_lends_at_each_step a_loop_that_lends_records_it_has_just_built_holds_none_of_them);
