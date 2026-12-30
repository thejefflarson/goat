//! A function borrows what it only reads or passes on (ADR 0004). These run the callers of such
//! functions on each runtime, which must print the same lines and leave no heap object live.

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

const WALKS: &str = "build = program(i, acc) do
  if i == 0 then acc else build(i - 1, link(i, acc)) done
done
total = program(xs, sum) do
  match xs do
    [x, ...later] then total(later, sum + x)
    [] then sum
  done
done
deep = program(xs) do
  match xs do
    [x, ...later] then x + deep(later)
    [] then 0
  done
done
tail_of = program(xs) do
  match xs do
    [x, ...later] then later
    [] then []
  done
done
skip = program(xs, sum) do
  match xs do
    [x, ...later] then skip(tail_of(later), sum + x)
    [] then sum
  done
done
";

fn walks_of_a_kept_list_lose_and_keep_no_cell(runtime: Runtime) {
    let src = format!(
        "{WALKS}round = program(n) do
  xs = build(100, [])
  doubled = change_each(xs, program(x) do x * 2 done)
  both = join(xs, doubled)
  total(both, 0) + total(xs, 0) + deep(xs) + skip(xs, 0) + total(tail_of(xs), 0) + n
done
rounds = program(n, sum) do
  if n == 0 then sum else rounds(n - 1, sum + round(n)) done
done
print(rounds(200, 0))"
    );
    assert_eq!(run(runtime, &src), "6579900");
}

fn an_early_return_and_a_match_with_shared_arms_keep_the_list(runtime: Runtime) {
    let src = format!(
        "{WALKS}first_over = program(xs, limit) do
  match xs do
    [x, ...later] then if x > limit then x else first_over(later, limit) done
    [] then 0
  done
done
xs = build(10, []);
print(first_over(xs, 3));
print(first_over(xs, 30));
print(total(xs, 0))"
    );
    assert_eq!(run(runtime, &src), "4\n0\n55");
}

fn tasks_walk_a_list_they_share(runtime: Runtime) {
    let src = format!(
        "{WALKS}xs = build(100, []);
work = program() do total(xs, 0) + deep(xs) + total(xs, 0) done
a = spawn(work)
b = spawn(work)
c = work()
print(unwrap(a.receive()) + unwrap(b.receive()) + c);
print(total(xs, 0))"
    );
    assert_eq!(run(runtime, &src), "45450\n5050");
}

fn a_list_sent_on_a_channel_is_walked_on_both_ends(runtime: Runtime) {
    let src = format!(
        "{WALKS}talk = channel()
xs = build(100, []);
talk.send(xs);
talk.send(xs);
a = talk.receive()
print(total(a, 0) + total(a, 0) + total(xs, 0));
print(total(talk.receive(), 0))"
    );
    assert_eq!(run(runtime, &src), "15150\n5050");
}

conformance::suite!(Wasmtime Wamr Native; a_tail_loop_of_millions_of_steps_lends_at_each_one mutual_recursion_lends_at_each_step a_loop_that_lends_records_it_has_just_built_holds_none_of_them walks_of_a_kept_list_lose_and_keep_no_cell an_early_return_and_a_match_with_shared_arms_keep_the_list tasks_walk_a_list_they_share a_list_sent_on_a_channel_is_walked_on_both_ends);
