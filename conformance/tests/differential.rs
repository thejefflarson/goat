//! Differential tests: every program runs through the MIR interpreter (the
//! oracle) and through the compiled wasm under wasmtime, and both must print
//! the same thing. Neither side may leave a heap object live.

use conformance::Runtime;
use std::fs;

use conformance::{agree_or_trap, run};

fn a_generalized_record_value_is_rematerialized_per_type(runtime: Runtime) {
    let at_two_types = "a = {x: 1, y: program(s) do s done};\n\
                        print((a.y)(2));\n\
                        print((a.y)(true))";
    assert_eq!(run(runtime, at_two_types), "2\ntrue");
    let self_typed = "a = {x: 1, y: program(self) do self.x done};\n\
                      print(a.y())";
    assert_eq!(run(runtime, self_typed), "1");
    let shared_function = "getx = program(r) do r.x done;\n\
                           a = {x: 1, y: getx};\n\
                           print(a::y(a))";
    assert_eq!(run(runtime, shared_function), "1");
}

fn a_generalized_value_is_read_at_each_of_its_types(runtime: Runtime) {
    let src = "pair = {f: program(s) do s done, n: 3};\n\
               print((pair.f)(pair.n));\n\
               print((pair.f)(false));\n\
               print((pair.f)(pair.n + 1))";
    assert_eq!(run(runtime, src), "3\nfalse\n4");
}

fn a_generalized_value_is_used_at_one_type_in_each_function(runtime: Runtime) {
    let src = "a = {y: program(s) do s done}\n\
               f = program(n) do (a.y)(n) done\n\
               g = program(b) do (a.y)(b) done\n\
               print(f(2));\n\
               print(g(true))";
    assert_eq!(run(runtime, src), "2\ntrue");
}

fn a_generalized_value_is_used_at_two_types_in_one_function(runtime: Runtime) {
    let src = "a = {y: program(s) do s done}\n\
               h = program(n) do print((a.y)(n)); print((a.y)(true)) done\n\
               h(2)";
    assert_eq!(run(runtime, src), "2\ntrue");
}

fn a_generalized_value_is_used_in_a_closure_inside_a_closure(runtime: Runtime) {
    let src = "a = {y: program(s) do s done}\n\
               outer = program(n) do\n\
                 inner = program(m) do (a.y)(m) + n done;\n\
                 print((a.y)(true));\n\
                 inner(1)\n\
               done\n\
               print(outer(2));\n\
               print((a.y)(false))";
    assert_eq!(run(runtime, src), "true\n3\nfalse");
}

fn a_generalized_value_keeps_the_variables_it_names(runtime: Runtime) {
    let src = "k = 5\n\
               a = {n: k, y: program(s) do s done}\n\
               f = program(z) do (a.y)(z) + a.n done\n\
               print(f(2));\n\
               print((a.y)(true))";
    assert_eq!(run(runtime, src), "7\ntrue");
}

fn arithmetic(runtime: Runtime) {
    assert_eq!(run(runtime, "1 + 2 * 3"), "7");
    assert_eq!(run(runtime, "(1 + 2) * 3"), "9");
    assert_eq!(run(runtime, "10 / 4"), "2.5");
}

fn numbers_print_without_exponent(runtime: Runtime) {
    assert_eq!(run(runtime, "1000000"), "1000000");
    assert_eq!(run(runtime, "123456789"), "123456789");
    assert_eq!(run(runtime, "0.5"), "0.5");
    assert_eq!(run(runtime, "0.1 + 0.2"), "0.3");
}

fn booleans(runtime: Runtime) {
    assert_eq!(run(runtime, "1 < 2"), "true");
    assert_eq!(run(runtime, "3 < 2"), "false");
    assert_eq!(run(runtime, "x = 5  x < 10"), "true");
}

fn let_bindings(runtime: Runtime) {
    assert_eq!(run(runtime, "a = 2  b = 3  a + b"), "5");
}

fn functions_and_recursion(runtime: Runtime) {
    assert_eq!(
        run(runtime, "add = program(a, b) do a + b done  add(20, 22)"),
        "42"
    );
    let fib = "fib = program(n) do if n < 2 then n else fib(n - 1) + fib(n - 2) done done fib(10)";
    assert_eq!(run(runtime, fib), "55");
}

fn higher_order_functions(runtime: Runtime) {
    let src = "apply = program(f, x) do f(x) done \
               double = program(n) do n * 2 done \
               apply(double, 21)";
    assert_eq!(run(runtime, src), "42");
}

fn identifier_may_start_with_a_keyword(runtime: Runtime) {
    assert_eq!(
        run(runtime, "double = program(n) do n * 2 done  double(21)"),
        "42"
    );
}

fn mutual_recursion_either_order(runtime: Runtime) {
    let even_first = "is_even = program(n) do if n < 1 then true else is_odd(n - 1) done done \
                      is_odd = program(n) do if n < 1 then false else is_even(n - 1) done done \
                      is_even(10)";
    let odd_first = "is_odd = program(n) do if n < 1 then false else is_even(n - 1) done done \
                     is_even = program(n) do if n < 1 then true else is_odd(n - 1) done done \
                     is_even(7)";
    assert_eq!(run(runtime, even_first), "true");
    assert_eq!(run(runtime, odd_first), "false");
}

fn a_value_between_group_members_does_not_pin_them(runtime: Runtime) {
    let value_between = "show = program(x) do describe(x) done \
                         n = show(5) \
                         describe = program(x) do x done \
                         print(n); \
                         print(describe(\"hi\"));";
    let value_after = "show = program(x) do describe(x) done \
                       describe = program(x) do x done \
                       n = show(5) \
                       print(n); \
                       print(describe(\"hi\"));";
    assert_eq!(run(runtime, value_between), "5\nhi");
    assert_eq!(run(runtime, value_after), "5\nhi");
}

fn shadowing_value_binding(runtime: Runtime) {
    assert_eq!(run(runtime, "score = 1  score = score + 1  score"), "2");
}

fn long_operator_chain(runtime: Runtime) {
    assert_eq!(run(runtime, &vec!["1"; 200].join(" + ")), "200");
}

/// The most terms the checker admits in one chain.
const MAX_CHAIN: usize = 256;

fn an_operator_chain_at_the_depth_limit_runs(runtime: Runtime) {
    assert_eq!(
        run(runtime, &vec!["1"; MAX_CHAIN].join(" + ")),
        MAX_CHAIN.to_string()
    );
    let minus = format!("1000 - {}", vec!["1"; MAX_CHAIN - 1].join(" - "));
    assert_eq!(run(runtime, &minus), (1000 - (MAX_CHAIN - 1)).to_string());
    let floats = vec!["0.5"; MAX_CHAIN].join(" + ");
    assert_eq!(run(runtime, &floats), (MAX_CHAIN as f64 / 2.0).to_string());
    let compared = format!("{} < 1000", vec!["1"; MAX_CHAIN - 1].join(" + "));
    assert_eq!(run(runtime, &compared), "true");
}

/// A call counts for two of the checker's depth, so half as many fit.
const CALLS: usize = MAX_CHAIN / 2 - 2;

fn a_chain_of_effects_runs_in_source_order(runtime: Runtime) {
    let calls: Vec<String> = (0..CALLS).map(|n| format!("p({n})")).collect();
    let expected: Vec<String> = (0..CALLS).map(|n| n.to_string()).collect();
    let src = format!("p = program(n) do print(n); n done {}", calls.join(" - "));
    let sum = -((CALLS * (CALLS - 1) / 2) as i64);
    assert_eq!(
        run(runtime, &src),
        format!("{}\n{sum}", expected.join("\n"))
    );
}

fn boolean_chains_at_the_depth_limit_short_circuit(runtime: Runtime) {
    let terms = |n: usize| -> Vec<String> { (0..n).map(|i| format!("f({i})")).collect() };
    let printed = |upto: usize, last: &str| {
        let lines: Vec<String> = (0..=upto).map(|n| n.to_string()).collect();
        format!("{}\n{last}", lines.join("\n"))
    };
    let and = format!(
        "f = program(n) do print(n); n < 100 done {}",
        terms(CALLS).join(" and ")
    );
    assert_eq!(run(runtime, &and), printed(100, "false"));
    let or = format!(
        "f = program(n) do print(n); n >= 100 done {}",
        terms(CALLS).join(" or ")
    );
    assert_eq!(run(runtime, &or), printed(100, "true"));
    assert_eq!(run(runtime, &vec!["true"; MAX_CHAIN].join(" and ")), "true");
    assert_eq!(
        run(runtime, &vec!["false"; MAX_CHAIN].join(" or ")),
        "false"
    );
    assert_eq!(
        run(runtime, &format!("{}true", "not ".repeat(MAX_CHAIN - 1))),
        "false"
    );
}

fn a_chain_traps_where_its_arithmetic_does(runtime: Runtime) {
    let ones = vec!["1"; MAX_CHAIN - 1].join(" + ");
    agree_or_trap(runtime, &format!("9223372036854775807 + {ones}"));
    let zero = format!("{} // 0", vec!["1"; MAX_CHAIN - 1].join(" // "));
    agree_or_trap(runtime, &zero);
}

fn deep_tail_recursion_runs_in_constant_stack(runtime: Runtime) {
    let src = "sum = program(n, acc) do if n < 1 then acc else sum(n - 1, acc + n) done done \
               sum(1000000, 0)";
    assert_eq!(run(runtime, src), "500000500000");
}

fn records(runtime: Runtime) {
    assert_eq!(run(runtime, "p = {x: 1, y: 2}  p.x + p.y"), "3");
    let nested = "line = {from: {x: 1, y: 2}, to: {x: 3, y: 4}}  line.to.x + line.from.y";
    assert_eq!(run(runtime, nested), "5");
    let getx = "getx = program(p) do p.x done  \
                getx({x: 1, y: 2}) + getx({a: 0, x: 9, z: true})";
    assert_eq!(run(runtime, getx), "10");
    assert_eq!(run(runtime, "p = {x: 1}"), "{x: 1}");
}

fn multi_field_record(runtime: Runtime) {
    assert_eq!(run(runtime, "p = {a: 1, b: 2, c: 3}  p.a + p.b * p.c"), "7");
}

fn deeply_nested_record(runtime: Runtime) {
    let src = "line = {from: {x: 1, y: 2}, to: {x: 10, y: 20}} \
               line.to.x - line.from.x + line.to.y - line.from.y";
    assert_eq!(run(runtime, src), "27");
}

fn row_polymorphic_field_access(runtime: Runtime) {
    let src = "sum = program(p) do p.x + p.y done \
               sum({x: 1, y: 2}) + sum({x: 3, y: 4, z: 5, w: 6})";
    assert_eq!(run(runtime, src), "10");
}

fn curried_capture(runtime: Runtime) {
    assert_eq!(
        run(
            runtime,
            "add = program(a) do program(b) do a + b done done  add(1)(2)"
        ),
        "3"
    );
}

fn recursive_closure_capturing_an_outer_parameter(runtime: Runtime) {
    let src = "outer = program(n) do \
                 go = program(k) do if k < 1 then 0 else n + go(k - 1) done done \
                 go(3) \
               done \
               outer(10)";
    assert_eq!(run(runtime, src), "30");
}

fn capturing_closures_through_a_polymorphic_apply(runtime: Runtime) {
    let src = "apply = program(f, x) do f(x) done \
               n = 10 \
               t = true \
               addn = program(x) do x + n done \
               pick = program(b) do if t then b else false done done \
               if apply(pick, true) then apply(addn, 1) else 0 done";
    assert_eq!(run(runtime, src), "11");
}

fn record_of_capturing_functions(runtime: Runtime) {
    let src = "k = 10 \
               r = {f: program(x) do x + k done, g: program(x) do x * k done}; \
               (r.f)(3) + (r.g)(2)";
    assert_eq!(run(runtime, src), "33");
}

fn closures_capture_closures_and_records(runtime: Runtime) {
    let twice = "double = program(n) do n * 2 done \
                 twice = program(f) do program(x) do f(f(x)) done done \
                 twice(double)(5)";
    assert_eq!(run(runtime, twice), "20");
    let record = "p = {x: 1, y: 2}  f = program(z) do p.x + p.y + z done  f(3) + f(4)";
    assert_eq!(run(runtime, record), "13");
}

fn mutual_recursion_spans_a_destructure(runtime: Runtime) {
    let src = "even = program(n) do if n < 1 then true else odd(n - 1) done done \
               {a} = {a: 1} \
               odd = program(n) do if n < 1 then false else even(n - 1) done done \
               even(10)";
    assert_eq!(run(runtime, src), "true");
}

fn nested_mutual_recursion_with_captures(runtime: Runtime) {
    let src = "outer = program(m) do \
                 is_even = program(n) do if n < m then true else is_odd(n - m) done done \
                 is_odd = program(n) do if n < m then false else is_even(n - m) done done \
                 is_even(10) \
               done \
               outer(1)";
    assert_eq!(run(runtime, src), "true");
}

fn returned_closure_ignoring_its_parameter(runtime: Runtime) {
    let src = "mk = program(a) do program(b) do a + (6) done done \
               m = mk(2) \
               0 + (m(9))";
    assert_eq!(run(runtime, src), "8");
}

fn returned_closure_capturing_nothing(runtime: Runtime) {
    let src = "mk = program(a) do program(b) do b done done \
               m = mk(2) \
               0 + (m(9))";
    assert_eq!(run(runtime, src), "9");
}

fn returned_closure_ignoring_its_parameter_and_capturing_nothing(runtime: Runtime) {
    let src = "mk = program(a) do program(b) do 7 done done \
               m = mk(2) \
               0 + (m(9))";
    assert_eq!(run(runtime, src), "7");
}

fn recursive_closure_capturing_nothing(runtime: Runtime) {
    let src = "outer = program(a) do \
                 count = program(k) do if k < 1 then 0 else 1 + count(k - 1) done done \
                 count \
               done \
               m = outer(5) \
               0 + (m(4))";
    assert_eq!(run(runtime, src), "4");
}

fn ignored_parameter_closures_through_apply(runtime: Runtime) {
    let src = "apply = program(f, x) do f(x) done \
               n = 10 \
               const = program(x) do n done \
               apply(const, 1) + apply(program(y) do 3 done, true)";
    assert_eq!(run(runtime, src), "13");
}

fn polymorphic_value_binding_captured_by_a_closure(runtime: Runtime) {
    let src = "mk = program(a) do program(b) do b done done \
               m = mk(2) \
               g = program(x) do m(x) + 1 done \
               g(4)";
    assert_eq!(run(runtime, src), "5");
}

fn anonymous_closures_ignoring_their_parameter(runtime: Runtime) {
    let src = "mk = program(a) do program(b) do program(c) do a done done done \
               0 + (mk(4)(5)(6))";
    assert_eq!(run(runtime, src), "4");
}

fn examples_print_the_expected_output(runtime: Runtime) {
    for (file, expected) in [
        ("fib.goat", "55"),
        ("higher_order.goat", "42"),
        ("records.goat", "7"),
        ("closures.goat", "15"),
        ("fn_keyword.goat", "6"),
        ("closure_shapes.goat", "77"),
        ("hello.goat", "hello, world"),
        ("lists.goat", "15"),
        ("spread.goat", "25"),
        ("spread_update.goat", "27"),
        ("methods.goat", "39"),
        (
            "dict.goat",
            "3\ntrue\n[\"ana\", \"cy\"]\n[3, 5, 1]\nana\nbo\ncy\n[\"three\", \"two\", \"one\"]\n6",
        ),
        ("toolbox.goat", "20"),
        ("list_literals.goat", "29"),
        (
            "loops.goat",
            "hello\nhello\n1\n4\n9\n16\n25\nfalse\nfalse\ntrue\n2\n4\n6\n5\n10\n15",
        ),
        (
            "stdlib.goat",
            "[1, 4, 7, 9]\n[8, 14, 18]\n9\n4\n[7, 1, 9, 4, 5, 6, 0]\n[9, 7, 4, 1]\n1\n4\n7\n9\ntrue\nfalse\n26",
        ),
        (
            "constraints.goat",
            "{x: 21, y: 42}\n[true, true, false]\ntrue",
        ),
        (
            "ordering.goat",
            "true\nfalse\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\nfalse\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\ndone",
        ),
    ] {
        let path = format!("{}/../examples/{file}", env!("CARGO_MANIFEST_DIR"));
        let src = fs::read_to_string(&path).unwrap();
        assert_eq!(run(runtime, &src), expected, "{file}");
    }
}

fn string_literals_print_verbatim(runtime: Runtime) {
    assert_eq!(run(runtime, "\"hello\""), "hello");
    assert_eq!(run(runtime, "s = \"hi\"\ns"), "hi");
    assert_eq!(run(runtime, "\"a\\nb\\tc\""), "a\nb\tc");
    assert_eq!(run(runtime, "\"\""), "");
}

const LENGTH: &str = "length = program(xs) do match xs do Empty then 0 \
                      Link(first, rest) then 1 + length(rest) done done ";

fn nullary_tags_pick_an_arm(runtime: Runtime) {
    let pick =
        "tag Abc = A | B | C f = program(s) do match s do A then 1 B then 2 else 3 done done ";
    assert_eq!(run(runtime, &format!("{pick} f(A)")), "1");
    assert_eq!(run(runtime, &format!("{pick} f(B)")), "2");
    assert_eq!(run(runtime, &format!("{pick} f(C)")), "3");
}

fn a_tag_carries_a_payload(runtime: Runtime) {
    assert_eq!(
        run(
            runtime,
            "tag Ring(_) match Ring(5) do Ring(r) then r * r else 0 done"
        ),
        "25"
    );
    let src = "tag Ring(_) | Slab(_) area = program(s) do match s do Ring(r) then 3 * r * r \
               Slab(w, h) then w * h done done \
               area(Ring(2)) + area(Slab(3, 4))";
    assert_eq!(run(runtime, src), "24");
}

fn length_of_a_list(runtime: Runtime) {
    assert_eq!(run(runtime, &format!("{LENGTH} length(Empty)")), "0");
    assert_eq!(
        run(
            runtime,
            &format!("{LENGTH} length(Link(1, Link(2, Link(3, Empty))))")
        ),
        "3"
    );
}

fn size_of_a_tree(runtime: Runtime) {
    let src = "tag Tree = Leaf | Node(_) size = program(t) do match t do Leaf then 1 \
               Node(l, r) then size(l) + size(r) done done \
               size(Node(Node(Leaf, Leaf), Node(Leaf, Node(Leaf, Leaf))))";
    assert_eq!(run(runtime, src), "5");
}

fn map_over_a_list_shares_nothing_it_should_not(runtime: Runtime) {
    let src = "map = program(f, xs) do match xs do Empty then Empty \
               Link(x, rest) then Link(f(x), map(f, rest)) done done \
               total = program(xs) do match xs do Empty then 0 \
               Link(x, rest) then x + total(rest) done done \
               xs = Link(1, Link(2, Link(3, Empty))) \
               double = program(n) do n * 2 done \
               total(map(double, xs)) + total(xs)";
    assert_eq!(run(runtime, src), "18");
}

fn a_closure_captures_a_pattern_binder(runtime: Runtime) {
    let src = "tag Box(_) f = program(x) do match x do Box(n) then program(k) do n + k done done done \
               add = f(Box(10)) \
               add(5)";
    assert_eq!(run(runtime, src), "15");
}

fn a_multi_field_payload_drops_every_field(runtime: Runtime) {
    let src = "tag Pair(_) f = program(t) do match t do Pair(a, b) then 1 done done \
               f(Pair(Link(1, Empty), Link(2, Link(3, Empty))))";
    assert_eq!(run(runtime, src), "1");
}

fn a_million_link_chain_is_dropped_in_constant_stack(runtime: Runtime) {
    let src = "build = program(n, acc) do \
                 if n < 1 then acc else build(n - 1, Link(n, acc)) done done \
               consume = program(t) do 0 done \
               consume(build(1000000, Empty))";
    assert_eq!(run(runtime, src), "0");
}

fn a_million_link_list_is_counted_and_then_dropped(runtime: Runtime) {
    let src = "build = program(n, acc) do \
                 if n < 1 then acc else build(n - 1, Link(n, acc)) done done \
               count = program(xs, n) do match xs do Empty then n \
                 Link(first, rest) then count(rest, n + 1) done done \
               count(build(1000000, Empty), 0)";
    assert_eq!(run(runtime, src), "1000000");
}

fn a_deep_left_leaning_tree_is_dropped_in_constant_stack(runtime: Runtime) {
    let src = "tag Tree = Node(_) | Leaf grow = program(n, t) do \
                 if n < 1 then t else grow(n - 1, Node(t, Leaf)) done done \
               consume = program(t) do 0 done \
               consume(grow(500000, Leaf))";
    assert_eq!(run(runtime, src), "0");
}

fn a_chain_through_a_second_type_is_dropped_in_constant_stack(runtime: Runtime) {
    let src = "tag Tree = Node(_) | Leaf tag Seq = Cons(_) | Nil grow = program(n, t) do \
                 if n < 1 then t else grow(n - 1, Node(Cons(t, Nil))) done done \
               consume = program(t) do 0 done \
               consume(grow(200000, Leaf))";
    assert_eq!(run(runtime, src), "0");
}

fn a_chain_through_records_and_closures_is_dropped_in_constant_stack(runtime: Runtime) {
    let src = "tag Chain = Wrap(_) | Stop grow = program(n, t) do if n < 1 then t \
               else grow(n - 1, Wrap({a: t, b: program(x) do x done})) done done \
               consume = program(t) do 0 done \
               consume(grow(100000, Stop))";
    assert_eq!(run(runtime, src), "0");
    let closures = "chain = program(n, f) do \
                      if n < 1 then f else chain(n - 1, program(x) do f(x) + 1 done) done done \
                    chain(200000, program(x) do x done)";
    assert_eq!(run(runtime, closures), "<function>");
}

fn variants_hold_closures_strings_records_and_other_variants(runtime: Runtime) {
    let apply = "tag Fn(_) apply = program(c, x) do match c do Fn(f) then f(x) done done \
                 apply(Fn(program(n) do n * 3 done), 4)";
    assert_eq!(run(runtime, apply), "12");
    assert_eq!(
        run(
            runtime,
            "tag Name(_) g = program(x) do match x do Name(s) then s done done g(Name(\"hi\"))"
        ),
        "hi"
    );
    let point =
        "tag Pt(_) g = program(x) do match x do Pt(p) then p.a + p.b done done g(Pt({a: 1, b: 2}))";
    assert_eq!(run(runtime, point), "3");
    let nested = format!("{LENGTH} length(Link(Link(1, Empty), Link(Link(2, Empty), Empty)))");
    assert_eq!(run(runtime, &nested), "2");
}

fn two_types_may_refer_to_each_other(runtime: Runtime) {
    let src = "tag Tree = Leaf | Node(_) tag Seq = Nil | Cons(_) len_t = program(t) do match t do Leaf then 0 Node(f) then 1 + len_f(f) done done \
               len_f = program(f) do match f do Nil then 0 \
                 Cons(t, r) then len_t(t) + len_f(r) done done \
               len_t(Node(Cons(Node(Nil), Cons(Leaf, Nil))))";
    assert_eq!(run(runtime, src), "2");
}

fn a_list_changes_its_element_type_through_map(runtime: Runtime) {
    let src = "map = program(f, xs) do match xs do Empty then Empty \
               Link(x, r) then Link(f(x), map(f, r)) done done \
               anytrue = program(xs) do match xs do Empty then false \
                 Link(x, r) then if x then true else anytrue(r) done done done \
               anytrue(map(program(n) do n < 2 done, Link(1, Link(2, Empty))))";
    assert_eq!(run(runtime, src), "true");
}

fn tags_flow_through_branches_and_nested_matches(runtime: Runtime) {
    let pick = "tag Ab = A(_) | B(_) pick = program(b) do if b then A(1) else B(2) done done \
                f = program(x) do match x do A(n) then n B(n) then n * 10 done done \
                f(pick(true)) + f(pick(false))";
    assert_eq!(run(runtime, pick), "21");
    let nested = "tag Aq = A | Q tag Bc = B | C f = program(x) do match (match x do A then B else C done) do \
                  B then 1 C then 2 done done f(A) + f(Q)";
    assert_eq!(run(runtime, nested), "3");
    let shadow = "tag Pair(_) f = program(x) do match x do Pair(a, b) then \
                  match a do Pair(a, c) then a + b + c done done done f(Pair(Pair(1, 2), 3))";
    assert_eq!(run(runtime, shadow), "6");
}

fn a_tail_call_in_an_arm_runs_in_constant_stack(runtime: Runtime) {
    let src = "go = program(xs, acc) do match xs do Empty then acc \
               Link(x, r) then go(r, acc + x) done done \
               build = program(n, acc) do \
                 if n < 1 then acc else build(n - 1, Link(n, acc)) done done \
               go(build(100000, Empty), 0)";
    assert_eq!(run(runtime, src), "5000050000");
}

fn a_tag_bound_once_and_matched_at_two_widths_still_runs(runtime: Runtime) {
    let src = "s = Tick(5) \
               narrow = program(v) do match v do Tick(r) then r done done \
               wide = program(v) do match v do Tick(r) then r PointerUp(p) then p.x done done \
               narrow(s) + wide(s)";
    assert_eq!(run(runtime, src), "10");
}

fn spread_adds_and_overrides_fields(runtime: Runtime) {
    assert_eq!(run(runtime, "p = {x: 1} q = {...p, y: 2} q.x + q.y"), "3");
    assert_eq!(
        run(runtime, "p = {x: 1, y: 2} q = {...p, x: 10} q.x + q.y"),
        "12"
    );
    assert_eq!(run(runtime, "p = {x: 1} {...p}.x"), "1");
}

fn spread_in_a_function_over_records_of_different_shapes(runtime: Runtime) {
    let src = "bump = program(m) do {...m, x: m.x + 1} done \
               a = bump({x: 1, y: 10}) \
               b = bump(bump({x: 5, z: true})) \
               a.x + a.y + b.x";
    assert_eq!(run(runtime, src), "19");
}

fn spread_over_an_unknown_record_updates_or_extends(runtime: Runtime) {
    let src = "retag = program(m) do {...m, x: 1} done \
               a = retag({x: 7, y: 2}) \
               b = retag({y: 3}) \
               a.x + a.y + b.x + b.y";
    assert_eq!(run(runtime, src), "7");
}

fn spread_copies_heap_fields_and_the_original_survives(runtime: Runtime) {
    let src = "p = {name: \"goat\", tags: {a: 1}, n: 1} \
               q = {...p, n: 2} \
               r = {...q, name: \"kid\"} \
               p.name";
    assert_eq!(run(runtime, src), "goat");
    let both = "p = {name: \"goat\", n: 1} q = {...p, n: 2} q.name";
    assert_eq!(run(runtime, both), "goat");
    let nested = "p = {inner: {v: 1}, n: 1} q = {...p, n: 2} q.inner.v + p.n + q.n";
    assert_eq!(run(runtime, nested), "4");
}

fn spread_of_a_call_and_of_a_captured_record(runtime: Runtime) {
    let src = "mk = program(n) do {x: n, y: n * 2} done \
               q = {...mk(3), x: 0} \
               q.x + q.y";
    assert_eq!(run(runtime, src), "6");
    let closure = "p = {x: 2} f = program(k) do {...p, x: p.x + k} done f(5).x + f(1).x";
    assert_eq!(run(runtime, closure), "10");
}

fn spread_update_in_a_loop(runtime: Runtime) {
    let src = "step = program(s) do {...s, n: s.n - 1, acc: s.acc + s.n} done \
               go = program(s) do if s.n < 1 then s.acc else go(step(s)) done done \
               go({n: 100, acc: 0, label: \"sum\"})";
    assert_eq!(run(runtime, src), "5050");
}

fn spread_of_a_record_that_is_still_live_leaves_it_intact(runtime: Runtime) {
    let src = "p = {x: 1, y: 2, s: \"hi\"} \
               q = {...p, x: 10} \
               r = {...p, y: 20} \
               s = {...q, y: q.x + r.y} \
               p.x + p.y + q.x + q.y + r.x + r.y + s.y";
    assert_eq!(run(runtime, src), "66");
    let closure = "p = {n: 1, kind: \"t\"} \
                   bump = program(m) do {...m, n: m.n + p.n} done \
                   a = bump(p) b = bump(bump(p)) \
                   p.n * 100 + a.n * 10 + b.n";
    assert_eq!(run(runtime, closure), "123");
}

#[test]
fn a_spread_loop_over_a_dead_record_allocates_the_same_however_long_it_runs() {
    let allocations = |n: u32| {
        let src = format!(
            "step = program(s) do {{...s, n: s.n - 1, acc: s.acc + s.n}} done \
             go = program(s) do if s.n < 1 then s.acc else go(step(s)) done done \
             go({{n: {n}, acc: 0, kind: 1}})"
        );
        let checked = goat_testkit::turtle::check(&src).expect("type-checks");
        let program = goat_mir::mono(&checked).expect("monomorphizes");
        let outcome = goat_mir::interp::run(&program).expect("runs");
        assert_eq!(outcome.live_allocations, 0);
        outcome.allocations
    };
    assert_eq!(allocations(10), allocations(1000));
}

fn chained_spreads_reuse_and_free_every_field(runtime: Runtime) {
    let src = "step = program(m) do {...m, n: m.n + 1, name: m.name, inner: {...m.inner, v: m.inner.v * 2}} done \
               go = program(m, k) do if k < 1 then m else go(step(m), k - 1) done done \
               r = go({n: 0, name: \"goat\", inner: {v: 1, w: \"w\"}}, 10) \
               r.n * 10000 + r.inner.v + 0";
    assert_eq!(run(runtime, src), "101024");
}

fn destructuring_binds_fields(runtime: Runtime) {
    assert_eq!(
        run(runtime, "point = {x: 3, y: 4} {x, y} = point x * x + y * y"),
        "25"
    );
    assert_eq!(run(runtime, "{x, y} = {x: 3, y: 4, z: 5} x + y"), "7");
    assert_eq!(
        run(runtime, "{name} = {name: \"goat\", age: 3} name"),
        "goat"
    );
    assert_eq!(run(runtime, "{x} = {x: 1} {x} = {x: x + 1} x"), "2");
}

fn destructuring_parameters(runtime: Runtime) {
    let norm = "norm = program({x, y}) do x * x + y * y done norm({y: 4, x: 3})";
    assert_eq!(run(runtime, norm), "25");
    let mixed = "f = program(a, {x, y}, b) do a + x * y + b done f(1, {x: 2, y: 3, z: 0}, 4)";
    assert_eq!(run(runtime, mixed), "11");
    let closure = "add = program({x}) do program({y}) do x + y done done add({x: 1})({y: 2})";
    assert_eq!(run(runtime, closure), "3");
    let strings = "first = program({name}) do name done first({name: \"goat\", n: 1})";
    assert_eq!(run(runtime, strings), "goat");
}

fn rest_binds_the_record_without_the_named_fields(runtime: Runtime) {
    assert_eq!(
        run(runtime, "{x, ...rest} = {x: 1, y: 2, z: 3} rest.y + rest.z"),
        "5"
    );
    assert_eq!(
        run(runtime, "{x, y, ...rest} = {x: 1, y: 2, z: 3} rest.z"),
        "3"
    );
    assert_eq!(run(runtime, "{...rest} = {x: 1} rest.x"), "1");
    let heap = "{id, ...rest} = {id: \"a\", name: \"goat\", pals: {n: 1}} rest.name";
    assert_eq!(run(runtime, heap), "goat");
    let param = "drop = program({x, ...r}) do r done \
                 a = drop({x: 1, y: 7}) \
                 b = drop({x: true, y: 8, z: 9}) \
                 a.y + b.y + b.z";
    assert_eq!(run(runtime, param), "24");
    let unused = "{x, ...rest} = {x: \"gone\", y: \"kept\"} x";
    assert_eq!(run(runtime, unused), "gone");
}

fn rest_and_spread_round_trip(runtime: Runtime) {
    let src = "{x, ...rest} = {x: 1, y: 2} back = {...rest, x: 10} back.x + back.y";
    assert_eq!(run(runtime, src), "12");
}

fn spread_and_destructuring_beside_variants(runtime: Runtime) {
    let src = "tag Ring(_) | Square(_) area = program({shape, scale}) do \
                 match shape do Ring(r) then r * r * scale Square(w) then w * w * scale done done \
               cfg = {shape: Ring(2), scale: 3} \
               big = {...cfg, shape: Square(5)} \
               area(cfg) + area(big)";
    assert_eq!(run(runtime, src), "87");
    let positional = "tag Box(_) {kind, ...r} = {kind: Box(1), n: 2} \
                      match kind do Box(a) then a + r.n done";
    assert_eq!(run(runtime, positional), "3");
}

const SUM: &str = "sum = program(xs) do match xs do [] then 0 \
                   [first, ...rest] then first + sum(rest) done done ";

fn list_literals_build_lists(runtime: Runtime) {
    assert_eq!(run(runtime, &format!("{SUM} sum([])")), "0");
    assert_eq!(run(runtime, &format!("{SUM} sum([7])")), "7");
    assert_eq!(run(runtime, &format!("{SUM} sum([1, 2, 3, 4, 5])")), "15");
    assert_eq!(run(runtime, &format!("{SUM} sum([1, 2, 3,])")), "6");
    assert_eq!(
        run(runtime, &format!("{SUM} n = 4 sum([n, n * 2, n + 1])")),
        "17"
    );
}

fn list_literals_are_the_link_and_empty_tags(runtime: Runtime) {
    let src = format!("{LENGTH} length([1, 2, 3]) + length(Link(1, Link(2, [])))");
    assert_eq!(run(runtime, &src), "5");
    assert_eq!(run(runtime, &format!("{SUM} sum(Link(1, [2, 3]))")), "6");
}

fn nested_and_heap_lists_drop_cleanly(runtime: Runtime) {
    let total = "total = program(xss) do match xss do [] then 0 \
                 [xs, ...more] then sum(xs) + total(more) done done ";
    assert_eq!(
        run(
            runtime,
            &format!("{SUM} {total} total([[1, 2], [], [3, 4, 5]])")
        ),
        "15"
    );
    let words = "len = program(xs) do match xs do [] then 0 \
                 [w, ...more] then 1 + len(more) done done \
                 len([\"a\", \"b\", \"c\"])";
    assert_eq!(run(runtime, words), "3");
}

fn fixed_length_list_patterns(runtime: Runtime) {
    let src = "f = program(xs) do match xs do \
                 [a, b] then a * 100 + b \
                 [a] then a \
                 [] then 0 \
                 [a, ...rest] then 7 \
               done done \
               f([1, 2]) + f([5]) + f([]) + f([1, 2, 3])";
    assert_eq!(run(runtime, src), "114");
}

fn a_list_pattern_with_an_else(runtime: Runtime) {
    let src = "f = program(xs) do match xs do [a, b] then a + b else 0 done done \
               f([1, 2]) + f([1]) + f([1, 2, 3]) + f([])";
    assert_eq!(run(runtime, src), "3");
}

fn a_rest_pattern_alone_matches_anything(runtime: Runtime) {
    let src = format!(
        "{LENGTH} f = program(xs) do match xs do [] then 0 [...all] then length(all) done done \
         f([4, 5, 6]) + f([])"
    );
    assert_eq!(run(runtime, &src), "3");
}

fn a_list_pattern_matches_a_computed_scrutinee(runtime: Runtime) {
    let src = format!("{SUM} match [1, 2, 3] do [] then 0 [a, ...rest] then a + sum(rest) done");
    assert_eq!(run(runtime, &src), "6");
}

fn list_destructuring_and_parameters(runtime: Runtime) {
    assert_eq!(run(runtime, "[a, b] = [3, 4] a * b"), "12");
    assert_eq!(run(runtime, "a = 1 b = 2 [a, b] = [b, a] a * 10 + b"), "21");
    assert_eq!(run(runtime, "[first, ...rest] = [3, 4, 5] first"), "3");
    let rest = format!("{SUM} [first, ...rest] = [3, 4, 5] sum(rest)");
    assert_eq!(run(runtime, &rest), "9");
    assert_eq!(
        run(
            runtime,
            "second = program(xs) do match xs do [a, b] then b else 0 done done second([8, 9])"
        ),
        "9"
    );
}

fn list_patterns_close_over_their_bindings(runtime: Runtime) {
    let src = "adder = program(xs) do match xs do \
                 [n, ...rest] then program(k) do n + k done \
                 [] then program(k) do k done \
               done done \
               adder([10, 20])(5) + adder([])(1)";
    assert_eq!(run(runtime, src), "16");
}

fn a_semicolon_runs_one_thing_then_the_next(runtime: Runtime) {
    assert_eq!(run(runtime, "print(1); print(2); 3"), "1\n2\n3");
    assert_eq!(run(runtime, "print(1); print(2);"), "1\n2");
    assert_eq!(run(runtime, "x = 5; print(x); x + 1"), "5\n6");
    assert_eq!(
        run(runtime, "f = program(n) do print(n); n * 2 done f(1); f(2)"),
        "1\n2\n4"
    );
}

fn a_semicolon_settles_the_postfix_call_ambiguity(runtime: Runtime) {
    assert_eq!(run(runtime, "print(1); (2)"), "1\n2");
    assert_eq!(run(runtime, "print(1); -2"), "1\n-2");
    assert_eq!(run(runtime, "f = program(n) do n done f(7); (8)"), "8");
}

fn a_discarded_heap_value_is_freed(runtime: Runtime) {
    assert_eq!(run(runtime, "[1, 2, 3]; \"kept\""), "kept");
    assert_eq!(run(runtime, "{a: [1], b: \"s\"}; Link(1, Empty); 4"), "4");
    assert_eq!(
        run(runtime, "name = \"goat\"; print(name); name"),
        "goat\ngoat"
    );
}

const LOUD: &str = "loud = program(b) do print(\"loud\"); b done ";

fn and_and_or_skip_their_right_side_when_the_left_decides(runtime: Runtime) {
    assert_eq!(
        run(runtime, &format!("{LOUD} false and loud(true)")),
        "false"
    );
    assert_eq!(run(runtime, &format!("{LOUD} true or loud(false)")), "true");
    assert_eq!(
        run(runtime, &format!("{LOUD} true and loud(false)")),
        "loud\nfalse"
    );
    assert_eq!(
        run(runtime, &format!("{LOUD} false or loud(true)")),
        "loud\ntrue"
    );
    assert_eq!(
        run(
            runtime,
            &format!("{LOUD} loud(false) and loud(true) or loud(true)")
        ),
        "loud\nloud\ntrue"
    );
}

fn boolean_operators_follow_their_precedence(runtime: Runtime) {
    assert_eq!(run(runtime, "true or false and false"), "true");
    assert_eq!(run(runtime, "(true or false) and false"), "false");
    assert_eq!(run(runtime, "not false and false"), "false");
    assert_eq!(run(runtime, "not (false and false)"), "true");
    assert_eq!(run(runtime, "not 1 == 2"), "true");
    assert_eq!(run(runtime, "not 1 < 2 == false"), "true");
    assert_eq!(run(runtime, "1 < 2 and 2 < 3 and not 3 < 2"), "true");
    assert_eq!(run(runtime, "not not true"), "true");
    assert_eq!(run(runtime, "x = 4  x > 1 and x < 10 or x == 100"), "true");
}

fn repeat_runs_its_body_n_times(runtime: Runtime) {
    assert_eq!(
        run(runtime, "repeat 3 times do print(\"hi\") done"),
        "hi\nhi\nhi"
    );
    assert_eq!(run(runtime, "repeat 0 times do print(\"hi\") done; 1"), "1");
    assert_eq!(
        run(runtime, "n = 2; repeat n + 1 times do print(n) done"),
        "2\n2\n2"
    );
    assert_eq!(run(runtime, "repeat 2 times do 5 done; 9"), "9");
}

fn for_counts_from_one_end_to_the_other(runtime: Runtime) {
    assert_eq!(
        run(runtime, "for i from 1 to 4 do print(i) done"),
        "1\n2\n3\n4"
    );
    assert_eq!(run(runtime, "for i from 3 to 3 do print(i) done"), "3");
    assert_eq!(run(runtime, "for i from 5 to 1 do print(i) done; 0"), "0");
    assert_eq!(
        run(runtime, "a = 2  for i from a to a * 2 do print(i * i) done"),
        "4\n9\n16"
    );
    assert_eq!(
        run(runtime, "for i from 0.5 to 2 do print(i) done"),
        "0.5\n1.5"
    );
}

fn for_walks_a_list(runtime: Runtime) {
    assert_eq!(
        run(runtime, "for x in [3, 1, 2] do print(x * 10) done"),
        "30\n10\n20"
    );
    assert_eq!(run(runtime, "for x in [] do print(x) done; 1"), "1");
    assert_eq!(
        run(runtime, "for s in [\"a\", \"b\"] do print(s) done"),
        "a\nb"
    );
    let nested = "for row in [[1, 2], [3]] do for x in row do print(x) done done";
    assert_eq!(run(runtime, nested), "1\n2\n3");
    assert_eq!(
        run(
            runtime,
            "xs = [1, 2]; for x in xs do print(x) done; print(xs)"
        ),
        "1\n2\n[1, 2]"
    );
}

fn loops_nest_and_capture(runtime: Runtime) {
    let table = "for i from 1 to 2 do for j from 1 to 2 do print(i * 10 + j) done done";
    assert_eq!(run(runtime, table), "11\n12\n21\n22");
    let captured = "name = \"x\"; prefix = [\"a\"]; \
                    repeat 2 times do print(name); print(prefix) done";
    assert_eq!(run(runtime, captured), "x\n[\"a\"]\nx\n[\"a\"]");
    let in_function =
        "twice = program(s) do repeat 2 times do print(s) done done twice(\"yo\"); twice(\"ho\")";
    assert_eq!(run(runtime, in_function), "yo\nyo\nho\nho");
    let shadow = "i = 100  for i from 1 to 2 do print(i) done; i";
    assert_eq!(run(runtime, shadow), "1\n2\n100");
}

fn a_loop_runs_in_constant_stack(runtime: Runtime) {
    assert_eq!(run(runtime, "repeat 1000000 times do done"), "");
    assert_eq!(
        run(runtime, "for i from 1 to 1000000 do i done; \"done\""),
        "done"
    );
    let big = "build = program(n, acc) do if n < 1 then acc else build(n - 1, Link(n, acc)) done done \
               for x in build(100000, []) do x done; 7";
    assert_eq!(run(runtime, big), "7");
}

fn a_loop_is_a_unit_value(runtime: Runtime) {
    assert_eq!(
        run(runtime, "u = repeat 2 times do print(1) done; print(u); 5"),
        "1\n1\nUnit\n5"
    );
}

fn long_boolean_chains(runtime: Runtime) {
    assert_eq!(run(runtime, &vec!["true"; 200].join(" and ")), "true");
    assert_eq!(run(runtime, &vec!["false"; 200].join(" or ")), "false");
    assert_eq!(run(runtime, &format!("{}true", "not ".repeat(100))), "true");
}

fn long_statement_runs(runtime: Runtime) {
    let prints: Vec<String> = (0..200).map(|_| "print(1)".to_string()).collect();
    let expected = vec!["1"; 200].join("\n");
    assert_eq!(
        run(runtime, &format!("{}; 0", prints.join("; "))),
        format!("{expected}\n0")
    );
}

fn literal_patterns_match_scalars(runtime: Runtime) {
    let number = "f = program(n) do match n do 0 then 10 1 then 20 else 30 done done \
                  print(f(0)); print(f(1)); f(7)";
    assert_eq!(run(runtime, number), "10\n20\n30");
    let string = "f = program(s) do match s do \"go\" then 1 \"stop\" then 2 else 0 done done \
                  print(f(\"go\")); print(f(\"stop\")); f(\"xy\")";
    assert_eq!(run(runtime, string), "1\n2\n0");
    let boolean = "f = program(b) do match b do true then \"yes\" false then \"no\" done done \
                   print(f(1 < 2)); f(2 < 1)";
    assert_eq!(run(runtime, boolean), "yes\nno");
}

fn a_literal_match_evaluates_its_scrutinee_once(runtime: Runtime) {
    let src = "tick = program(n) do print(n); n + 1 done \
               match tick(0) do 0 then 5 1 then 6 else 7 done";
    assert_eq!(run(runtime, src), "0\n6");
}

const LONG_BLOCK: usize = 3000;

fn a_block_of_thousands_of_statements_runs(runtime: Runtime) {
    let prints: Vec<String> = (0..LONG_BLOCK).map(|i| format!("print({i})")).collect();
    let expected: Vec<String> = (0..LONG_BLOCK).map(|i| i.to_string()).collect();
    assert_eq!(
        run(runtime, &format!("{}; 0", prints.join("; "))),
        format!("{}\n0", expected.join("\n"))
    );
}

fn a_chain_of_thousands_of_bindings_runs(runtime: Runtime) {
    let bindings: Vec<String> = (1..LONG_BLOCK)
        .map(|i| format!("a{i} = a{} + 1", i - 1))
        .collect();
    let src = format!("a0 = 0 {} a{}", bindings.join(" "), LONG_BLOCK - 1);
    assert_eq!(run(runtime, &src), (LONG_BLOCK - 1).to_string());
}

fn a_forward_reference_reaches_across_a_chain_of_thousands_of_bindings(runtime: Runtime) {
    let bindings: Vec<String> = (1..LONG_BLOCK)
        .map(|i| format!("a{i} = a{} + 1", i - 1))
        .collect();
    let src = format!(
        "first = program() do last() done a0 = 0 {} last = program() do a{} done first()",
        bindings.join(" "),
        LONG_BLOCK - 1
    );
    assert_eq!(run(runtime, &src), (LONG_BLOCK - 1).to_string());
}

/// Past the 32767 cells of ADR 0025 at two cells for each `Int`.
const HELD_AT_ONCE: usize = 17_000;

/// WAMR's fast interpreter refuses to load this function. That is a limit of the host, so the
/// driver must report it with no goat diagnostic.
fn a_function_holding_thousands_of_values_at_once(runtime: Runtime) {
    let bindings: String = (0..HELD_AT_ONCE)
        .map(|i| format!("a{i} = x + {i}\n"))
        .collect();
    let prints: Vec<String> = (0..HELD_AT_ONCE).map(|i| format!("print(a{i})")).collect();
    let src = format!("x = 0\n{bindings}{}; 0", prints.join(";\n"));
    if runtime == Runtime::Wamr {
        let wasm = goat::compile(
            &src,
            goat::Target::Wasm(goat::Profile::Desktop),
            &goat::HostInterface::of(goat::HostKind::Turtle),
        )
        .map(|c| c.code)
        .expect("program compiles");
        let refused = goat_wamr::run_to_end(&wasm, goat::NoHost)
            .err()
            .expect("the fast interpreter refuses the function");
        assert!(
            refused.contains("fast interpreter offset overflow"),
            "{refused}"
        );
    } else {
        let expected: Vec<String> = (0..HELD_AT_ONCE).map(|i| i.to_string()).collect();
        assert_eq!(run(runtime, &src), format!("{}\n0", expected.join("\n")));
    }
}

conformance::suite!(Wasmtime Wamr Native; a_function_holding_thousands_of_values_at_once a_generalized_record_value_is_rematerialized_per_type a_generalized_value_is_read_at_each_of_its_types a_generalized_value_is_used_at_one_type_in_each_function a_generalized_value_is_used_at_two_types_in_one_function a_generalized_value_is_used_in_a_closure_inside_a_closure a_generalized_value_keeps_the_variables_it_names arithmetic numbers_print_without_exponent booleans let_bindings functions_and_recursion higher_order_functions identifier_may_start_with_a_keyword mutual_recursion_either_order a_value_between_group_members_does_not_pin_them shadowing_value_binding long_operator_chain an_operator_chain_at_the_depth_limit_runs a_chain_of_effects_runs_in_source_order boolean_chains_at_the_depth_limit_short_circuit a_chain_traps_where_its_arithmetic_does deep_tail_recursion_runs_in_constant_stack records multi_field_record deeply_nested_record row_polymorphic_field_access curried_capture recursive_closure_capturing_an_outer_parameter capturing_closures_through_a_polymorphic_apply record_of_capturing_functions closures_capture_closures_and_records mutual_recursion_spans_a_destructure nested_mutual_recursion_with_captures returned_closure_ignoring_its_parameter returned_closure_capturing_nothing returned_closure_ignoring_its_parameter_and_capturing_nothing recursive_closure_capturing_nothing ignored_parameter_closures_through_apply polymorphic_value_binding_captured_by_a_closure anonymous_closures_ignoring_their_parameter examples_print_the_expected_output string_literals_print_verbatim nullary_tags_pick_an_arm a_tag_carries_a_payload length_of_a_list size_of_a_tree map_over_a_list_shares_nothing_it_should_not a_closure_captures_a_pattern_binder a_multi_field_payload_drops_every_field a_million_link_chain_is_dropped_in_constant_stack a_million_link_list_is_counted_and_then_dropped a_deep_left_leaning_tree_is_dropped_in_constant_stack a_chain_through_a_second_type_is_dropped_in_constant_stack a_chain_through_records_and_closures_is_dropped_in_constant_stack variants_hold_closures_strings_records_and_other_variants two_types_may_refer_to_each_other a_list_changes_its_element_type_through_map tags_flow_through_branches_and_nested_matches a_tail_call_in_an_arm_runs_in_constant_stack a_tag_bound_once_and_matched_at_two_widths_still_runs spread_adds_and_overrides_fields spread_in_a_function_over_records_of_different_shapes spread_over_an_unknown_record_updates_or_extends spread_copies_heap_fields_and_the_original_survives spread_of_a_call_and_of_a_captured_record spread_update_in_a_loop spread_of_a_record_that_is_still_live_leaves_it_intact chained_spreads_reuse_and_free_every_field destructuring_binds_fields destructuring_parameters rest_binds_the_record_without_the_named_fields rest_and_spread_round_trip spread_and_destructuring_beside_variants list_literals_build_lists list_literals_are_the_link_and_empty_tags nested_and_heap_lists_drop_cleanly fixed_length_list_patterns a_list_pattern_with_an_else a_rest_pattern_alone_matches_anything a_list_pattern_matches_a_computed_scrutinee list_destructuring_and_parameters list_patterns_close_over_their_bindings a_semicolon_runs_one_thing_then_the_next a_semicolon_settles_the_postfix_call_ambiguity a_discarded_heap_value_is_freed and_and_or_skip_their_right_side_when_the_left_decides boolean_operators_follow_their_precedence repeat_runs_its_body_n_times for_counts_from_one_end_to_the_other for_walks_a_list loops_nest_and_capture a_loop_runs_in_constant_stack a_loop_is_a_unit_value long_boolean_chains long_statement_runs literal_patterns_match_scalars a_literal_match_evaluates_its_scrutinee_once a_block_of_thousands_of_statements_runs a_chain_of_thousands_of_bindings_runs a_forward_reference_reaches_across_a_chain_of_thousands_of_bindings);
