//! `==`, field-wise arithmetic on records, and `print`: every program runs
//! through the interpreter and through wasm under wasmtime, which must print
//! the same lines and leave no heap object live. The MIR verifier runs on
//! every program too (see `conformance::interpret`).

use conformance::Runtime;
use conformance::run;

/// A list of `1..=n` built in constant stack.
const BUILD: &str = "build = program(n, acc) do \
                       if n < 1 then acc else build(n - 1, Link(n, acc)) done \
                     done ";

fn equality_on_scalars(runtime: Runtime) {
    assert_eq!(run(runtime, "1 == 1"), "true");
    assert_eq!(run(runtime, "1 == 2"), "false");
    assert_eq!(run(runtime, "1 != 2"), "true");
    assert_eq!(run(runtime, "1 != 1"), "false");
    assert_eq!(run(runtime, "true == true"), "true");
    assert_eq!(run(runtime, "true == false"), "false");
    assert_eq!(run(runtime, "false == false"), "true");
    assert_eq!(run(runtime, "false != true"), "true");
    assert_eq!(run(runtime, "1 + 1 == 2"), "true");
    assert_eq!(run(runtime, "1 < 2 == true"), "true");
}

fn equality_on_strings_compares_bytes(runtime: Runtime) {
    assert_eq!(run(runtime, "\"abc\" == \"abc\""), "true");
    assert_eq!(run(runtime, "\"abc\" == \"abd\""), "false");
    assert_eq!(run(runtime, "\"abc\" == \"ab\""), "false");
    assert_eq!(run(runtime, "\"\" == \"\""), "true");
    assert_eq!(run(runtime, "\"abc\" != \"abd\""), "true");
    assert_eq!(run(runtime, "s = \"hello\"  s == s"), "true");
}

fn equality_on_records(runtime: Runtime) {
    assert_eq!(run(runtime, "{x: 1, y: 2} == {x: 1, y: 2}"), "true");
    assert_eq!(run(runtime, "{x: 1, y: 2} == {x: 1, y: 3}"), "false");
    assert_eq!(run(runtime, "{y: 2, x: 1} == {x: 1, y: 2}"), "true");
    assert_eq!(
        run(runtime, "{a: {b: 1}, c: \"s\"} == {a: {b: 1}, c: \"s\"}"),
        "true"
    );
    assert_eq!(
        run(runtime, "{a: {b: 1}, c: \"s\"} == {a: {b: 2}, c: \"s\"}"),
        "false"
    );
    assert_eq!(
        run(runtime, "{a: {b: 1}, c: \"s\"} != {a: {b: 1}, c: \"t\"}"),
        "true"
    );
    assert_eq!(
        run(runtime, "{ok: true, n: 1} == {ok: false, n: 1}"),
        "false"
    );
    assert_eq!(run(runtime, "{} == {}"), "true");
}

fn equality_on_variants(runtime: Runtime) {
    assert_eq!(run(runtime, "tag Ring(_) Ring(1) == Ring(1)"), "true");
    assert_eq!(run(runtime, "tag Ring(_) Ring(1) == Ring(2)"), "false");
    assert_eq!(
        run(
            runtime,
            "tag Ring(_) | Square(_) a = if 1 < 2 then Ring(1) else Square(1) done  a == Ring(1)"
        ),
        "true"
    );
    assert_eq!(
        run(
            runtime,
            "tag Ring(_) | Square(_) a = if 1 < 2 then Ring(1) else Square(1) done  a == Square(1)"
        ),
        "false"
    );
    assert_eq!(
        run(runtime, "tag Pair(_) Pair(1, \"a\") == Pair(1, \"a\")"),
        "true"
    );
    assert_eq!(
        run(runtime, "tag Pair(_) Pair(1, \"a\") == Pair(1, \"b\")"),
        "false"
    );
    assert_eq!(
        run(runtime, "tag Pair(_) Pair(1, \"a\") != Pair(2, \"a\")"),
        "true"
    );
    assert_eq!(
        run(runtime, "tag Wrap(_) Wrap({x: 1}) == Wrap({x: 1})"),
        "true"
    );
    let src = "tag Maybe = None | Some(_) a = if 1 < 2 then None else Some(1) done  b = if 2 < 1 then None else Some(1) done \
               a == b";
    assert_eq!(run(runtime, src), "false");
}

fn equality_on_lists(runtime: Runtime) {
    assert_eq!(run(runtime, "[1, 2, 3] == [1, 2, 3]"), "true");
    assert_eq!(run(runtime, "[1, 2, 3] == [1, 2, 4]"), "false");
    assert_eq!(run(runtime, "[1, 2, 3] == [1, 2]"), "false");
    assert_eq!(run(runtime, "[1, 2] == [1, 2, 3]"), "false");
    assert_eq!(run(runtime, "[] == []"), "true");
    assert_eq!(run(runtime, "[\"a\", \"b\"] == [\"a\", \"b\"]"), "true");
    assert_eq!(run(runtime, "[{x: 1}, {x: 2}] == [{x: 1}, {x: 2}]"), "true");
    assert_eq!(run(runtime, "[[1], [2, 3]] == [[1], [2, 3]]"), "true");
    assert_eq!(run(runtime, "[[1], [2, 3]] != [[1], [2, 4]]"), "true");
}

fn equality_on_long_lists_uses_constant_stack(runtime: Runtime) {
    let src = format!("{BUILD} build(50000, []) == build(50000, [])");
    assert_eq!(run(runtime, &src), "true");
    let src = format!("{BUILD} build(50000, []) == build(49999, [])");
    assert_eq!(run(runtime, &src), "false");
}

fn equality_on_trees(runtime: Runtime) {
    let tree = "tag Tree = Leaf | Node(_) leaf = Leaf \
                node = program(l, v, r) do Node(l, v, r) done ";
    let src = format!(
        "{tree} a = node(node(leaf, 1, leaf), 2, node(leaf, 3, leaf)) \
         b = node(node(leaf, 1, leaf), 2, node(leaf, 3, leaf)) a == b"
    );
    assert_eq!(run(runtime, &src), "true");
    let src = format!(
        "{tree} a = node(node(leaf, 1, leaf), 2, node(leaf, 3, leaf)) \
         b = node(node(leaf, 1, leaf), 2, node(leaf, 4, leaf)) a == b"
    );
    assert_eq!(run(runtime, &src), "false");
}

fn equality_inside_a_polymorphic_function(runtime: Runtime) {
    let src = "same = program(a, b) do a == b done \
               n = same(1, 1) s = same(\"x\", \"y\") r = same({p: 1}, {p: 1}) l = same([1], [2]) \
               if n then if s then 0 else if r then if l then 1 else 2 done else 3 done done else 4 done";
    assert_eq!(run(runtime, src), "2");
}

fn has_by_equality(runtime: Runtime) {
    let src = "has = program(xs, x) do \
                 match xs do \
                   Empty then false \
                   Link(first, rest) then if first == x then true else has(rest, x) done \
                 done \
               done \
               has([1, 2, 3], 3)";
    assert_eq!(run(runtime, src), "true");
    let src = "has = program(xs, x) do \
                 match xs do \
                   Empty then false \
                   Link(first, rest) then if first == x then true else has(rest, x) done \
                 done \
               done \
               has([\"a\", \"b\"], \"c\")";
    assert_eq!(run(runtime, src), "false");
}

fn record_arithmetic_is_field_wise(runtime: Runtime) {
    assert_eq!(
        run(runtime, "print({x: 1, y: 2} + {x: 3, y: 4})"),
        "{x: 4, y: 6}"
    );
    assert_eq!(
        run(runtime, "print({x: 5, y: 7} - {x: 3, y: 4})"),
        "{x: 2, y: 3}"
    );
    assert_eq!(
        run(runtime, "print({x: 5, y: 7} * {x: 3, y: 2})"),
        "{x: 15, y: 14}"
    );
    assert_eq!(
        run(runtime, "print({x: 9, y: 8} / {x: 3, y: 2})"),
        "{x: 3, y: 4}"
    );
    assert_eq!(
        run(
            runtime,
            "print({p: {x: 1, y: 2}, n: 3} + {p: {x: 10, y: 20}, n: 30})"
        ),
        "{n: 33, p: {x: 11, y: 22}}"
    );
    assert_eq!(run(runtime, "p = {x: 1, y: 2}  q = p + p  q.x + q.y"), "6");
    assert_eq!(
        run(runtime, "{x: 1, y: 2} + {x: 3, y: 4} == {x: 4, y: 6}"),
        "true"
    );
}

fn arithmetic_in_a_polymorphic_function_works_at_every_numeric_type(runtime: Runtime) {
    let src = "add = program(a, b) do a + b done \
               a = print(add(1, 2)) \
               b = print(add({x: 1}, {x: 2})) 0";
    assert_eq!(run(runtime, src), "3\n{x: 3}\n0");
}

fn record_arithmetic_through_a_function_and_a_spread(runtime: Runtime) {
    let src = "move = program(p, d) do p + d done \
               start = {x: 1, y: 1, name: \"a\"} \
               print(move({x: start.x, y: start.y}, {x: 2, y: 3}))";
    assert_eq!(run(runtime, src), "{x: 3, y: 4}");
    let src = "scale = program(p, k) do p * {x: k, y: k} done  print(scale({x: 2, y: 3}, 10))";
    assert_eq!(run(runtime, src), "{x: 20, y: 30}");
}

fn plain_number_arithmetic_is_unchanged(runtime: Runtime) {
    assert_eq!(run(runtime, "1 + 2 * 3 - 4 / 8"), "6.5");
    assert_eq!(
        run(runtime, "add = program(a, b) do a + b done  add(20, 22)"),
        "42"
    );
    assert_eq!(
        run(
            runtime,
            "fib = program(n) do if n < 2 then n else fib(n - 1) + fib(n - 2) done done fib(10)"
        ),
        "55"
    );
}

fn print_scalars(runtime: Runtime) {
    assert_eq!(run(runtime, "print(42)"), "42");
    assert_eq!(run(runtime, "print(2.5)"), "2.5");
    assert_eq!(run(runtime, "print(true)"), "true");
    assert_eq!(run(runtime, "print(false)"), "false");
    assert_eq!(run(runtime, "print(\"hello\")"), "hello");
    assert_eq!(run(runtime, "print(1 + 2)"), "3");
}

fn print_runs_mid_program_in_order(runtime: Runtime) {
    let src = "a = print(1)  b = print(\"two\")  c = print(true)  4";
    assert_eq!(run(runtime, src), "1\ntwo\ntrue\n4");
}

fn print_returns_unit_and_runs_even_when_unused(runtime: Runtime) {
    assert_eq!(run(runtime, "ignored = print(7)  8"), "7\n8");
    let src = "twice = program(x) do a = print(x)  b = print(x)  x done  twice(3)";
    assert_eq!(run(runtime, src), "3\n3\n3");
}

fn print_records(runtime: Runtime) {
    assert_eq!(run(runtime, "print({x: 1, y: 2})"), "{x: 1, y: 2}");
    assert_eq!(
        run(runtime, "print({name: \"goat\", age: 3, ok: true})"),
        "{age: 3, name: \"goat\", ok: true}"
    );
    assert_eq!(run(runtime, "print({a: {b: {c: 1}}})"), "{a: {b: {c: 1}}}");
    assert_eq!(run(runtime, "print({})"), "{}");
}

fn print_variants(runtime: Runtime) {
    assert_eq!(run(runtime, "tag Ring(_) print(Ring(5))"), "Ring(5)");
    assert_eq!(run(runtime, "print(Empty)"), "[]");
    assert_eq!(
        run(runtime, "tag Pair(_) print(Pair(1, \"a\"))"),
        "Pair(1, \"a\")"
    );
    assert_eq!(
        run(runtime, "tag Wrap(_) print(Wrap({x: 1}))"),
        "Wrap({x: 1})"
    );
    assert_eq!(
        run(runtime, "tag Wrap(_) print(Wrap(Wrap(1)))"),
        "Wrap(Wrap(1))"
    );
    let src = "tag Ring(_) | Square(_) s = if 1 < 2 then Ring(1) else Square(2) done  print(s)";
    assert_eq!(run(runtime, src), "Ring(1)");
    let src = "tag Ring(_) | Square(_) s = if 2 < 1 then Ring(1) else Square(2) done  print(s)";
    assert_eq!(run(runtime, src), "Square(2)");
    assert_eq!(run(runtime, "tag Done print(Done)"), "Done");
}

fn print_lists(runtime: Runtime) {
    assert_eq!(run(runtime, "print([1, 2, 3])"), "[1, 2, 3]");
    assert_eq!(run(runtime, "print([])"), "[]");
    assert_eq!(run(runtime, "print([\"a\", \"b\"])"), "[\"a\", \"b\"]");
    assert_eq!(run(runtime, "print([{x: 1}, {x: 2}])"), "[{x: 1}, {x: 2}]");
    assert_eq!(
        run(runtime, "print([[1], [], [2, 3]])"),
        "[[1], [], [2, 3]]"
    );
    assert_eq!(run(runtime, "print({xs: [1, 2]})"), "{xs: [1, 2]}");
    assert_eq!(
        run(runtime, "tag Wrap(_) print(Wrap([true, false]))"),
        "Wrap([true, false])"
    );
}

fn print_a_long_list_uses_constant_stack(runtime: Runtime) {
    let src = format!("{BUILD} xs = build(2000, [])  a = print(xs == xs)  print(xs)");
    let printed = run(runtime, &src);
    let mut lines = printed.lines();
    assert_eq!(lines.next(), Some("true"));
    let list = lines.next().expect("the list line");
    assert!(list.starts_with("[1, 2, 3, "), "{list}");
    assert!(list.ends_with(", 1999, 2000]"), "{list}");
}

fn print_a_tree(runtime: Runtime) {
    let src = "tag Tree = Node(_) | Leaf t = Node(Node(Leaf, 1, Leaf), 2, Leaf)  print(t)";
    assert_eq!(run(runtime, src), "Node(Node(Leaf, 1, Leaf), 2, Leaf)");
}

fn print_functions_and_units(runtime: Runtime) {
    assert_eq!(run(runtime, "print(program(x) do x done)"), "<function>");
    assert_eq!(
        run(runtime, "print({f: program(x) do x done})"),
        "{f: <function>}"
    );
    assert_eq!(run(runtime, "print(print(1))"), "1\nUnit");
}

fn print_as_a_value(runtime: Runtime) {
    let src = "apply = program(f, x) do f(x) done  apply(print, 5)";
    assert_eq!(run(runtime, src), "5");
    let src = "apply = program(f, x) do f(x) done \
               a = apply(print, \"s\") b = apply(print, [1]) c = apply(print, {p: 1}) 0";
    assert_eq!(run(runtime, src), "s\n[1]\n{p: 1}\n0");
}

fn print_inside_a_recursive_function(runtime: Runtime) {
    let src = "count = program(n) do \
                 if n < 1 then 0 else a = print(n) count(n - 1) done \
               done \
               count(3)";
    assert_eq!(run(runtime, src), "3\n2\n1\n0");
}

fn print_works_at_a_polymorphic_function_type(runtime: Runtime) {
    let src = "show = program(x) do print(x) done \
               a = show(1) b = show(\"s\") c = show({k: [true]}) 0";
    assert_eq!(run(runtime, src), "1\ns\n{k: [true]}\n0");
}

fn a_user_print_replaces_the_builtin(runtime: Runtime) {
    assert_eq!(
        run(runtime, "print = program(x) do x + 1 done  print(1)"),
        "2"
    );
}

fn string_literals_beyond_one_page_compile_and_run(runtime: Runtime) {
    let big = "x".repeat(70_000);
    let src = format!("a = \"{big}\"  b = \"{big}y\"  a == b");
    assert_eq!(run(runtime, &src), "false");
    assert_eq!(run(runtime, &format!("\"{big}\" == \"{big}\"")), "true");
}

conformance::suite!(Wasmtime Wamr Native; equality_on_scalars equality_on_strings_compares_bytes equality_on_records equality_on_variants equality_on_lists equality_on_long_lists_uses_constant_stack equality_on_trees equality_inside_a_polymorphic_function has_by_equality record_arithmetic_is_field_wise arithmetic_in_a_polymorphic_function_works_at_every_numeric_type record_arithmetic_through_a_function_and_a_spread plain_number_arithmetic_is_unchanged print_scalars print_runs_mid_program_in_order print_returns_unit_and_runs_even_when_unused print_records print_variants print_lists print_a_long_list_uses_constant_stack print_a_tree print_functions_and_units print_as_a_value print_inside_a_recursive_function print_works_at_a_polymorphic_function_type a_user_print_replaces_the_builtin string_literals_beyond_one_page_compile_and_run);
