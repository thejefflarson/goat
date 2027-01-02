//! A list cell or a record that dies once its fields are loaded hands them over instead of
//! retaining each pointer field and releasing the cell (`unpack.rs`, `refill.rs`). These check
//! where that fires and that no field is lost, doubled or leaked wherever it goes afterwards.

use goat_mir::*;

const LISTS: &str = "build = program(i, acc) do
  if i == 0 then acc else build(i - 1, link(i, acc)) done
done
walk = program(xs, sum) do
  match xs do
    [x, ...later] then walk(later, sum + x)
    [] then sum
  done
done
tail_of = program(xs) do
  match xs do
    [x, ...later] then later
    [] then []
  done
done
";

fn lower(src: &str) -> Program {
    let p = mono(&goat_testkit::turtle::check(src).expect("checks")).expect("lowers");
    assert_eq!(verify(&p), Ok(()), "{src}");
    p
}

fn outcome(src: &str) -> Outcome {
    let out = run(&lower(src)).expect("runs");
    assert_eq!(out.live_allocations, 0, "{src}");
    out
}

fn count(p: &Program, pred: impl Fn(&Expr) -> bool) -> usize {
    let mut n = 0;
    for func in &p.funcs {
        func.body.for_each_node(&mut |e| n += usize::from(pred(e)));
    }
    n
}

fn unpacks(p: &Program) -> usize {
    count(p, |e| matches!(e, Expr::Unpack(..)))
}

fn frees(p: &Program) -> usize {
    count(p, |e| matches!(e, Expr::Free(_)))
}

fn dups(p: &Program) -> usize {
    count(p, |e| matches!(e, Expr::Dup(_)))
}

fn drops(p: &Program) -> usize {
    count(p, |e| matches!(e, Expr::Drop(_)))
}

#[test]
fn a_list_walked_and_dropped_is_unpacked_and_freed() {
    let p = lower(&format!("{LISTS}walk(build(5, []), 0)"));
    assert_eq!(unpacks(&p), 1);
    assert_eq!(frees(&p), 1);
    assert_eq!(dups(&p), 0, "{p:#?}");
    assert_eq!(drops(&p), 1, "only the empty arm drops: {p:#?}");
    assert_eq!(
        outcome(&format!("{LISTS}walk(build(5, []), 0)")).value,
        Value::Int(15)
    );
}

#[test]
fn a_shared_list_is_walked_without_losing_a_cell() {
    let out = outcome(&format!(
        "{LISTS}xs = build(5, [])\nwalk(xs, 0) * 100 + walk(xs, 0) + walk(tail_of(xs), 0)"
    ));
    assert_eq!(out.value, Value::Int(1500 + 15 + 14));
}

#[test]
fn a_scrutinee_named_below_the_loads_is_not_unpacked() {
    let p = lower(&format!(
        "{LISTS}keep = program(ys, n) do n done\n\
         peek = program(xs) do match xs do [x, ...later] then keep(xs, x) [] then 0 done done\n\
         peek(build(5, []))"
    ));
    assert_eq!(unpacks(&p), 0);
    assert_eq!(frees(&p), 0);
    assert_eq!(
        outcome(&format!(
            "{LISTS}keep = program(ys, n) do n done\n\
             peek = program(xs) do match xs do [x, ...later] then keep(xs, x) [] then 0 done done\n\
             peek(build(5, []))"
        ))
        .value,
        Value::Int(1)
    );
}

#[test]
fn a_match_that_is_not_in_tail_position_is_not_unpacked() {
    let src = "build = program(i, acc) do
  if i == 0 then acc else build(i - 1, link(i, acc)) done
done
first = program(xs) do
  1 + (match xs do [x, ...later] then x [] then 0 done)
done
first(build(3, []))";
    let p = lower(src);
    assert_eq!(unpacks(&p), 0);
    assert_eq!(frees(&p), 0);
    assert_eq!(outcome(src).value, Value::Int(2));
}

#[test]
fn an_arm_that_rebuilds_the_variant_reuses_the_cell_and_frees_nothing() {
    let src =
        format!("{LISTS}inc = program(x) do x + 1 done\nwalk(change_each(build(4, []), inc), 0)");
    let p = lower(&src);
    assert!(unpacks(&p) > frees(&p), "{p:#?}");
    assert_eq!(outcome(&src).value, Value::Int(14));
}

#[test]
fn a_tail_returned_from_an_unpacked_cell_survives() {
    let unique = outcome(&format!("{LISTS}walk(tail_of(build(4, [])), 0)"));
    assert_eq!(unique.value, Value::Int(9));
    let shared = outcome(&format!(
        "{LISTS}xs = build(4, [])\nys = tail_of(xs)\nwalk(xs, 0) * 100 + walk(ys, 0)"
    ));
    assert_eq!(shared.value, Value::Int(1009));
}

#[test]
fn a_tail_stored_in_a_record_survives() {
    let wrap = "wrap = program(xs) do
  match xs do
    [x, ...later] then {rest: later, first: x}
    [] then {rest: [], first: 0}
  done
done\n";
    assert_eq!(
        outcome(&format!(
            "{LISTS}{wrap}r = wrap(build(4, []))\nwalk(r.rest, 0) + r.first"
        ))
        .value,
        Value::Int(10)
    );
    assert_eq!(
        outcome(&format!(
            "{LISTS}{wrap}xs = build(4, [])\nr = wrap(xs)\nwalk(r.rest, 0) * 100 + walk(xs, 0)"
        ))
        .value,
        Value::Int(910)
    );
}

#[test]
fn a_tail_captured_by_a_closure_survives() {
    let capture = "capture = program(xs) do
  match xs do
    [x, ...later] then program(n) do n + x + walk(later, 0) done
    [] then program(n) do n done
  done
done\n";
    assert_eq!(
        outcome(&format!(
            "{LISTS}{capture}f = capture(build(4, []))\nf(100) + f(1000)"
        ))
        .value,
        Value::Int(110 + 1010)
    );
}

#[test]
fn a_tail_sent_on_a_channel_and_a_tail_handed_to_a_task_survive() {
    let sent = outcome(&format!(
        "{LISTS}talk = channel()\nxs = build(4, [])\ntalk.send(tail_of(xs));\n\
         walk(talk.receive(), 0) * 100 + walk(xs, 0)"
    ));
    assert_eq!(sent.value, Value::Int(910));
    let spawned = outcome(&format!(
        "{LISTS}xs = build(4, [])\nrest = tail_of(xs)\n\
         job = spawn(program() do walk(rest, 0) done)\nunwrap(job.receive()) * 100 + walk(xs, 0)"
    ));
    assert_eq!(spawned.value, Value::Int(910));
}

/// Unpacks of a list of `Bool`s, which only the function under test matches.
fn unpacks_of_bools(p: &Program) -> usize {
    let mut n = 0;
    for func in &p.funcs {
        func.body.for_each_node(&mut |e| {
            if let Expr::Unpack(_, _, binds, _) = e {
                n += usize::from(func.local_ty(binds[0]) == Some(MTy::Bool));
            }
        });
    }
    n
}

fn matching_bools(body: &str, empty: &str) -> String {
    format!(
        "talk = channel()
f = program(xs) do
  match xs do
    [x, ...later] then
      {body}
    [] then {empty}
  done
done
kept = f(link(true, link(false, [])))
0"
    )
}

#[test]
fn a_list_of_bools_that_does_not_escape_is_unpacked() {
    assert_eq!(unpacks_of_bools(&lower(&matching_bools("x", "false"))), 1);
}

#[test]
fn a_scrutinee_that_escapes_below_the_loads_is_not_unpacked() {
    for (escape, body, empty) in [
        ("returned", "xs", "[]"),
        (
            "stored in a record",
            "{all: xs, first: x}",
            "{all: [], first: false}",
        ),
        ("stored in a list", "link(xs, [])", "[[]]"),
        (
            "captured by a closure",
            "program() do xs done",
            "program() do [] done",
        ),
        (
            "aliased",
            "ys = xs\n      {all: ys, first: x}",
            "{all: [], first: false}",
        ),
        ("sent on a channel", "talk.send(xs);\n      x", "false"),
        (
            "passed to spawn",
            "unwrap(spawn(program() do {all: xs, first: x} done).receive()).first",
            "false",
        ),
    ] {
        let src = matching_bools(body, empty);
        let p = lower(&src);
        assert_eq!(unpacks_of_bools(&p), 0, "{escape}: {p:#?}");
        outcome(&src);
    }
}

#[test]
fn a_record_payload_moves_out_of_a_freed_cell() {
    let src = "build = program(i, acc) do
  if i == 0 then acc else build(i - 1, link({v: i}, acc)) done
done
walk = program(xs, sum) do
  match xs do
    [q, ...later] then walk(later, sum + q.v)
    [] then sum
  done
done
xs = build(4, [])
walk(xs, 0) * 100 + walk(xs, 0) + walk(build(3, []), 0)";
    assert_eq!(frees(&lower(src)), 1);
    assert_eq!(outcome(src).value, Value::Int(1016));
}

fn takes(p: &Program) -> usize {
    count(p, |e| matches!(e, Expr::TakeFields(..)))
}

fn refills(p: &Program) -> usize {
    count(p, |e| matches!(e, Expr::RefillRecord(..)))
}

/// Functions that read a record of pointer fields, over `v`, a list of two numbers.
const RECORDS: &str = "walk = program(xs, sum) do
  match xs do
    [x, ...later] then walk(later, sum + x)
    [] then sum
  done
done
";

#[test]
fn a_record_that_dies_after_its_loads_gives_up_its_fields_and_is_freed() {
    let src = format!(
        "{RECORDS}total = program(r) do walk(r.a, 0) + walk(r.b, 0) done
total({{a: link(1, []), b: link(2, [])}})"
    );
    let p = lower(&src);
    assert_eq!((takes(&p), refills(&p)), (1, 0), "{p:#?}");
    assert_eq!(dups(&p), 0, "{p:#?}");
    assert_eq!(outcome(&src).value, Value::Int(3));
}

#[test]
fn a_record_rebuilt_from_its_fields_is_refilled() {
    let src = format!(
        "{RECORDS}step = program(r) do {{a: link(1, r.a), b: r.b}} done
r = step({{a: [], b: link(2, [])}})
walk(r.a, 0) * 10 + walk(r.b, 0)"
    );
    let p = lower(&src);
    assert!(refills(&p) == 1 && takes(&p) >= 1, "{p:#?}");
    assert_eq!(outcome(&src).value, Value::Int(12));
}

#[test]
fn a_record_held_elsewhere_keeps_its_fields() {
    let src = format!(
        "{RECORDS}total = program(r) do walk(r.a, 0) + walk(r.b, 0) done
swap = program(r) do {{a: r.b, b: r.a}} done
r = {{a: link(1, []), b: link(20, [])}}
s = swap(r)
total(r) * 10000 + total(r) * 100 + walk(s.a, 0) + walk(r.a, 0)"
    );
    assert_eq!(outcome(&src).value, Value::Int(212_100 + 20 + 1));
}

#[test]
fn an_unread_pointer_field_is_released_with_the_record() {
    let src = format!(
        "{RECORDS}first = program(r) do walk(r.a, 0) done
first({{a: link(1, []), b: link(2, []), c: link(3, [])}})"
    );
    assert_eq!(takes(&lower(&src)), 1);
    assert_eq!(outcome(&src).value, Value::Int(1));
}

#[test]
fn a_field_read_twice_is_not_lost() {
    let src = format!(
        "{RECORDS}twice = program(r) do
  x = r.a
  y = r.a
  walk(x, 0) * 10 + walk(y, 0)
done
r = {{a: link(4, [])}}
twice(r) + twice({{a: link(1, [])}})"
    );
    assert_eq!(outcome(&src).value, Value::Int(55));
}

/// Takes from a record whose one field is a list, which only the function under test reads.
fn takes_of_one_list_records(p: &Program) -> usize {
    let mut n = 0;
    for func in &p.funcs {
        func.body.for_each_node(&mut |e| {
            if let Expr::TakeFields(x, ..) = e
                && let Some(MTy::Ptr(HeapKind::Record(l))) = func.local_ty(*x)
            {
                n += usize::from(matches!(
                    &p.layouts[l.0 as usize],
                    Layout::Record(fields)
                        if matches!(fields[..], [MTy::Ptr(HeapKind::List(_))])
                ));
            }
        });
    }
    n
}

#[test]
fn a_record_that_escapes_below_the_loads_is_not_taken_apart() {
    let read = "n = walk(r.a, 0)";
    for (escape, body, result) in [
        ("returned", "r", "f(make()).a"),
        ("stored in a record", "{all: r, n: n}", "f(make()).all.a"),
        (
            "stored in a list",
            "link(r, [])",
            "expect(item(f(make()), 0), \"one\").a",
        ),
        (
            "captured by a closure",
            "program() do r done",
            "f(make())().a",
        ),
        (
            "sent on a channel",
            "talk.send(r);\n  talk.receive()",
            "f(make()).a",
        ),
        (
            "passed to spawn",
            "unwrap(spawn(program() do r done).receive())",
            "f(make()).a",
        ),
        ("passed to an unknown function", "g(r)", "f(make(), same).a"),
    ] {
        let params = if escape == "passed to an unknown function" {
            "r, g"
        } else {
            "r"
        };
        let src = format!(
            "{RECORDS}talk = channel()
same = program(x) do x done
make = program() do {{a: link(7, [])}} done
f = program({params}) do
  {read}
  {body}
done
walk({result}, 0)"
        );
        let p = lower(&src);
        assert_eq!(takes_of_one_list_records(&p), 0, "{escape}: {p:#?}");
        outcome(&src);
    }
}

#[test]
fn a_program_that_stops_between_the_loads_and_the_refill_releases_nothing_twice() {
    let src = format!(
        "{RECORDS}step = program(r, d) do {{a: r.a, n: r.n // d}} done
r = step({{a: link(1, []), n: 1}}, 0)
r.n"
    );
    let p = lower(&src);
    assert_eq!(refills(&p), 1, "{p:#?}");
    assert_eq!(
        run(&p),
        Err(InterpError::Trap("division by zero".to_string()))
    );
}

#[test]
fn every_record_loaded_at_the_top_of_a_function_gives_up_its_fields() {
    let src = format!(
        "{RECORDS}both = program(r, s) do walk(r.a, 0) * 10 + walk(s.a, 0) done
nested = program(r) do walk(r.inner.a, 0) done
both({{a: link(1, [])}}, {{a: link(2, [])}}) * 10 + nested({{inner: {{a: link(3, [])}}}})"
    );
    let p = lower(&src);
    assert_eq!(takes(&p), 4, "{p:#?}");
    assert_eq!(dups(&p), 0, "{p:#?}");
    assert_eq!(outcome(&src).value, Value::Int(123));
}

/// How many parameters holding a record of this program's `{v, w}` shape are borrowed.
fn lent_pairs(p: &Program) -> usize {
    p.funcs
        .iter()
        .flat_map(|f| f.params.iter().filter(|p| f.borrowed.contains(&p.0)))
        .filter(|(_, ty)| {
            matches!(ty, MTy::Ptr(HeapKind::Record(l))
                if matches!(&p.layouts[l.0 as usize], Layout::Record(fields)
                    if fields.len() == 2 && fields.iter().all(|f| !f.is_ptr())))
        })
        .count()
}

/// `norm` only reads its record and calls nothing.
const NORM: &str = "norm = program(r) do r.v * 10 + r.w done\n";

#[test]
fn a_record_its_caller_goes_on_using_is_lent_and_costs_no_count() {
    let src = format!(
        "{NORM}f = program(r) do
  a = norm(r)
  a + r.v
done
f({{v: 1, w: 2}})"
    );
    let p = lower(&src);
    assert_eq!(lent_pairs(&p), 1, "{p:#?}");
    assert_eq!(dups(&p), 0, "{p:#?}");
    assert_eq!(outcome(&src).value, Value::Int(13));
}

#[test]
fn a_call_that_would_have_to_release_calls_the_owned_version() {
    for (why, call, borrowing) in [
        (
            "dead after the call",
            "f = program(r) do 1 + norm(r) done\nf({v: 1, w: 2})",
            0,
        ),
        (
            "kept after the first call and dead after the second",
            "f = program(r) do norm(r) + norm(r) done\nf({v: 1, w: 2})",
            1,
        ),
        (
            "a computed argument",
            "f = program(n) do\n  a = norm({v: n, w: 0})\n  a + n\ndone\nf(3)",
            0,
        ),
        (
            "kept by one caller and not by another",
            "f = program(r) do\n  a = norm(r)\n  a + r.v\ndone\n\
             g = program(r) do 1 + norm(r) done\nf({v: 1, w: 2}) + g({v: 3, w: 4})",
            1,
        ),
        (
            "dead in one branch",
            "f = program(r, n) do\n  a = if n > 0 then norm(r) + r.v else norm(r) done\n  a + n\ndone\n\
             f({v: 1, w: 2}, 1)",
            1,
        ),
    ] {
        let src = format!("{NORM}{call}");
        let p = lower(&src);
        assert_eq!(lent_pairs(&p), borrowing, "{why}: {p:#?}");
        outcome(&src);
    }
}

const WALKS: &str = "build = program(i, acc) do
  if i == 0 then acc else build(i - 1, link(i, acc)) done
done
doubled_onto = program(xs, f, acc) do
  match xs do
    [x, ...later] then doubled_onto(later, f, link(f(x), acc))
    [] then acc
  done
done
total = program(xs, sum) do
  match xs do
    [x, ...later] then total(later, sum + x)
    [] then sum
  done
done
";

fn borrowing(p: &Program) -> Vec<&Func> {
    p.funcs.iter().filter(|f| !f.borrowed.is_empty()).collect()
}

fn peeks(p: &Program) -> usize {
    count(p, |e| matches!(e, Expr::Peek(_)))
}

#[test]
fn a_walk_of_a_list_its_caller_keeps_touches_no_count_of_the_list() {
    let src = format!(
        "{WALKS}f = program(n) do
  xs = build(n, [])
  a = doubled_onto(xs, program(x) do x * 2 done, [])
  b = total(xs, 0)
  total(a, 0) * 1000 + b + total(xs, 0)
done
f(10)"
    );
    let p = lower(&src);
    let walks = borrowing(&p);
    assert_eq!(walks.len(), 2, "{p:#?}");
    for walk in walks {
        walk.body.for_each_node(&mut |e| {
            assert!(!matches!(e, Expr::Unpack(..) | Expr::Free(_)), "{walk:#?}");
            if let Expr::Dup(x) | Expr::Drop(x) = e {
                assert!(!walk.borrowed.contains(x), "{walk:#?}");
            }
        });
    }
    assert_eq!(peeks(&p), 2, "{p:#?}");
    assert_eq!(unpacks(&p), 1, "the last walk owns the list: {p:#?}");
    assert_eq!(outcome(&src).value, Value::Int(110_110));
}

#[test]
fn a_walk_borrows_through_the_functions_it_passes_the_list_on_to() {
    let src = format!(
        "{WALKS}middle = program(xs) do total(xs, 0) done
outer = program(xs) do middle(xs) + 1 done
f = program(n) do
  xs = build(n, [])
  a = outer(xs)
  a * 1000 + outer(xs)
done
f(10)"
    );
    let p = lower(&src);
    assert_eq!(borrowing(&p).len(), 3, "{p:#?}");
    assert_eq!(outcome(&src).value, Value::Int(56_056));
}

#[test]
fn a_part_of_a_borrowed_value_that_is_kept_takes_its_own_reference() {
    for (why, define, call) in [
        (
            "returned",
            "tail = program(xs) do match xs do [x, ...later] then later [] then [] done done",
            "total(tail(xs), 0)",
        ),
        (
            "stored",
            "tail = program(xs) do\n  match xs do [x, ...later] then {rest: later} [] then {rest: []} done\ndone",
            "total(tail(xs).rest, 0)",
        ),
        (
            "captured",
            "tail = program(xs) do\n  match xs do [x, ...later] then program() do later done [] then program() do [] done done\ndone",
            "total(tail(xs)(), 0)",
        ),
    ] {
        let src = format!(
            "{WALKS}{define}
f = program(n) do
  xs = build(n, [])
  a = {call}
  a * 1000 + total(xs, 0)
done
f(4)"
        );
        let p = lower(&src);
        assert!(!borrowing(&p).is_empty(), "{why}: {p:#?}");
        outcome(&src);
    }
}

#[test]
fn a_tail_call_that_cannot_lend_keeps_the_owned_version() {
    let src = format!(
        "{WALKS}rest = program(xs) do match xs do [x, ...later] then later [] then [] done done
skip = program(xs, sum) do
  match xs do
    [x, ...later] then skip(rest(later), sum + x)
    [] then sum
  done
done
f = program(n) do
  xs = build(n, [])
  a = skip(xs, 0)
  a * 1000 + total(xs, 0)
done
f(10)"
    );
    assert_eq!(outcome(&src).value, Value::Int(25_055));
}

#[test]
fn a_record_both_lent_and_moved_in_one_call_outlives_the_call() {
    let both = "keep = program(a, b) do {v: a.v + b.v, w: b.w} done\n";
    for args in ["r, r", "r, {v: 5, w: 6}", "{v: 5, w: 6}, r"] {
        let src = format!(
            "{NORM}{both}f = program(r) do
  a = norm(keep({args}))
  a + norm(r) + r.v
done
f({{v: 1, w: 2}})"
        );
        outcome(&src);
    }
    let src = "add = program(a, b) do {v: a.v + b.v, w: a.w + b.w} done
f = program(r) do
  s = add(r, r)
  s.v * 100 + r.w
done
f({v: 1, w: 2})";
    assert_eq!(outcome(src).value, Value::Int(202));
}

#[test]
fn strings_and_lists_read_by_a_leaf_are_lent() {
    let src = "first = program(xs) do 0 + (match xs do [x, ...later] then x [] then 0 done) done
f = program(n) do
  xs = link(n, [])
  a = 1 + first(xs)
  b = 1 + first(xs)
  c = match xs do [x, ...later] then x [] then 0 done
  a * 100 + b * 10 + c
done
f(4)";
    let p = lower(src);
    assert!(p.funcs.iter().any(|f| !f.borrowed.is_empty()), "{p:#?}");
    assert_eq!(outcome(src).value, Value::Int(554));
}

#[test]
fn a_record_that_outlives_the_read_is_not_borrowed() {
    // Only `norm` borrows, from a caller that keeps the record; `f`, and what it calls, never do.
    for (why, define, call) in [
        ("returned", "f = program(r) do r done", "f(make())"),
        (
            "stored in a record",
            "f = program(r) do {all: r} done",
            "f(make()).all",
        ),
        (
            "stored in a list",
            "f = program(r) do link(r, []) done",
            "expect(item(f(make()), 0), \"one\")",
        ),
        (
            "captured by a closure",
            "f = program(r) do program() do r done done",
            "f(make())()",
        ),
        (
            "sent on a channel",
            "talk = channel()\nf = program(r) do talk.send(r) done\nsent = program() do\n  f(make());\n  talk.receive()\ndone",
            "sent()",
        ),
        (
            "passed to spawn",
            "f = program(r) do spawn(program() do r done) done",
            "unwrap(f(make()).receive())",
        ),
        (
            "passed to an unknown function",
            "f = program(r, g) do g(r) done",
            "f(make(), same)",
        ),
        (
            "passed on",
            "g = program(r) do r.v done\nf = program(r) do g(r) + 0 done",
            "{v: f(make()), w: 0}",
        ),
    ] {
        let src = format!(
            "{NORM}same = program(x) do x done
make = program() do {{v: 7, w: 1}} done
{define}
got = {call}
a = norm(got)
a + got.v"
        );
        let p = lower(&src);
        assert_eq!(lent_pairs(&p), 1, "{why}: {p:#?}");
        outcome(&src);
    }
}

#[test]
fn a_tail_call_of_a_value_this_function_owns_lends_nothing() {
    for src in [
        "f = program(r) do norm(r) done\nf({v: 1, w: 2}) + norm({v: 3, w: 4})",
        "g = norm\ng({v: 1, w: 2}) + norm({v: 3, w: 4})",
    ] {
        let src = format!("{NORM}{src}");
        let p = lower(&src);
        assert_eq!(lent_pairs(&p), 0, "{p:#?}");
        assert_eq!(outcome(&src).value, Value::Int(46));
    }
}

#[test]
fn a_loop_and_mutual_recursion_lend_the_same_record_every_step() {
    let src = format!(
        "{NORM}count = program(n, acc, r) do
  if n == 0 then acc else count(n - 1, acc + norm(r), r) done
done
even = program(n, acc, r) do
  if n == 0 then acc else odd(n - 1, acc + norm(r), r) done
done
odd = program(n, acc, r) do
  if n == 0 then acc else even(n - 1, acc - norm(r), r) done
done
r = {{v: 1, w: 2}}
a = count(10000, 0, r)
b = even(10001, 0, r)
c = norm(r)
a + b + c + r.w - 2"
    );
    let p = lower(&src);
    assert_eq!(lent_pairs(&p), 4, "norm and the three loops: {p:#?}");
    assert_eq!(dups(&p), 0, "{p:#?}");
    assert_eq!(outcome(&src).value, Value::Int(120_000 + 12 + 12));
}

#[test]
fn a_program_that_stops_inside_a_borrowing_function_releases_nothing_twice() {
    let src = "over = program(r, d) do r.v // d done
f = program(r) do over(r, 0) + over(r, 1) done
f({v: 1, w: 2})";
    assert_eq!(
        run(&lower(src)),
        Err(InterpError::Trap("division by zero".to_string()))
    );
}

#[test]
fn a_list_of_records_passed_on_whole_is_still_unpacked_around_its_record() {
    let src = "make = program(i, acc) do
  if i == 0 then acc else make(i - 1, link({p: {x: i}, n: i}, acc)) done
done
walk = program(ps, sum) do
  match ps do
    [q, ...later] then walk(later, sum + q.p.x + q.p.x)
    [] then sum
  done
done
walk(make(5, []), 0)";
    let p = lower(src);
    assert_eq!(unpacks(&p), 1, "{p:#?}");
    assert!(takes(&p) > 0, "{p:#?}");
    assert_eq!(outcome(src).value, Value::Int(30));
}

/// `go` calls itself with its lists rotated and with the first one replaced, so its calls can
/// lend every set of them.
fn rotating(k: usize) -> String {
    let ps: Vec<String> = (0..k).map(|i| format!("p{i}")).collect();
    let all = ps.join(", ");
    let rotated = [&ps[1..], &ps[..1]].concat().join(", ");
    let fresh = [&["[n]".to_string()], &ps[1..]].concat().join(", ");
    let reads: Vec<String> = ps.iter().map(|p| format!("size({p})")).collect();
    format!(
        "size = program(xs) do
  match xs do
    [x, ...later] then 1 + size(later)
    [] then 0
  done
done
go = program(n, {all}) do
  if n < 1 then {reads} else if n == 3 then go(n - 1, {fresh}) else go(n - 1, {rotated}) done done
done
xs = [1, 2, 3]
go(2 * {k}, {xs}) * 10 + size(xs)
",
        reads = reads.join(" + "),
        xs = vec!["xs"; k].join(", "),
    )
}

#[test]
fn borrowing_versions_grow_with_the_program_and_not_with_the_sets_a_call_can_lend() {
    let measure = |k| {
        let p = lower(&rotating(k));
        (p.funcs.len(), count(&p, |_| true))
    };
    let (funcs, small) = measure(4);
    let (more_funcs, large) = measure(12);
    assert_eq!(more_funcs, funcs, "one borrowing version at most");
    assert!(large < 4 * small, "{small} nodes at 4 lists, {large} at 12");
    outcome(&rotating(12));
}

/// `main` lends `both` its two lists, so the borrowing version borrows both. A call that can
/// lend only the first therefore calls the owned form, and gives the borrowed one away.
#[test]
fn a_borrowed_value_given_to_an_owned_parameter_takes_its_own_reference() {
    let prelude = "size = program(xs, sum) do
  match xs do
    [x, ...later] then size(later, sum + x)
    [] then sum
  done
done
both = program(xs, ys) do size(xs, 0) * 10 + size(ys, 0) done
";
    for (why, part) in [
        (
            "a parameter",
            "f = program(xs, n) do 1 + both(xs, [n]) + size(xs, 0) done
xs = [1, 2, 3]
print(both(xs, xs));
f(xs, 1) * 100 + size(xs, 0)",
        ),
        (
            "a parameter, in a tail call",
            "f = program(xs, n) do both(xs, [n]) done
xs = [1, 2, 3]
print(both(xs, xs));
f(xs, 1) * 100 + size(xs, 0)",
        ),
        (
            "a part read out of a parameter",
            "f = program(xss, n) do
  match xss do
    [xs, ...later] then 1 + both(xs, [n]) + size(xs, 0)
    [] then 0
  done
done
xss = [[1, 2, 3]]
a = head(xss)
print(both(a, a));
print(size(a, 0));
f(xss, 1) * 100 + f(xss, 1)",
        ),
        (
            "a part read out of a parameter, in a tail call",
            "f = program(xss, n) do
  match xss do
    [xs, ...later] then both(xs, [n])
    [] then 0
  done
done
xss = [[1, 2, 3]]
a = head(xss)
print(both(a, a));
print(size(a, 0));
f(xss, 1) * 100 + f(xss, 1)",
        ),
    ] {
        let part = if part.contains("head(") {
            format!(
                "head = program(xss) do
  match xss do
    [xs, ...later] then xs
    [] then []
  done
done
{part}"
            )
        } else {
            part.to_string()
        };
        let src = format!("{prelude}{part}");
        let p = lower(&src);
        assert!(
            p.funcs
                .iter()
                .filter(|f| !f.borrowed.is_empty())
                .any(retains_a_borrowed_local),
            "{why}: {p:#?}"
        );
        outcome(&src);
    }
}

fn retains_a_borrowed_local(f: &Func) -> bool {
    let mut found = false;
    f.body
        .for_each_node(&mut |e| found |= matches!(e, Expr::Dup(x) if f.borrowed.contains(x)));
    found
}
