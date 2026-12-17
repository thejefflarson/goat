//! How a tag's payload is read at 0, 1 and several values: a bare tag holds no
//! slot, a single value holds one slot (even when the value is itself a
//! record), and several values hold one slot each, labelled `0`, `1`, ... in
//! argument order.

use conformance::Runtime;
use conformance::run;

fn a_bare_tag_a_single_value_and_several_values_each_run(runtime: Runtime) {
    let src = "tag T = Bare | One(Number) | Two(Number, Number) | Three(Number, Number, Number) \
               total = program(t) do match t do \
                 Bare then 0 \
                 One(a) then a \
                 Two(a, b) then a * 10 + b \
                 Three(a, b, c) then a * 100 + b * 10 + c \
               done done \
               print(total(Bare) + total(One(5)) + total(Two(1, 2)) + total(Three(1, 2, 3)));";
    assert_eq!(run(runtime, src), "140");
}

fn a_single_record_value_stays_one_slot(runtime: Runtime) {
    let src = "tag T = Wrap({x: Number, y: Number}) \
               sum = program(t) do match t do Wrap(p) then p.x + p.y done done \
               print(sum(Wrap({x: 3, y: 4})));";
    assert_eq!(run(runtime, src), "7");
}

fn the_whole_payload_of_a_multi_value_tag_can_be_rebound_and_rebuilt(runtime: Runtime) {
    let src = "tag T = Pair(Number, Number) \
               swap = program(t) do match t do Pair(p) then Pair(p) done done \
               first = program(t) do match swap(t) do Pair(a, b) then a * 10 + b done done \
               print(first(Pair(4, 2)));";
    assert_eq!(run(runtime, src), "42");
}

fn a_two_field_recursive_payload_runs(runtime: Runtime) {
    let src = "tag Chain = Stop | More(Number, Chain) \
               sum = program(c) do match c do Stop then 0 More(n, rest) then n + sum(rest) done done \
               print(sum(More(1, More(2, More(3, Stop)))));";
    assert_eq!(run(runtime, src), "6");
}

conformance::suite!(Wasmtime Wamr Native; a_bare_tag_a_single_value_and_several_values_each_run a_single_record_value_stays_one_slot the_whole_payload_of_a_multi_value_tag_can_be_rebound_and_rebuilt a_two_field_recursive_payload_runs);
