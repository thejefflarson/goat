//! A spread that updates keeps the record's type, so a model whose methods
//! return updated copies of itself runs through the interpreter and wasm
//! (ADR 0033).

use conformance::Runtime;
use conformance::run;

fn a_spread_over_an_unknown_record_updates_or_extends(runtime: Runtime) {
    let src = "set_x = program(r) do {...r, x: 1} done
        a = set_x({y: 7})
        b = set_x({x: 5, y: 8})
        print(a.x + a.y);
        print(b.x + b.y)";
    assert_eq!(run(runtime, src), "8\n9");
}

fn a_recursive_spread_of_its_parameter_runs(runtime: Runtime) {
    let src = "go = program(s, n) do if s.stop then n else go({...s, stop: true}, n + 1) done done
        print(go({stop: false}, 0))";
    assert_eq!(run(runtime, src), "1");
}

fn an_inner_function_replaces_a_field_of_the_outer_record(runtime: Runtime) {
    let src = "f = program(r) do
            g = program(x) do {...r, id: x} done
            w = g(\"b\")
            c = r.id
            print(c);
            print(w.id)
        done
        h = program(r) do
            g = program(x) do {...r, id: x} done
            w = g(\"s\")
            u = g(1)
            print(w.id);
            print(u.id)
        done
        nested = program(r) do
            h = program() do
                g = program(x, y) do {...r, id: x, k: y} done
                g
            done
            unused = program(x) do {...r, id: x} done
            c = r.id
            d = r.k
            w = h()(\"t\", 2)
            print(join_text(w.id, c));
            print(w.k + d)
        done
        f({id: \"a\"});
        h({});
        nested({id: \"u\", k: 1})";
    assert_eq!(run(runtime, src), "a\nb\ns\n1\ntu\n3");
}

conformance::suite!(Wasmtime Native; a_spread_over_an_unknown_record_updates_or_extends a_recursive_spread_of_its_parameter_runs an_inner_function_replaces_a_field_of_the_outer_record);
