//! A program's own tags win over the prelude's (ADR 0016) on every runtime, and the prelude's
//! functions keep their own.

use conformance::{Runtime, run};

fn a_program_tag_prints_its_own_name(runtime: Runtime) {
    let src = "tag Prize = Found(Number) | Nope \
               print(Found(1)); print(Nope); print({a: [Found(2)]}); print(describe(Found(3)));";
    assert_eq!(
        run(runtime, src),
        "Found(1)\nNope\n{a: [Found(2)]}\nValTag(\"Found\", [ValNumber(3)])"
    );
}

fn list_syntax_still_means_the_preludes_list(runtime: Runtime) {
    let src = "tag Empty | Full tag Chain = Link | Rope \
               xs = [1, 2]; print(xs); \
               for x in xs do print(x) done; \
               match xs do [a, ...rest] then print(rest) else print(0) done; \
               print([Empty, Full]); print([Link, Rope]);";
    assert_eq!(
        run(runtime, src),
        "[1, 2]\n1\n2\n[2]\n[Empty, Full]\n[Link, Rope]"
    );
}

fn the_preludes_lookups_keep_their_own_tags(runtime: Runtime) {
    let src = "tag Maybe = Missing | Found(_) \
               talk = channel(); print(talk.try_receive()); \
               talk.send(Found(3)); print(talk.try_receive()); \
               job = spawn(program() do Missing done); print(job.receive()); print(job.try_receive()); \
               d = dict().set(1, Found(4)); print(d.get(1)); print(d.get(2));";
    assert_eq!(
        run(runtime, src),
        "Missing\nFound(Found(3))\nMissing\nFound(Missing)\nFound(Found(4))\nMissing"
    );
}

conformance::suite!(Wasmtime Wamr Native; a_program_tag_prints_its_own_name list_syntax_still_means_the_preludes_list the_preludes_lookups_keep_their_own_tags);
