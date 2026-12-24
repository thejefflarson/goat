//! A program's own tags win over the prelude's (ADR 0016) on every runtime, and the prelude's
//! functions keep their own.

use conformance::{Runtime, run};

fn a_program_tag_prints_its_own_name(runtime: Runtime) {
    let src = "tag Prize = Some(Number) | Nope \
               print(Some(1)); print(Nope); print({a: [Some(2)]}); print(describe(Some(3)));";
    assert_eq!(
        run(runtime, src),
        "Some(1)\nNope\n{a: [Some(2)]}\nValTag(\"Some\", [ValNumber(3)])"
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
    let src = "tag Maybe = None | Some(_) \
               talk = channel(); print(talk.try_receive()); \
               talk.send(Some(3)); print(talk.try_receive()); \
               job = spawn(program() do None done); print(job.receive()); print(job.try_receive()); \
               d = dict().set(1, Some(4)); print(d.get(1)); print(d.get(2));";
    assert_eq!(
        run(runtime, src),
        "None\nSome(Some(3))\nOk(None)\nSome(Ok(None))\nSome(Some(4))\nNone"
    );
}

fn the_preludes_results_keep_their_own_tags(runtime: Runtime) {
    let src = "tag Answer = Ok(_) | Err(_) \
               mine = [Ok(1), Err(2)]; print(mine); \
               theirs = ok_or(first([3]), \"none\"); print(theirs); \
               print(unwrap(theirs)); print(to_option(ok_or(first([]), \"none\")));";
    assert_eq!(run(runtime, src), "[Ok(1), Err(2)]\nOk(3)\n3\nNone");
}

conformance::suite!(Wasmtime Wamr Native; the_preludes_results_keep_their_own_tags a_program_tag_prints_its_own_name list_syntax_still_means_the_preludes_list the_preludes_lookups_keep_their_own_tags);
