//! `trap` takes any text (ADR 0023): the run stops with what the program built, on every
//! runtime, blamed on the line of the call.

use conformance::{Runtime, run, trap_text};
use goat::{HostInterface, HostKind, NoHost, Profile};

/// Source, and the message it stops with.
fn cases() -> Vec<(String, String)> {
    let long = "abcdefgh".repeat(64);
    let case = |src: &str, message: &str| (src.to_string(), message.to_string());
    vec![
        case("why = \"only this\"\ntrap(why)", "only this"),
        case("name = \"goat\"\ntrap(join_text(\"bad \", name))", "bad goat"),
        case("trap(join_text(\"\", \"\"))", ""),
        case(
            "part = \"né 日本 \"\ntrap(join_text(part, \"🐐\"))",
            "né 日本 🐐",
        ),
        (
            "double = program(s, n) do if n < 1 then s else double(join_text(s, s), n - 1) done done\n\
             trap(double(\"abcdefgh\", 6))"
                .into(),
            long,
        ),
        case(
            "fail = program(s) do t = join_text(s, \"!\")\n  r = {m: join_text(t, t)}\n  trap(r.m) done\n\
             fail(join_text(\"a\", \"b\"))",
            "ab!ab!",
        ),
        case(
            "pick = program(words) do match words do [w, ...rest] then trap(w) [] then 0 done done\n\
             pick([join_text(\"first \", \"word\"), \"second\"])",
            "first word",
        ),
        case(
            "why = program() do join_text(\"from \", \"a task\") done\n\
             job = spawn(program() do trap(why()) done);\nunwrap(job.receive())",
            "from a task",
        ),
        case(
            "check = program(n) do if n == 3 then trap(join_text(\"no \", \"three\")) else n done done\n\
             change_together([1, 2, 3, 4], check)",
            "no three",
        ),
        case(
            "stop = program(m) do trap(m) done\nstop(join_text(\"through \", \"a parameter\"))",
            "through a parameter",
        ),
    ]
}

fn a_computed_message_stops_the_program(runtime: Runtime) {
    for (src, message) in cases() {
        assert_eq!(
            trap_text(runtime, &src),
            format!("trap: {message}"),
            "{src}"
        );
    }
}

fn a_trap_not_taken_leaves_nothing_allocated(runtime: Runtime) {
    let src = "name = join_text(\"a\", \"b\")\n\
               f = program(n, m) do if n > 9 then trap(join_text(m, \"?\")) else n done done\n\
               print(f(1, name));\n\
               print(f(2, join_text(name, name)))";
    assert_eq!(run(runtime, src), "1\n2");
}

#[test]
fn every_case_passes_the_mir_verifier() {
    for (src, _) in cases() {
        let checked = goat_testkit::turtle::check(&src).expect("type-checks");
        for profile in [Profile::Desktop, Profile::Embedded] {
            let program = goat_mir::mono_for(&checked, profile).expect("monomorphizes");
            assert_eq!(goat_mir::verify(&program), Ok(()), "{src}");
        }
    }
}

const BLAMED: &str = "name = \"goat\"\n\
                      x = 1\n\
                      trap(join_text(\"bad \", name))";

fn a_computed_trap_points_at_its_line(runtime: Runtime) {
    let host = HostInterface::of(HostKind::Turtle);
    let compiled = || {
        goat::compile(
            BLAMED,
            conformance::wasm_target(runtime, Profile::Desktop),
            &host,
        )
        .map(|c| c.code)
        .expect("compiles")
    };
    let (message, site) = match runtime {
        Runtime::Interp => unreachable!("the interpreter reports no position"),
        Runtime::Wasmtime => goat_wasmtime::run_to_end(&compiled(), NoHost)
            .expect("it runs")
            .result
            .map_err(|s| (s.message, s.site))
            .expect_err("the program traps"),
        Runtime::Wamr => goat_wamr::run_to_end(&compiled(), NoHost)
            .expect("it runs")
            .result
            .map_err(|s| (s.message, s.site))
            .expect_err("the program traps"),
        Runtime::Native if goat_native_driver::clang_available() => {
            goat_native_driver::build(Profile::Desktop, BLAMED, &host)
                .expect("builds")
                .run(NoHost)
                .expect("it runs")
                .result
                .map_err(|s| (s.message, s.site))
                .expect_err("the program traps")
        }
        Runtime::Native => return,
    };
    let rendered = goat::render_trap(BLAMED, &message, site);
    assert!(rendered.starts_with("trap: 3:1: bad goat"), "{rendered}");
}

conformance::suite!(
    Interp Wasmtime Wamr Native;
    a_computed_message_stops_the_program
    a_trap_not_taken_leaves_nothing_allocated
);

mod position {
    use super::*;
    conformance::suite!(Wasmtime Wamr Native; a_computed_trap_points_at_its_line);
}
