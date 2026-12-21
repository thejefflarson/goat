//! `byte_length` and `byte_at` read inside a string's UTF-8 bytes (ADR 0009).
//! Every program runs on the MIR interpreter and as wasm under wasmtime, on
//! both profiles, and the backends must agree and leave nothing allocated.

use conformance::Runtime;
use std::fs;

use goat::Profile::{self, Desktop, Embedded};
use goat_mir::interp::{self, InterpError};

use conformance::{compiled_on, interpret_on};

const OUT_OF_RANGE: &str = "this position is outside the string";

fn run_on(runtime: Runtime, profile: Profile, src: &str) -> String {
    let (expected, live) = interpret_on(
        profile,
        goat::hosts::turtle::PRELUDE,
        src,
        &mut goat::NoHost,
    );
    assert_eq!(live, 0, "interpreter leaked on {profile:?}: {src}");
    let (printed, wasm_live) = compiled_on(runtime, profile, goat::hosts::turtle::PRELUDE, src);
    assert_eq!(wasm_live, 0, "wasm leaked on {profile:?}: {src}");
    assert_eq!(
        printed, expected,
        "wasm differs from interp on {profile:?}: {src}"
    );
    expected.join("\n")
}

fn run(runtime: Runtime, src: &str) -> String {
    let desktop = run_on(runtime, Desktop, src);
    assert_eq!(
        run_on(runtime, Embedded, src),
        desktop,
        "profiles differ: {src}"
    );
    desktop
}

fn assert_traps(src: &str, message: &str) {
    for profile in [Desktop, Embedded] {
        let checked = goat_testkit::turtle::check(src).expect("type-checks");
        let program = goat_mir::mono_for(&checked, profile).expect("monomorphizes");
        assert_eq!(goat_mir::verify(&program), Ok(()), "{src}");
        assert_eq!(
            interp::run(&program),
            Err(InterpError::Trap(message.into())),
            "interpreter on {profile:?}: {src}"
        );
        let (wasm, _) = goat::compile(
            src,
            goat::Target::Wasm(profile),
            &goat::HostInterface::of(goat::HostKind::Turtle),
        )
        .map(|c| (c.code, c.warnings))
        .expect("compiles");
        let error = goat_cli::run(&wasm).err().expect("wasm should trap");
        assert_eq!(
            error,
            format!("trap: {message}"),
            "wasm on {profile:?}: {src}"
        );
    }
}

fn byte_length_counts_ascii(runtime: Runtime) {
    assert_eq!(run(runtime, "print(byte_length(\"hello\"))"), "5");
    assert_eq!(run(runtime, "print(byte_length(\"a\"))"), "1");
}

fn byte_length_counts_bytes_not_characters(runtime: Runtime) {
    assert_eq!(run(runtime, "print(byte_length(\"é\"))"), "2");
    assert_eq!(run(runtime, "print(byte_length(\"héllo\"))"), "6");
    assert_eq!(run(runtime, "print(byte_length(\"日本\"))"), "6");
    assert_eq!(run(runtime, "print(byte_length(\"🐐\"))"), "4");
}

fn the_empty_string_has_no_bytes(runtime: Runtime) {
    assert_eq!(run(runtime, "print(byte_length(\"\"))"), "0");
    assert_traps("byte_at(\"\", 0)", OUT_OF_RANGE);
}

fn byte_at_counts_from_zero(runtime: Runtime) {
    assert_eq!(run(runtime, "print(byte_at(\"abc\", 0))"), "97");
    assert_eq!(run(runtime, "print(byte_at(\"abc\", 1))"), "98");
    assert_eq!(run(runtime, "print(byte_at(\"abc\", 2))"), "99");
}

fn byte_at_counts_a_negative_position_from_the_end(runtime: Runtime) {
    assert_eq!(run(runtime, "print(byte_at(\"abc\", -1))"), "99");
    assert_eq!(run(runtime, "print(byte_at(\"abc\", -2))"), "98");
    assert_eq!(run(runtime, "print(byte_at(\"abc\", -3))"), "97");
    assert_eq!(run(runtime, "print(byte_at(\"é\", -1))"), "169");
    assert_eq!(run(runtime, "n = 0 - 1\nprint(byte_at(\"abc\", n))"), "99");
}

fn byte_at_reads_each_byte_of_a_multi_byte_character(runtime: Runtime) {
    assert_eq!(run(runtime, "print(byte_at(\"é\", 0))"), "195");
    assert_eq!(run(runtime, "print(byte_at(\"é\", 1))"), "169");
    assert_eq!(run(runtime, "print(byte_at(\"🐐\", 3))"), "144");
}

#[test]
fn byte_at_outside_the_string_traps() {
    assert_traps("byte_at(\"abc\", 3)", OUT_OF_RANGE);
    assert_traps("byte_at(\"abc\", 4)", OUT_OF_RANGE);
    assert_traps("byte_at(\"abc\", -4)", OUT_OF_RANGE);
    assert_traps("byte_at(\"abc\", 0 - 2147483647 - 1)", OUT_OF_RANGE);
    assert_traps("byte_at(\"é\", 2)", OUT_OF_RANGE);
}

fn positions_one_past_each_end_trap_on_every_backend(runtime: Runtime) {
    for src in [
        "byte_at(\"abc\", 3)",
        "byte_at(\"abc\", -4)",
        "byte_at(\"\", 0)",
        "byte_at(\"\", -1)",
        "char_at(\"日本\", 2)",
        "char_at(\"日本\", -3)",
        "char_at(\"\", 0)",
        "char_at(\"\", -1)",
        "char_at(\"abc\", 0 - 2147483647 - 1)",
        "char_at(\"abc\", 2147483647)",
    ] {
        assert_eq!(
            conformance::trap_text(runtime, src),
            format!("trap: {OUT_OF_RANGE}"),
            "{src}"
        );
    }
}

#[test]
fn a_trap_after_output_keeps_the_output() {
    assert_traps("shown = print(1)\nbyte_at(\"x\", 1) + 1", OUT_OF_RANGE);
}

fn byte_at_is_only_checked_when_reached(runtime: Runtime) {
    assert_eq!(
        run(runtime, "print(if 1 > 2 then byte_at(\"\", 0) else 7 done)"),
        "7"
    );
}

fn the_functions_work_as_values(runtime: Runtime) {
    assert_eq!(
        run(
            runtime,
            "print(change_each([\"a\", \"hello\", \"\"], byte_length))"
        ),
        "[1, 5, 0]"
    );
    let read = "first_byte = program(s) do byte_at(s, 0) done\n";
    assert_eq!(
        run(
            runtime,
            &format!("{read}print(change_each([\"a\", \"b\"], first_byte))")
        ),
        "[97, 98]"
    );
    assert_eq!(run(runtime, "at = byte_at\nprint(at(\"abc\", 1))"), "98");
}

fn the_bytes_of_a_string_sum_in_a_loop(runtime: Runtime) {
    let src = "total = program(s, at, sum) do \
                 if at >= byte_length(s) then sum else total(s, at + 1, sum + byte_at(s, at)) done \
               done \
               print(total(\"goat\", 0, 0))";
    assert_eq!(run(runtime, src), "427");
}

fn the_vowels_example_counts_nine(runtime: Runtime) {
    let path = format!("{}/../examples/vowels.goat", env!("CARGO_MANIFEST_DIR"));
    assert_eq!(run(runtime, &fs::read_to_string(path).unwrap()), "9");
}

fn char_count_counts_code_points(runtime: Runtime) {
    for (text, count) in [
        ("", 0),
        ("hello", 5),
        ("héllo", 5),
        ("日本", 2),
        ("🐐", 1),
        ("👍🏽", 2),
        ("👨‍👩‍👧", 5),
    ] {
        assert_eq!(
            run(runtime, &format!("print(char_count(\"{text}\"))")),
            count.to_string(),
            "{text}"
        );
    }
}

fn char_at_gives_the_code_point_at_each_position(runtime: Runtime) {
    for (text, chars) in [
        ("abc", &["a", "b", "c"][..]),
        ("héé", &["h", "é", "é"]),
        ("日本", &["日", "本"]),
        ("a🐐b", &["a", "🐐", "b"]),
        ("👍🏽", &["👍", "🏽"]),
        ("👨‍👩‍👧", &["👨", "\u{200d}", "👩", "\u{200d}", "👧"]),
    ] {
        for (at, one) in chars.iter().enumerate() {
            assert_eq!(
                run(runtime, &format!("print(char_at(\"{text}\", {at}))")),
                *one,
                "{text} {at}"
            );
            let from_end = at as i64 - chars.len() as i64;
            assert_eq!(
                run(runtime, &format!("print(char_at(\"{text}\", {from_end}))")),
                *one,
                "{text} {from_end}"
            );
            assert_eq!(
                run(
                    runtime,
                    &format!("print(char_at(\"{text}\", {at}) == \"{one}\")")
                ),
                "true",
                "{text} {at}"
            );
        }
    }
}

fn a_character_is_a_string_of_its_own(runtime: Runtime) {
    assert_eq!(
        run(runtime, "print(byte_length(char_at(\"a日b\", 1)))"),
        "3"
    );
    assert_eq!(run(runtime, "print(char_count(char_at(\"a日b\", 1)))"), "1");
    assert_eq!(
        run(runtime, "print(char_at(\"ab\", 0) == char_at(\"ba\", 1))"),
        "true"
    );
    assert_eq!(
        run(runtime, "print(char_at(\"ab\", 0) == char_at(\"ab\", 1))"),
        "false"
    );
}

#[test]
fn char_at_outside_the_string_traps() {
    assert_traps("char_at(\"\", 0)", OUT_OF_RANGE);
    assert_traps("char_at(\"日本\", 2)", OUT_OF_RANGE);
    assert_traps("char_at(\"日本\", 3)", OUT_OF_RANGE);
    assert_traps("char_at(\"日本\", -3)", OUT_OF_RANGE);
    assert_traps("char_at(\"abc\", 0 - 2147483647 - 1)", OUT_OF_RANGE);
    assert_traps("char_at(\"abc\", 2147483647)", OUT_OF_RANGE);
}

fn many_one_character_strings_are_built_and_freed(runtime: Runtime) {
    let src = "walk = program(s, at, same) do
  if at >= char_count(s)
    then same
    else
      more = if char_at(s, at) == \"é\" then same + 1 else same done
      walk(s, at + 1, more)
  done
done
again = program(n, total) do
  if n == 0 then total else again(n - 1, total + walk(\"é日🐐éa\", 0, 0)) done
done
print(again(500, 0))";
    assert_eq!(run(runtime, src), "1000");
}

fn the_character_functions_work_as_values(runtime: Runtime) {
    assert_eq!(
        run(
            runtime,
            "print(change_each([\"a\", \"日本\", \"\"], char_count))"
        ),
        "[1, 2, 0]"
    );
    assert_eq!(run(runtime, "at = char_at\nprint(at(\"日本\", 1))"), "本");
}

fn the_letters_example_prints_each_character(runtime: Runtime) {
    let path = format!("{}/../examples/letters.goat", env!("CARGO_MANIFEST_DIR"));
    assert_eq!(
        run(runtime, &fs::read_to_string(path).unwrap()),
        "g\no\na\nt\n \né\n日\n🐐"
    );
}

conformance::suite!(Wasmtime Native; byte_length_counts_ascii byte_length_counts_bytes_not_characters the_empty_string_has_no_bytes byte_at_counts_from_zero byte_at_counts_a_negative_position_from_the_end positions_one_past_each_end_trap_on_every_backend byte_at_reads_each_byte_of_a_multi_byte_character byte_at_is_only_checked_when_reached the_functions_work_as_values the_bytes_of_a_string_sum_in_a_loop the_vowels_example_counts_nine char_count_counts_code_points char_at_gives_the_code_point_at_each_position a_character_is_a_string_of_its_own many_one_character_strings_are_built_and_freed the_character_functions_work_as_values the_letters_example_prints_each_character);
