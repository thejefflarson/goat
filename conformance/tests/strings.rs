//! `byte_length` and `byte_at` read inside a string's UTF-8 bytes (ADR 0009).
//! Every program runs on the MIR interpreter and as wasm under wasmtime, on
//! both profiles, and the backends must agree and leave nothing allocated.

use conformance::Runtime;
use std::fs;

use goat::Profile::{self, Desktop, Embedded};
use goat_mir::interp::{self, InterpError};

use conformance::{compiled_on, interpret_on};

const OUT_OF_RANGE: &str = "this position is outside the string";
const NEGATIVE_COUNT: &str = "a slice can't take fewer than 0 bytes";
const BEFORE_START: &str = "this slice starts before the text";
const PAST_END: &str = "this slice goes past the end of the text";
const CUTS_CHARACTER: &str = "this slice cuts a character in half";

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
                format!("Some(\"{one}\")"),
                "{text} {at}"
            );
            let from_end = at as i64 - chars.len() as i64;
            assert_eq!(
                run(runtime, &format!("print(char_at(\"{text}\", {from_end}))")),
                format!("Some(\"{one}\")"),
                "{text} {from_end}"
            );
            assert_eq!(
                run(
                    runtime,
                    &format!("print(char_at(\"{text}\", {at}) == Some(\"{one}\"))")
                ),
                "true",
                "{text} {at}"
            );
        }
    }
}

fn a_character_is_a_string_of_its_own(runtime: Runtime) {
    assert_eq!(
        run(
            runtime,
            "print(byte_length(expect(char_at(\"a日b\", 1), \"c\")))"
        ),
        "3"
    );
    assert_eq!(
        run(
            runtime,
            "print(char_count(expect(char_at(\"a日b\", 1), \"c\")))"
        ),
        "1"
    );
    assert_eq!(
        run(runtime, "print(char_at(\"ab\", 0) == char_at(\"ba\", 1))"),
        "true"
    );
    assert_eq!(
        run(runtime, "print(char_at(\"ab\", 0) == char_at(\"ab\", 1))"),
        "false"
    );
}

fn char_at_outside_the_string_is_none(runtime: Runtime) {
    for src in [
        "char_at(\"\", 0)",
        "char_at(\"\", -1)",
        "char_at(\"日本\", 2)",
        "char_at(\"日本\", 3)",
        "char_at(\"日本\", -3)",
        "char_at(\"abc\", 0 - 2147483647 - 1)",
        "char_at(\"abc\", 2147483647)",
    ] {
        assert_eq!(run(runtime, src), "None", "{src}");
    }
}

fn many_one_character_strings_are_built_and_freed(runtime: Runtime) {
    let src = "walk = program(s, at, same) do
  if at >= char_count(s)
    then same
    else
      more = if char_at(s, at) == Some(\"é\") then same + 1 else same done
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
    assert_eq!(
        run(runtime, "at = char_at\nprint(at(\"日本\", 1))"),
        "Some(\"本\")"
    );
}

fn the_letters_example_prints_each_character(runtime: Runtime) {
    let path = format!("{}/../examples/letters.goat", env!("CARGO_MANIFEST_DIR"));
    assert_eq!(
        run(runtime, &fs::read_to_string(path).unwrap()),
        "g\no\na\nt\n \né\n日\n🐐"
    );
}

fn join_text_appends_one_string_to_another(runtime: Runtime) {
    assert_eq!(
        run(runtime, "print(join_text(\"hello, \", \"goat\"))"),
        "hello, goat"
    );
    assert_eq!(run(runtime, "print(join_text(\"é\", \"日🐐\"))"), "é日🐐");
    assert_eq!(
        run(runtime, "print(byte_length(join_text(\"é\", \"日\")))"),
        "5"
    );
    assert_eq!(
        run(
            runtime,
            "print(join_text(join_text(\"a\", \"b\"), join_text(\"c\", \"d\")) == \"abcd\")"
        ),
        "true"
    );
}

fn join_text_with_an_empty_string_gives_the_other_back(runtime: Runtime) {
    assert_eq!(run(runtime, "print(join_text(\"\", \"goat\"))"), "goat");
    assert_eq!(run(runtime, "print(join_text(\"goat\", \"\"))"), "goat");
    assert_eq!(
        run(runtime, "print(byte_length(join_text(\"\", \"\")))"),
        "0"
    );
    let kept = "s = join_text(\"a\", \"b\")\nt = join_text(s, \"\")\nu = join_text(\"\", t)\nprint(s == u);\nprint(join_text(s, t))";
    assert_eq!(run(runtime, kept), "true\nabab");
}

fn byte_slice_cuts_a_range_out_of_a_string(runtime: Runtime) {
    for (src, expected) in [
        ("byte_slice(\"hello, goat\", 7, 4)", "goat"),
        ("byte_slice(\"hello, goat\", 0, 5)", "hello"),
        ("byte_slice(\"hello, goat\", 0, 11)", "hello, goat"),
        ("byte_slice(\"hello, goat\", 11, 0)", ""),
        ("byte_slice(\"aé日🐐b\", 1, 2)", "é"),
        ("byte_slice(\"aé日🐐b\", 3, 3)", "日"),
        ("byte_slice(\"aé日🐐b\", 6, 4)", "🐐"),
        ("byte_slice(\"aé日🐐b\", 0, 11)", "aé日🐐b"),
        ("byte_slice(\"\", 0, 0)", ""),
    ] {
        assert_eq!(run(runtime, &format!("print({src})")), expected, "{src}");
    }
}

fn byte_slice_counts_a_negative_start_from_the_end(runtime: Runtime) {
    for (src, expected) in [
        ("byte_slice(\"goat\", -1, 1)", "t"),
        ("byte_slice(\"goat\", -2, 2)", "at"),
        ("byte_slice(\"goat\", -4, 4)", "goat"),
        ("byte_slice(\"goat\", -4, 0)", ""),
        ("byte_slice(\"aé\", -2, 2)", "é"),
        ("n = 0 - 3\nbyte_slice(\"goat\", n, 2)", "oa"),
    ] {
        assert_eq!(run(runtime, &format!("print({src})")), expected, "{src}");
    }
}

fn a_slice_is_a_string_of_its_own(runtime: Runtime) {
    assert_eq!(
        run(runtime, "print(byte_length(byte_slice(\"a日b\", 1, 3)))"),
        "3"
    );
    assert_eq!(
        run(
            runtime,
            "print(byte_slice(\"ab\", 0, 1) == byte_slice(\"ba\", 1, 1))"
        ),
        "true"
    );
    assert_eq!(
        run(
            runtime,
            "print(join_text(byte_slice(\"hello\", 0, 2), byte_slice(\"world\", 3, 2)))"
        ),
        "held"
    );
}

fn every_bad_slice_traps_on_every_backend(runtime: Runtime) {
    for (src, message) in [
        ("byte_slice(\"abc\", 0, -1)", NEGATIVE_COUNT),
        (
            "byte_slice(\"abc\", 0, 0 - 9223372036854775807 - 1)",
            NEGATIVE_COUNT,
        ),
        ("byte_slice(\"abc\", -4, 1)", BEFORE_START),
        (
            "byte_slice(\"abc\", 0 - 9223372036854775807 - 1, 0)",
            BEFORE_START,
        ),
        ("byte_slice(\"\", -1, 0)", BEFORE_START),
        ("byte_slice(\"abc\", 4, 0)", PAST_END),
        ("byte_slice(\"abc\", 9223372036854775807, 0)", PAST_END),
        ("byte_slice(\"abc\", 0, 4)", PAST_END),
        ("byte_slice(\"abc\", 2, 2)", PAST_END),
        ("byte_slice(\"abc\", 1, 9223372036854775807)", PAST_END),
        (
            "byte_slice(\"abc\", 9223372036854775807, 9223372036854775807)",
            PAST_END,
        ),
        ("byte_slice(\"\", 0, 1)", PAST_END),
        ("byte_slice(\"aé\", 2, 1)", CUTS_CHARACTER),
        ("byte_slice(\"aé\", 1, 1)", CUTS_CHARACTER),
        ("byte_slice(\"aé\", 0, 2)", CUTS_CHARACTER),
        ("byte_slice(\"aé\", 2, 0)", CUTS_CHARACTER),
        ("byte_slice(\"🐐\", 1, 3)", CUTS_CHARACTER),
        ("byte_slice(\"🐐\", -3, 1)", CUTS_CHARACTER),
    ] {
        assert_eq!(
            conformance::trap_text(runtime, &format!("print({src})")),
            format!("trap: {message}"),
            "{src}"
        );
    }
}

#[test]
fn a_bad_slice_traps_in_the_interpreter_and_wasm_on_both_profiles() {
    assert_traps("byte_slice(\"abc\", 2, 2)", PAST_END);
    assert_traps("byte_slice(\"aé\", 2, 1)", CUTS_CHARACTER);
    assert_traps("byte_slice(\"abc\", 0, -1)", NEGATIVE_COUNT);
    assert_traps("byte_slice(\"abc\", -4, 1)", BEFORE_START);
}

fn building_in_a_loop_frees_every_intermediate_string(runtime: Runtime) {
    let src = "grow = program(n, text) do
  if n == 0 then text else grow(n - 1, join_text(text, \"é\")) done
done
trim = program(text) do byte_slice(text, 2, byte_length(text) - 2) done
print(byte_length(trim(grow(300, \"\"))))";
    assert_eq!(run(runtime, src), "598");
}

fn the_join_and_slice_functions_work_as_values(runtime: Runtime) {
    assert_eq!(
        run(
            runtime,
            "print(change_each([\"a\", \"\"], program(s) do join_text(s, \"!\") done))"
        ),
        "[\"a!\", \"!\"]"
    );
    assert_eq!(
        run(runtime, "cut = byte_slice\nprint(cut(\"goat\", 1, 2))"),
        "oa"
    );
}

fn the_building_text_example_prints_its_text(runtime: Runtime) {
    let path = format!(
        "{}/../examples/building_text.goat",
        env!("CARGO_MANIFEST_DIR")
    );
    assert_eq!(
        run(runtime, &fs::read_to_string(path).unwrap()),
        "hello, goat\ngoat\nscore: 2026\ntemperature: -40"
    );
}

conformance::suite!(Wasmtime Native; byte_length_counts_ascii byte_length_counts_bytes_not_characters the_empty_string_has_no_bytes byte_at_counts_from_zero byte_at_counts_a_negative_position_from_the_end positions_one_past_each_end_trap_on_every_backend byte_at_reads_each_byte_of_a_multi_byte_character byte_at_is_only_checked_when_reached the_functions_work_as_values the_bytes_of_a_string_sum_in_a_loop the_vowels_example_counts_nine char_count_counts_code_points char_at_gives_the_code_point_at_each_position a_character_is_a_string_of_its_own char_at_outside_the_string_is_none many_one_character_strings_are_built_and_freed the_character_functions_work_as_values the_letters_example_prints_each_character join_text_appends_one_string_to_another join_text_with_an_empty_string_gives_the_other_back byte_slice_cuts_a_range_out_of_a_string byte_slice_counts_a_negative_start_from_the_end a_slice_is_a_string_of_its_own every_bad_slice_traps_on_every_backend building_in_a_loop_frees_every_intermediate_string the_join_and_slice_functions_work_as_values the_building_text_example_prints_its_text);
