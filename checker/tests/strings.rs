//! `byte_length` and `byte_at` read a string's UTF-8 bytes and give `Int`s; `join_text` and
//! `byte_slice` build new strings.

use goat_testkit::turtle::PRELUDE;
use goat_testkit::{exact_type_or_error, spanned_error};

#[test]
fn the_byte_functions_give_ints() {
    assert_eq!(
        exact_type_or_error(PRELUDE, "byte_length(\"hi\")").as_deref(),
        Ok("Int")
    );
    assert_eq!(
        exact_type_or_error(PRELUDE, "byte_at(\"hi\", 1)").as_deref(),
        Ok("Int")
    );
    assert_eq!(
        exact_type_or_error(PRELUDE, "byte_length(\"hi\") + byte_at(\"hi\", 2)").as_deref(),
        Ok("Int")
    );
}

#[test]
fn a_position_is_an_int_so_a_counter_works() {
    assert_eq!(
        exact_type_or_error(PRELUDE, "for i from 1 to 2 do byte_at(\"hi\", i) done").as_deref(),
        Ok("Unit")
    );
}

#[test]
fn only_a_string_has_bytes() {
    assert_eq!(
        exact_type_or_error(PRELUDE, "byte_length(3)"),
        Err("type mismatch: expected `String`, found `Number`".to_string())
    );
    assert_eq!(
        exact_type_or_error(PRELUDE, "byte_at(true, 1)"),
        Err("type mismatch: expected `String`, found `Bool`".to_string())
    );
}

#[test]
fn a_position_is_not_a_string_or_a_float() {
    assert!(exact_type_or_error(PRELUDE, "byte_at(\"hi\", \"1\")").is_err());
    assert!(exact_type_or_error(PRELUDE, "byte_at(\"hi\", 1.5)").is_err());
}

#[test]
fn char_count_gives_an_int_and_char_at_a_string() {
    assert_eq!(
        exact_type_or_error(PRELUDE, "char_count(\"hi\")").as_deref(),
        Ok("Int")
    );
    assert_eq!(
        exact_type_or_error(PRELUDE, "char_at(\"hi\", 1)").as_deref(),
        Ok("[None, Some: String]")
    );
    assert_eq!(
        exact_type_or_error(PRELUDE, "char_at(\"hi\", 1) == Some(\"h\")").as_deref(),
        Ok("Bool")
    );
    assert_eq!(
        exact_type_or_error(PRELUDE, "for i from 1 to 2 do char_at(\"hi\", i) done").as_deref(),
        Ok("Unit")
    );
}

#[test]
fn the_character_functions_reject_misuse() {
    assert_eq!(
        exact_type_or_error(PRELUDE, "char_count(3)"),
        Err("type mismatch: expected `String`, found `Number`".to_string())
    );
    assert_eq!(
        exact_type_or_error(PRELUDE, "char_at(true, 1)"),
        Err("type mismatch: expected `String`, found `Bool`".to_string())
    );
    assert!(exact_type_or_error(PRELUDE, "char_at(\"hi\", \"1\")").is_err());
    assert!(exact_type_or_error(PRELUDE, "char_at(\"hi\", 1.5)").is_err());
    assert_eq!(
        exact_type_or_error(PRELUDE, "char_at(\"hi\")"),
        Err("function expects 2 argument(s) but got 1".to_string())
    );
    assert!(exact_type_or_error(PRELUDE, "char_at(\"hi\", 1) + 1").is_err());
}

#[test]
fn byte_at_needs_both_arguments() {
    assert_eq!(
        exact_type_or_error(PRELUDE, "byte_at(\"hi\")"),
        Err("function expects 2 argument(s) but got 1".to_string())
    );
}

#[test]
fn join_text_gives_a_string() {
    assert_eq!(
        exact_type_or_error(PRELUDE, "join_text(\"a\", \"b\")").as_deref(),
        Ok("String")
    );
    assert!(exact_type_or_error(PRELUDE, "join_text(\"a\", 1)").is_err());
    assert!(exact_type_or_error(PRELUDE, "join_text(1, \"a\")").is_err());
    assert!(exact_type_or_error(PRELUDE, "join_text(\"a\")").is_err());
}

#[test]
fn byte_slice_takes_a_string_and_two_ints() {
    assert_eq!(
        exact_type_or_error(PRELUDE, "byte_slice(\"hello\", 1, 3)").as_deref(),
        Ok("String")
    );
    assert_eq!(
        exact_type_or_error(PRELUDE, "byte_slice(\"hello\", -1, 1) == \"o\"").as_deref(),
        Ok("Bool")
    );
    for bad in [
        "byte_slice(\"hello\", 1)",
        "byte_slice(1, 1, 1)",
        "byte_slice(\"hello\", \"1\", 1)",
        "byte_slice(\"hello\", 1, 1.5)",
    ] {
        assert!(exact_type_or_error(PRELUDE, bad).is_err(), "{bad}");
    }
}

#[test]
fn adding_strings_points_at_join_text() {
    let hint = "`+` adds numbers. To join two texts, write `join_text(a, b)`.";
    for src in ["\"a\" + \"b\"", "1 + \"b\"", "\"a\" + 1"] {
        assert_eq!(
            spanned_error(PRELUDE, src),
            (hint.to_string(), src.to_string()),
            "{src}"
        );
    }
    assert!(
        exact_type_or_error(PRELUDE, "\"a\" - \"b\"")
            .unwrap_err()
            .contains("needs numbers")
    );
}
