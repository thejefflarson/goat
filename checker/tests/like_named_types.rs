//! A message that sets two types side by side has to name them apart, even when
//! they are usually written the same: `Int` and `Float` both read `Number`, and
//! two modules' foreign types can share a short name.

use goat_testkit::turtle::PRELUDE;
use goat_testkit::{accepted, errors_of, first_error, spanned_error};

const WHOLE_FOR_FRACTION: &str = "type mismatch: `/` needs a number that can have a fraction, but \
    this one also has to be a whole number. Multiply a whole number by `1.0` before you divide it, \
    or use `round`, `floor` or `truncate` where a whole number is needed";

const BOX: &str = "tag Box = Box(_) | Nothing\n";
const OPEN: &str = "open = program(b) do match b do Box(x) then x / 2 Nothing then 0.5 done done\n";

const FOREIGN: &str = "image = foreign type \"canvas\" \"image\"\n\
                       icon = foreign type \"svg\" \"image\"\n\
                       load = foreign \"canvas\" \"load\" (String) -> image\n\
                       fetch = foreign \"svg\" \"fetch\" (String) -> icon\n";

fn assert_error(source: &str, message: &str, at: &str) {
    assert_eq!(
        spanned_error(PRELUDE, source),
        (message.to_string(), at.to_string()),
        "{source}"
    );
}

#[test]
fn a_whole_number_in_a_tag_that_is_divided() {
    let w = "w = floor(3.7)\n";
    for source in [
        format!("{BOX}{w}{OPEN}print(open(Box(w)))"),
        format!("{BOX}{OPEN}{w}print(open(Box(w)))"),
    ] {
        assert_error(&source, WHOLE_FOR_FRACTION, "open(Box(w))");
    }
}

#[test]
fn a_divided_number_that_is_also_an_index() {
    assert_error(
        "f = program(x) do\n  y = x / 2;\n  item([1, 2], x)\ndone",
        WHOLE_FOR_FRACTION,
        "item([1, 2], x)",
    );
}

#[test]
fn whole_numbers_given_to_a_function_that_divides_one_by_the_other() {
    let source = "f = program(g) do g(floor(1.5), floor(2.5)) done;\n\
                  print(f(program(x, y) do x / y done))";
    assert_error(source, WHOLE_FOR_FRACTION, "f(program(x, y) do x / y done)");
}

#[test]
fn the_advice_for_a_whole_number_checks() {
    for source in [
        format!("{BOX}{OPEN}print(open(Box(floor(3.7) * 1.0)))"),
        "f = program(x) do\n  y = x / 2;\n  item([1, 2], floor(x))\ndone\nprint(f(3))".to_string(),
        "f = program(g) do g(floor(1.5) * 1.0, floor(2.5) * 1.0) done;\n\
         print(f(program(x, y) do x / y done))"
            .to_string(),
    ] {
        accepted(PRELUDE, &source);
    }
}

#[test]
fn an_update_that_gives_a_whole_field_a_fraction() {
    assert_error(
        "q = {a: floor(1.5)}\nr = {...q, a: 2.5}",
        "`a` is a whole number in `q`, and `{...q, a: …}` keeps each field's type, so `a` can't \
         become a number with a fraction. Make the new value whole with `round`, `floor` or \
         `truncate`, or give it its own field.",
        "2.5",
    );
    accepted(PRELUDE, "q = {a: floor(1.5)}\nr = {...q, a: floor(2.5)}");
}

#[test]
fn an_update_that_gives_a_fraction_field_a_whole_number() {
    assert_error(
        "q = {a: 2.5}\nr = {...q, a: floor(1.5)}",
        "`a` is a number with a fraction in `q`, and `{...q, a: …}` keeps each field's type, so \
         `a` can't become a whole number. Multiply the new value by `1.0`, or give it its own field.",
        "floor(1.5)",
    );
    accepted(PRELUDE, "q = {a: 2.5}\nr = {...q, a: floor(1.5) * 1.0}");
}

#[test]
fn two_open_fields_that_differ_only_in_the_kind_of_number() {
    let source = "f = program(p, q) do x = {...p, a: floor(1.5)}\n y = {...q, a: 2.5}\n \
                  if true then p else q done;\n t = p.a\n t done\n1";
    assert_eq!(
        first_error(PRELUDE, source).message,
        "`a` is a whole number in one record and a number with a fraction in the other, so \
         neither can have it"
    );
}

#[test]
fn a_parameter_compared_with_two_functions_that_differ_in_the_kind_of_number() {
    let source = "f = program(g) do\n  a = program(x) do floor(x) done == g;\n  \
                  program(x) do x done == g\ndone";
    let errors = errors_of(PRELUDE, source);
    assert!(
        errors.iter().any(|e| e.message.starts_with(
            "`g` gets a whole number here and a number with a fraction there, but a function"
        )),
        "{errors:?}"
    );
}

#[test]
fn foreign_types_with_one_short_name() {
    assert_error(
        &format!("{FOREIGN}if true then load(\"a\") else fetch(\"a\") done"),
        "type mismatch: expected `canvas.image`, found `svg.image`",
        "fetch(\"a\")",
    );
    assert_error(
        &format!("{FOREIGN}p = {{v: load(\"a\")}}\nq = {{...p, v: fetch(\"a\")}}"),
        "`v` is `canvas.image` in `p`, and `{...p, v: …}` keeps each field's type, so `v` can't \
         become `svg.image`. To keep the text too, give it its own field, like `v_text`.",
        "fetch(\"a\")",
    );
}

#[test]
fn a_parameter_given_two_records_that_read_alike() {
    let source = format!(
        "{FOREIGN}f = program(r) do\n  a = {{v: load(\"a\")}} == r;\n  {{v: fetch(\"a\")}} == r\ndone"
    );
    assert_eq!(
        first_error(PRELUDE, &source).message,
        "`r` gets `{v: image}` here and a different `{v: image}` there, but a value you pass in \
         can only be one kind of thing.\nPass a separate value for each kind, or give it a name \
         with `=` where you use it."
    );
}
