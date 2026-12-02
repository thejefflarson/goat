//! A numeric sort reaching a record constrains the types of its fields and never
//! its presences: whether a field is there is decided by the program, so a
//! function that does arithmetic on a record and also reads a field keeps the
//! field's presence open. The model of the checker (`bind_prop0` and
//! `bind_row_fin` in `proofs/GoatInfer.v`) pushes a sort onto the fields' type
//! variables alone, as the checker does.

use goat_checker::check;

fn exact_type_of(source: &str) -> Result<String, String> {
    match check(source) {
        Ok(checked) => Ok(checked.typed.root_ty.exact().to_string()),
        Err(errors) => Err(errors[0].message.clone()),
    }
}

const ARITH_AND_READ: &str =
    "f = program(p) do\n a = p + p\n b = p.x\n if true then p else {x: 1} done\ndone\n";

#[test]
fn arithmetic_then_a_read_keeps_the_presence_open() {
    let source = format!("{ARITH_AND_READ}f");
    assert_eq!(
        exact_type_of(&source).as_deref(),
        Ok("({x: Int}) -> {x: Int}")
    );
}

#[test]
fn the_function_applies_to_a_record_with_the_field() {
    let source = format!("{ARITH_AND_READ}f({{x: 2}})");
    assert_eq!(exact_type_of(&source).as_deref(), Ok("{x: Int}"));
}

#[test]
fn the_order_of_the_arithmetic_and_the_read_does_not_matter() {
    let source = "f = program(p) do\n b = p.x\n a = p + p\n if true then p else {x: 1} done\ndone\nf({x: 2})";
    assert_eq!(exact_type_of(source).as_deref(), Ok("{x: Int}"));
}
