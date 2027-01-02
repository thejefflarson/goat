//! `/` is decided like `+`: after its operands' types settle, so the order the
//! operands are met in cannot change whether a program types (ADR 0012).

use goat_checker::export::certify;
use goat_testkit::exact_type_or_error;
use goat_testkit::turtle::{PRELUDE, check, unify_work};

#[test]
fn a_function_dividing_open_operands_takes_a_record_in_either_statement_order() {
    let record = "{x: Float}";
    for source in [
        "(program(a) do a / a done)({x: 1.0})",
        "f = program(a) do a / a done\nf({x: 1.0})",
        "{x: 1.0} / {x: 3.0}",
        "a = {x: 1.0}\nf = program(b) do b / b done\nf(a)",
        "f = program(a, b) do a / b done\nf({x: 1.0}, {x: 2.0})",
    ] {
        assert_eq!(
            exact_type_or_error(PRELUDE, source).as_deref(),
            Ok(record),
            "{source}"
        );
    }
}

#[test]
fn a_function_dividing_open_operands_takes_a_float() {
    for source in [
        "(program(a) do a / a done)(2.0)",
        "f = program(a) do a / a done\nf(2.0)",
        "f = program(a, b) do a / b done\nf(1.0, 2.0)",
    ] {
        assert_eq!(
            exact_type_or_error(PRELUDE, source).as_deref(),
            Ok("Float"),
            "{source}"
        );
    }
}

#[test]
fn one_function_divides_floats_and_records() {
    let source = "f = program(a) do a / a done\n{p: f(2.0), q: f({x: 1.0})}";
    assert_eq!(
        exact_type_or_error(PRELUDE, source).as_deref(),
        Ok("{p: Float, q: {x: Float}}")
    );
}

#[test]
fn a_numeral_in_a_quotient_record_is_a_float() {
    for source in ["{x: 9} / {x: 3}", "f = program(a) do a / a done\nf({x: 1})"] {
        assert_eq!(
            exact_type_or_error(PRELUDE, source).as_deref(),
            Ok("{x: Float}"),
            "{source}"
        );
    }
}

#[test]
fn a_function_dividing_open_operands_is_polymorphic_in_the_quotient_type() {
    let shown = exact_type_or_error(PRELUDE, "program(a) do a / a done").expect("checks");
    let var = shown
        .strip_prefix("(")
        .and_then(|s| s.split_once(") -> "))
        .expect("a one-argument function");
    assert!(var.0.starts_with('t') && var.0 == var.1, "{shown}");
}

#[test]
fn a_quotient_of_a_record_and_a_number_is_refused_in_either_order() {
    for source in [
        "{x: 1.0} / 2.0",
        "2.0 / {x: 2.0}",
        "f = program(a) do a / 1.0 done\nf({x: 1.0})",
        "f = program(a) do 1.0 / a done\nf({x: 1.0})",
    ] {
        let error = exact_type_or_error(PRELUDE, source).expect_err(source);
        assert!(error.contains("expected"), "{source}: {error}");
    }
}

#[test]
fn a_parameter_divided_by_a_numeral_is_a_float() {
    for source in [
        "f = program(x) do y = x / 2\n x done\nf(3)",
        "f = program(x) do y = 2 / x\n x done\nf(3)",
        "f = program(x) do y = x / 2.0\n x done\nf(3)",
        "v1 = program(v2) do v3 = ((v2) / (214))\n0 + (if false then v2 else v2 done) done\nv4 = program(v5, v6) do v5 done\n0 + (v1(230))",
    ] {
        assert_eq!(
            exact_type_or_error(PRELUDE, source).as_deref(),
            Ok("Float"),
            "{source}"
        );
    }
}

#[test]
fn an_int_field_is_refused_where_a_quotient_type_is_needed() {
    assert_eq!(
        exact_type_or_error(PRELUDE, "{x: round(2.5)} / {x: round(1.5)}").unwrap_err(),
        "type mismatch: expected `Float`, found `Int`"
    );
    assert_eq!(
        exact_type_or_error(PRELUDE, "f = program(a) do a / a done\nf({x: round(2.5)})")
            .unwrap_err(),
        "type mismatch: `/` needs a number that can have a fraction, but this one also has to be a \
         whole number. Multiply a whole number by `1.0` before you divide it, or use `round`, \
         `floor` or `truncate` where a whole number is needed"
    );
}

fn assert_both_orders(params: &str, first: &str, second: &str, result: &str, shown: &str) {
    for (a, b) in [(first, second), (second, first)] {
        let source = format!("f = program({params}) do\n{a}\n{b}\n{result}\ndone\nf");
        let checked = check(&source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        certify(&checked).unwrap_or_else(|e| panic!("{source}: {e}"));
        assert_eq!(
            exact_type_or_error(PRELUDE, &source).as_deref(),
            Ok(shown),
            "{source}"
        );
    }
}

const WHOLE_X: &str = "a = unwrap_or(item([1, 2], x), 0)";

#[test]
fn a_whole_number_is_divided_in_either_statement_order() {
    for division in [
        "b = x / 2",
        "b = 2 / x",
        "x / 2;\nb = 1.5",
        "b = x / x",
        "g = program() do x / 2 done\nb = g()",
        "g = program() do x / x done\nb = g()",
        "g = program(y) do y / x done\nb = g(2.0)",
        "g = program(y) do x / y done\nb = g(2)",
        "h = program(n) do n / x done\nb = h(x)",
        "n = x\nb = n / 2",
    ] {
        assert_both_orders("x", division, WHOLE_X, "a + b", "(Int) -> Float");
    }
}

#[test]
fn either_open_operand_of_a_division_may_be_a_whole_number() {
    for (whole, shown) in [
        (WHOLE_X, "(Int, Float) -> Float"),
        (
            "a = unwrap_or(item([1, 2], x), 0) + unwrap_or(item([1], y), 0)",
            "(Int, Int) -> Float",
        ),
    ] {
        assert_both_orders("x, y", "b = x / y", whole, "a + b", shown);
    }
}

/// The two orders are not asserted to have one type: with the division first, the sum is
/// typed `Int` by a defect in how widening flows meet a `Float`-only variable.
#[test]
fn the_divisor_of_an_open_division_may_be_a_whole_number() {
    let (division, whole) = ("b = x / y", "a = unwrap_or(item([1, 2], y), 0)");
    for (first, second) in [(division, whole), (whole, division)] {
        let source = format!("f = program(x, y) do\n{first}\n{second}\na + b\ndone\nf");
        let shown = exact_type_or_error(PRELUDE, &source).expect(&source);
        assert!(shown.starts_with("(Float, Int) -> "), "{source}: {shown}");
    }
}

#[test]
fn chained_and_shared_divisions_take_a_whole_number_in_either_order() {
    assert_both_orders(
        "x, y, z",
        "b = x / y / z",
        "a = unwrap_or(item([1, 2], x), 0) + unwrap_or(item([1], z), 0)",
        "a + b",
        "(Int, Float, Int) -> Float",
    );
    assert_both_orders(
        "x, y, z",
        "b = x / y\nc = y / z",
        WHOLE_X,
        "a + b + c",
        "(Int, Float, Float) -> Float",
    );
}

#[test]
fn a_quotient_used_as_a_number_leaves_its_operands_free_to_be_whole() {
    assert_both_orders(
        "x, y",
        "b = x / y\nc = b + 1",
        WHOLE_X,
        "a + c",
        "(Int, Float) -> Float",
    );
}

#[test]
fn an_inner_binding_leaves_another_functions_division_undecided() {
    let halve = "program(x) do x / 2 done";
    let take = "program(y) do k = 1\n unwrap_or(item([1, 2], y), 0) * 1.5 + k done";
    for (first, second) in [(halve, take), (take, halve)] {
        let source = format!("fs = [{first}, {second}]\n1");
        assert_eq!(
            exact_type_or_error(PRELUDE, &source).as_deref(),
            Ok("Int"),
            "{source}"
        );
    }
}

#[test]
fn a_record_divided_by_a_record_is_typed_alike_in_either_order() {
    for (params, other, shown) in [
        ("x", "a = [x, {p: 1.0}]", "({p: Float}) -> {p: Float}"),
        ("x", "a = [x, {p: 1}]", "({p: Float}) -> {p: Float}"),
    ] {
        assert_both_orders(params, "b = x / x", other, "b", shown);
    }
    for other in ["a = [x, {p: 1.0}]", "a = [y, {p: 1}]"] {
        assert_both_orders(
            "x, y",
            "b = x / y",
            other,
            "b",
            "({p: Float}, {p: Float}) -> {p: Float}",
        );
    }
}

#[test]
fn a_quotient_is_not_a_whole_number_in_either_order() {
    for source in [
        "f = program(x, y) do\nb = x / y\na = unwrap_or(item([1, 2], b), 0)\na\ndone",
        "f = program(x) do\nb = x / 2\na = unwrap_or(item([1, 2], b), 0)\na\ndone",
        "f = program(x) do\nb = x / x\na = unwrap_or(item([1, 2], x), 0)\nc = a + b\nitem([1, 2], c)\ndone",
        "f = program(x) do\na = unwrap_or(item([1, 2], x), 0)\nb = x / x\nc = a + b\nitem([1, 2], c)\ndone",
    ] {
        exact_type_or_error(PRELUDE, source).expect_err(source);
    }
}

#[test]
fn an_unrelated_mistake_is_the_only_error_in_either_order() {
    let division = "b = x / 2";
    for (first, second) in [(division, WHOLE_X), (WHOLE_X, division)] {
        let source =
            format!("f = program(x) do\n{first}\n{second}\na + b\ndone\ng = 1 + true\nf(1)");
        let errors = check(&source).map(|_| ()).expect_err(&source);
        let [error] = errors.as_slice() else {
            panic!("{source}: {errors:?}");
        };
        assert_eq!(
            &source[error.span.start..error.span.end],
            "true",
            "{source}"
        );
    }
}

const SPREAD_QUOTIENT: &str = "f = program(x, y) do {...x, v: 1.5} / {...y, v: 2.5} done";
const WHOLE_N: &str = "n = floor(7.2)";

#[test]
fn a_field_a_divided_record_does_not_name_is_not_a_whole_number_in_either_order() {
    let call = "print(f({w: n}, {w: 2}))";
    for (first, second) in [(SPREAD_QUOTIENT, WHOLE_N), (WHOLE_N, SPREAD_QUOTIENT)] {
        let source = format!("{first}\n{second}\n{call}");
        let errors = check(&source).map(|_| ()).expect_err(&source);
        let [error] = errors.as_slice() else {
            panic!("{source}: {errors:?}");
        };
        assert_eq!(error.message, goat_checker::kinds::WHOLE_FOR_FRACTION);
        assert_eq!(
            &source[error.span.start..error.span.end],
            "f({w: n}, {w: 2})",
            "{source}"
        );
    }
}

#[test]
fn a_field_named_after_the_division_is_not_a_whole_number_either() {
    let division = "q = {...x, v: 1.5} / {...x, v: 2.5}";
    let take = "b = byte_at(\"abc\", x.w)";
    for (first, second) in [(division, take), (take, division)] {
        let source = format!("f = program(x) do\n{first}\n{second}\nq\ndone\nf");
        exact_type_or_error(PRELUDE, &source).expect_err(&source);
    }
}

#[test]
fn a_field_a_divided_record_does_not_name_is_typed_alike_in_either_order() {
    let division = "q = {...x, v: 1.5} / {...y, v: 2.5}";
    for sum in ["a = x.w + 1", "a = x.w + 1.0"] {
        for (first, second) in [(division, sum), (sum, division)] {
            let source = format!(
                "f = program(x, y) do\n{first}\n{second}\nq.v + q.w + a\ndone\nf({{w: 7}}, {{w: 2}})"
            );
            certify(&check(&source).unwrap_or_else(|e| panic!("{source}: {e:?}")))
                .unwrap_or_else(|e| panic!("{source}: {e}"));
            assert_eq!(
                exact_type_or_error(PRELUDE, &source).as_deref(),
                Ok("Float"),
                "{source}"
            );
        }
    }
}

#[test]
fn a_fraction_in_a_field_a_divided_record_does_not_name_is_accepted() {
    for (argument, shown) in [
        ("{w: 7}", "{v: Float, w: Float}"),
        ("{w: {a: 7}}", "{v: Float, w: {a: Float}}"),
        ("{}", "{v: Float}"),
    ] {
        let source = format!("{SPREAD_QUOTIENT}\nf({argument}, {argument})");
        assert_eq!(
            exact_type_or_error(PRELUDE, &source).as_deref(),
            Ok(shown),
            "{source}"
        );
    }
}

#[test]
fn a_quotient_of_a_record_that_contains_itself_is_refused() {
    let quotients = [
        "self.p / self",
        "self / self.p",
        "self.p.q / self",
        "self / self.p.q",
        "self / {a: self.p, b: self.p}",
        "Some(self) / self.p",
        "Link(self.p, Empty) / self",
    ];
    let around = [
        "o = {over: program(self) do QUOTIENT done}",
        "o = {over: program(self) do\n y = QUOTIENT\n z = self.p\n y\n done}",
        "o = {over: program(self) do\n z = self.p\n y = QUOTIENT\n y\n done}",
        "o = {over: program(self) do QUOTIENT done, p: program(self) do self done}",
        "o = {p: program(self) do self done, over: program(self) do QUOTIENT done}",
        "o = {over: program(self) do\n i = {m: program(me) do QUOTIENT done, p: self}\n self.p = 1\n i\n done}",
        "o = {over: program(self) do\n self.p = Some(self)\n QUOTIENT\n done}",
        "o = {over: program(self) do\n self.p = {q: Link(self, Empty), r: self}\n QUOTIENT\n done}",
    ];
    for (quotient, program) in quotients
        .iter()
        .flat_map(|q| around.iter().map(move |p| (q, p)))
    {
        let source = program.replace("QUOTIENT", quotient);
        let errors = check(&source).err().expect(&source);
        assert!(
            errors.iter().all(|e| e.span.end > e.span.start),
            "{source}: {errors:?}"
        );
    }
}

#[test]
fn records_that_share_parts_divide_as_each_part_alone() {
    let source = "a = {x: 1, y: 2}\nb = {l: a, r: a}\nc = {l: b, r: b}\nc / c";
    let part = "{x: Float, y: Float}";
    let pair = format!("{{l: {part}, r: {part}}}");
    assert_eq!(
        exact_type_or_error(PRELUDE, source),
        Ok(format!("{{l: {pair}, r: {pair}}}"))
    );
}

#[test]
fn dividing_a_record_looks_once_at_a_part_it_shares() {
    let levels: String = (1..=8)
        .map(|i| format!("r{i} = {{l: r{below}, r: r{below}}}\n", below = i - 1))
        .collect();
    let work = |op| {
        let source = format!("f = program(r0) do\n{levels}k = r0.x + 1.0\nr8 {op} r8\ndone\nf");
        let (checked, work) = unify_work(PRELUDE, &source);
        checked.expect("checks");
        work
    };
    assert_eq!(work("/"), work("+"));
}

fn messages(source: &str) -> Vec<String> {
    let Err(errors) = check(source) else {
        panic!("accepted: {source}");
    };
    errors.into_iter().map(|error| error.message).collect()
}

#[test]
fn dividing_a_record_that_holds_a_function_reads_as_adding_it_does() {
    for source in [
        "o = {over: program(self) do self / self done}",
        "o = {x: 1.0, over: program(self) do self / self done}",
        "o = {over: program(self, v) do v / self done}",
        "o = {n: {over: program(self) do self / self done}}",
        "o = {over: program(self) do {a: self} / {a: self} done}",
        "o = {over: program(self) do self / self done}\no / o",
        "o = {over: program(self) do self / self done, s: \"x\"}",
        "o = {over: program(self) do self / self done, l: [1]}",
        "d = program(a) do a / a done\nd({over: program(self) do self / self done})",
        "d = program(a, b) do q = {f: a} / {f: b}\n a();\n q done",
    ] {
        let mut added = messages(&source.replace(" / ", " + "));
        for message in &mut added {
            *message = message.replace("`+`", "`/`");
        }
        assert_eq!(messages(source), added, "{source}");
        assert!(
            added[0].starts_with("arithmetic needs numbers or records of numbers"),
            "{source}: {added:?}"
        );
    }
}

#[test]
fn a_divided_function_is_refused_once_in_either_statement_order() {
    for source in [
        "d = program(a) do a / a done\no = {over: program(self) do d(self) done}",
        "o = {over: program(self) do d(self) done}\nd = program(a) do a / a done",
        "o = {over: program(self) do self / self done}",
    ] {
        let messages = messages(source);
        assert_eq!(messages.len(), 1, "{source}: {messages:?}");
        assert!(messages[0].starts_with("arithmetic needs"), "{messages:?}");
    }
}

#[test]
fn a_divided_field_used_as_a_record_is_still_a_mismatch() {
    let source = "d = program(a, b) do q = {f: a} / {f: b}\n n = a.x\n q done";
    let messages = messages(source);
    assert!(messages[0].starts_with("type mismatch"), "{messages:?}");
}
