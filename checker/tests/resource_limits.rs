//! The limits that keep the checker bounded: nesting depth, type size and term
//! count, each a spanned error.

use goat_checker::ErrorKind;

use goat_testkit::turtle::check_with_prelude;
use goat_testkit::{LISTS_AND_PRINT, checks, first_error, type_of, type_or_error};

fn chain(n: usize) -> String {
    vec!["1"; n].join(" + ")
}

#[test]
fn deeply_nested_expression_is_a_clean_error() {
    let Err(errors) = check_with_prelude(LISTS_AND_PRINT, &chain(100_000)) else {
        panic!("expected an error");
    };
    assert_eq!(errors[0].message, "expression nested too deeply");
    assert_eq!(errors[0].span.start, 0);
}

#[test]
fn moderately_nested_expression_still_checks() {
    assert_eq!(type_of(LISTS_AND_PRINT, &chain(200)), "Number");
}

#[test]
fn a_pile_of_nots_counts_toward_the_depth_limit() {
    assert_eq!(
        type_of(LISTS_AND_PRINT, &format!("{}true", "not ".repeat(100))),
        "Bool"
    );
    let err = first_error(LISTS_AND_PRINT, &format!("{}true", "not ".repeat(300))).message;
    assert_eq!(err, "expression nested too deeply");
}

#[test]
fn a_long_run_of_statements_costs_no_depth() {
    let statements = vec!["print(1)"; 5000].join("; ");
    assert_eq!(
        type_of(LISTS_AND_PRINT, &format!("{statements}; 1")),
        "Number"
    );
}

#[test]
fn a_long_chain_of_bindings_costs_no_depth() {
    let bindings: Vec<String> = (1..3000)
        .map(|i| format!("a{i} = a{} + 1", i - 1))
        .collect();
    let src = format!("a0 = 0 {} a2999", bindings.join(" "));
    assert_eq!(type_of_on_a_big_stack(src).unwrap(), "Number");
}

/// The parser nests each binding's rest inside it, so a long chain needs
/// more stack than a test thread has; the passes after it use none per
/// link. Deeply nested source is likewise lowered recursively.
fn type_of_on_a_big_stack(source: String) -> Result<String, String> {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || type_or_error(LISTS_AND_PRINT, &source))
        .unwrap()
        .join()
        .unwrap()
}

#[test]
fn a_literal_match_gives_back_the_depth_it_took() {
    let matches = vec!["match 1 do 1 then 0 else 2 done"; 300].join("; ");
    assert_eq!(type_of(LISTS_AND_PRINT, &format!("{matches}; 1")), "Number");
}

#[test]
fn a_deeply_nested_expression_is_still_a_clean_error() {
    let nested = format!("{}1{}", "(".repeat(300), ")".repeat(300));
    let err = type_of_on_a_big_stack(nested).unwrap_err();
    assert_eq!(err, "expression nested too deeply");
    let blocks = format!(
        "{}1{}",
        "if true then ".repeat(300),
        " else 2 done".repeat(300)
    );
    let err = type_of_on_a_big_stack(blocks).unwrap_err();
    assert_eq!(err, "expression nested too deeply");
}

#[test]
fn statements_inside_a_nested_block_still_count_the_nesting() {
    let inner = vec!["print(1)"; 1000].join("; ");
    let wrap = |depth: usize| {
        format!(
            "{}{inner}; 1{}",
            "if true then ".repeat(depth),
            " else 2 done".repeat(depth)
        )
    };
    assert!(type_of_on_a_big_stack(wrap(200)).is_ok());
    let err = type_of_on_a_big_stack(wrap(300)).unwrap_err();
    assert_eq!(err, "expression nested too deeply");
}

/// `f0` wraps its argument in `{a: _}`; each later `f` composes the one
/// before with itself (written as a function, since a computed binding is
/// not generalized), so `f{levels}` nests the wrapper `2^levels` times.
fn self_composed(levels: usize) -> String {
    let mut source = String::from(
        "compose = program(f, g) do program(x) do f(g(x)) done done\n\
         f0 = program(x) do {a: x} done\n",
    );
    for level in 1..=levels {
        let previous = level - 1;
        source += &format!("f{level} = program(x) do compose(f{previous}, f{previous})(x) done\n");
    }
    source + &format!("f{levels}")
}

#[test]
fn composing_a_generic_function_with_itself_is_a_spanned_resource_error() {
    let started = std::time::Instant::now();
    let source = self_composed(14);
    let Err(errors) = check_with_prelude(LISTS_AND_PRINT, &source) else {
        panic!("a type of 2^14 parts should not check");
    };
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].message.starts_with("program too complex"),
        "{}",
        errors[0].message
    );
    let blamed = &source[errors[0].span.start..errors[0].span.end];
    assert!(
        blamed.starts_with("compose(f") && blamed.ends_with(')'),
        "{blamed}"
    );
    assert_eq!(errors[0].kind, ErrorKind::ResourceLimit);
    assert!(started.elapsed().as_secs() < 10, "{:?}", started.elapsed());
}

#[test]
fn composing_a_generic_function_with_itself_a_few_times_still_checks() {
    let ty = type_of(LISTS_AND_PRINT, &self_composed(6));
    assert!(ty.starts_with("(t"), "{ty}");
    assert_eq!(ty.matches("{a: ").count(), 64);
}

#[test]
fn a_wide_record_is_fine_until_its_type_passes_the_depth_limit() {
    let record = |fields: usize| {
        let body: Vec<String> = (0..fields).map(|i| format!("f{i}: {i}")).collect();
        format!("{{{}}}", body.join(", "))
    };
    assert!(checks(LISTS_AND_PRINT, &record(200)));
    let source = record(1200);
    let Err(errors) = check_with_prelude(LISTS_AND_PRINT, &source) else {
        panic!("a 1200-field record should not check");
    };
    assert!(errors[0].message.starts_with("program too complex"));
    assert_eq!(&source[errors[0].span.start..errors[0].span.end], source);
}

#[test]
fn a_parameter_grown_one_field_at_a_time_hits_the_term_limit_before_the_stack() {
    let reads: Vec<String> = (0..600).map(|i| format!("a{i} = r.f{i}")).collect();
    let source = format!(
        "pick = program(r) do {} a0 done\npick({{f0: 1}})",
        reads.join(" ")
    );
    let Err(errors) = check_with_prelude(LISTS_AND_PRINT, &source) else {
        panic!("a 600-field parameter should not check");
    };
    assert!(
        errors
            .iter()
            .all(|e| e.message.starts_with("program too complex")),
        "{:?}",
        errors[0]
    );
    let blamed = &source[errors[0].span.start..errors[0].span.end];
    assert_eq!(blamed, "r");
}
