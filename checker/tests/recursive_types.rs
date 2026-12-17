//! Recursive variants: lists and trees built from tags, the `μ` types their
//! functions infer, and the shapes they still reject.

use goat_testkit::{
    LISTS_AND_PRINT, accepted, checks, errors_of, first_error, type_of, warnings_of,
};

const LENGTH: &str = "length = program(xs) do match xs do Empty then 0 \
     Link(first, rest) then 1 + length(rest) done done ";

/// The name of the first `μ` binder in a printed type.
fn binder(ty: &str) -> &str {
    let start = ty.find('μ').expect("a recursive type") + 'μ'.len_utf8();
    &ty[start..ty[start..].find('.').unwrap() + start]
}

#[test]
fn a_list_length_function_infers_a_recursive_variant() {
    let ty = type_of(LISTS_AND_PRINT, &format!("{LENGTH} length"));
    let t = binder(&ty);
    assert!(
        ty.starts_with(&format!("(μ{t}. [Empty, Link: {{0: t")),
        "{ty}"
    );
    assert!(ty.ends_with(&format!(", 1: {t}}}]) -> Number")), "{ty}");
}

const SUM: &str = "sum = program(xs) do match xs do [] then 0 \
     [first, ...rest] then first + sum(rest) done done ";

#[test]
fn list_patterns_infer_the_same_recursive_variant_as_tag_patterns() {
    let from_tags = type_of(LISTS_AND_PRINT, &format!("{LENGTH} length"));
    let from_lists = type_of(
        LISTS_AND_PRINT,
        "length = program(xs) do match xs do [] then 0 \
         [first, ...rest] then 1 + length(rest) done done length",
    );
    let numbered = |ty: &str| ty.replace(|c: char| c.is_ascii_digit(), "");
    assert_eq!(numbered(&from_lists), numbered(&from_tags));
}

#[test]
fn list_literals_type_as_links_ending_in_empty() {
    let ty = type_of(LISTS_AND_PRINT, "[]");
    assert_eq!(ty, type_of(LISTS_AND_PRINT, "Empty"));
    let ty = type_of(LISTS_AND_PRINT, "[1, 2]");
    assert_eq!(ty, type_of(LISTS_AND_PRINT, "Link(1, Link(2, Empty))"));
    assert_eq!(
        type_of(LISTS_AND_PRINT, &format!("{SUM} sum([1, 2, 3])")),
        "Number"
    );
    assert_eq!(
        type_of(LISTS_AND_PRINT, &format!("{SUM} sum([])")),
        "Number"
    );
}

#[test]
fn nested_lists_check_and_flow_through_recursive_functions() {
    let total = "total = program(xss) do match xss do [] then 0 \
                 [xs, ...more] then sum(xs) + total(more) done done ";
    let src = format!("{SUM} {total} total([[1, 2], [], [3]])");
    assert_eq!(type_of(LISTS_AND_PRINT, &src), "Number");
}

#[test]
fn a_list_of_the_wrong_element_type_is_a_spanned_type_error() {
    let src = format!("{SUM} sum([1, true])");
    let errors = errors_of(LISTS_AND_PRINT, &src);
    assert!(errors[0].span.start >= SUM.len(), "{:?}", errors[0]);
}

#[test]
fn a_fixed_length_pattern_takes_apart_a_list_of_any_length() {
    assert!(checks(LISTS_AND_PRINT, "[a, b] = [1, 2] a"));
    assert!(checks(
        LISTS_AND_PRINT,
        "f = program(xs) do [a, b] = xs a done f([1, 2])"
    ));
    let errors = errors_of(LISTS_AND_PRINT, "[a, b] = [1, 2, 3] a");
    assert!(errors[0].message.contains("3 items"), "{errors:?}");
    assert!(checks(
        LISTS_AND_PRINT,
        "f = program(xs) do match xs do [a, b] then a else 0 done done f([1])"
    ));
}

#[test]
fn a_recursive_function_is_polymorphic_in_its_elements() {
    let src = format!(
        "{LENGTH} length(Link(1, Link(2, Empty))) + length(Link(true, Empty)) + length(Empty)"
    );
    assert_eq!(type_of(LISTS_AND_PRINT, &src), "Number");
}

#[test]
fn a_tree_recurses_through_both_children() {
    let src = "tag Tree = Leaf | Node(Tree, Tree) size = program(t) do match t do Leaf then 0 \
               Node(l, r) then 1 + size(l) + size(r) done done size";
    let ty = type_of(LISTS_AND_PRINT, src);
    let t = binder(&ty);
    assert_eq!(
        ty,
        format!("(μ{t}. [Leaf, Node: {{0: {t}, 1: {t}}}]) -> Number")
    );
}

#[test]
fn building_a_recursive_value_types_as_a_closed_list() {
    let src =
        "build = program(n) do if n < 1 then Empty else Link(n, build(n - 1)) done done build";
    let ty = type_of(LISTS_AND_PRINT, src);
    let t = binder(&ty);
    assert_eq!(
        ty,
        format!("(Number) -> μ{t}. [Empty, Link: {{0: Number, 1: {t}}}]")
    );
}

#[test]
fn a_recursive_value_matches_through_nested_unfoldings() {
    let src = format!(
        "{LENGTH} second = program(xs) do match xs do Empty then 0 \
         Link(a, r) then match r do Empty then 0 Link(b, s) then length(s) done done done \
         second(Link(1, Link(2, Link(3, Empty))))"
    );
    assert_eq!(type_of(LISTS_AND_PRINT, &src), "Number");
}

#[test]
fn a_recursion_with_no_base_case_still_has_a_type() {
    let src = "tag Next(_) f = program(xs) do match xs do Next(n) then f(n) done done f";
    let ty = type_of(LISTS_AND_PRINT, src);
    let t = binder(&ty);
    assert!(ty.starts_with(&format!("(μ{t}. [Next: {t}]) -> t")), "{ty}");
    let two = "tag Next(_) f = program(xs) do match xs do Next(n) then match n do Next(m) then f(m) done done done f";
    assert!(checks(LISTS_AND_PRINT, two));
}

#[test]
fn a_function_returning_its_own_wrapped_result_is_recursive() {
    let ty = type_of(
        LISTS_AND_PRINT,
        "tag Wrap(_) f = program(x) do Wrap(f(x)) done f",
    );
    let t = binder(&ty);
    assert!(ty.contains(&format!("μ{t}. [Wrap: {t}]")), "{ty}");
}

#[test]
fn two_recursive_types_unify() {
    let src = format!(
        "{LENGTH} both = program(xs, ys) do a = length(xs) b = length(ys) \
         if true then xs else ys done done both"
    );
    assert!(checks(LISTS_AND_PRINT, &src));
}

#[test]
fn rebuilding_a_scrutinee_ties_the_row_itself() {
    let src = "f = program(xs) do \
                 z = match xs do Empty then 0 else 1 done \
                 match xs do Empty then Link(1, xs) else xs done \
               done f";
    let ty = type_of(LISTS_AND_PRINT, src);
    let t = binder(&ty);
    let list = format!("μ{t}. [Empty, Link: {{0: Number, 1: {t}}}]");
    let (arg, ret) = ty.split_once(" -> ").unwrap();
    let ret_binder = binder(ret);
    assert_eq!(arg, format!("({list})"));
    assert_eq!(ret.replace(ret_binder, t), list);
    let after_empty = "f = program(xs) do \
                 z = match xs do Empty then 0 else 1 done \
                 if true then xs else Link(1, xs) done \
               done f";
    assert!(checks(LISTS_AND_PRINT, after_empty));
}

#[test]
fn a_cycle_outside_a_variant_tag_is_still_infinite() {
    for src in [
        "f = program(x) do x(x) done f",
        "tag Wrap(_) f = program(x) do Wrap(x(x)) done f",
        "f = program(x) do {a: x(x)} done f",
        "f = program(r) do if true then r else {a: r} done done f",
    ] {
        let err = first_error(LISTS_AND_PRINT, src).message;
        assert!(err.contains("contain itself"), "{src}: {err}");
    }
}

#[test]
fn a_recursive_variant_still_rejects_the_wrong_shape() {
    for tail in ["3", "Wrong", "Link(1, 2)", "Link(true, Empty) + 1"] {
        let src = format!("{LENGTH} length(Link(1, {tail}))");
        assert!(!checks(LISTS_AND_PRINT, &src), "{src}");
    }
    let err = first_error(LISTS_AND_PRINT, &format!("{LENGTH} length(Link(1, Wrong))")).message;
    assert!(err.contains("`Wrong`"), "{err}");
}

#[test]
fn a_recursive_program_type_checks_with_no_unused_tag_warning() {
    let src = format!("{LENGTH} length(Link(1, Empty))");
    assert!(warnings_of(LISTS_AND_PRINT, &src).is_empty());
}

#[test]
fn recursive_types_survive_in_schemes_and_node_types() {
    let checked = accepted(LISTS_AND_PRINT, &format!("{LENGTH} length"));
    assert!(
        checked
            .typed
            .schemes
            .values()
            .any(|s| s.ty.to_string().contains('μ')),
        "no scheme carries the recursive type"
    );
    assert!(
        checked
            .typed
            .node_types
            .values()
            .any(|t| t.to_string().contains('μ')),
        "no node carries the recursive type"
    );
}
