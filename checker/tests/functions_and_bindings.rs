//! Functions and bindings: calls, closures, let-polymorphism, recursion,
//! shadowing, and the messages a mismatched call gets.

use goat_checker::hir;
use goat_testkit::{LISTS_AND_PRINT, accepted, checks, errors_of, first_error, type_of};

#[test]
fn calling_a_non_function_is_a_clear_error() {
    assert!(
        first_error(LISTS_AND_PRINT, "1(2)")
            .message
            .contains("is not a function")
    );
    // the sequencing-mistake shape: `(…)` right after an expression
    assert!(
        first_error(LISTS_AND_PRINT, "x = 1 (2)")
            .message
            .contains("is not a function")
    );
    // a real call still works
    assert_eq!(
        type_of(LISTS_AND_PRINT, "f = program(x) do x done f(1)"),
        "Number"
    );
}

#[test]
fn capturing_closures_type_check() {
    let curried = "add = program(a) do program(b) do a + b done done add(1)(2)";
    assert_eq!(type_of(LISTS_AND_PRINT, curried), "Number");

    let recursive = "outer = program(n) do \
                       go = program(k) do if k < 1 then 0 else n + go(k - 1) done done \
                       go(3) \
                     done \
                     outer(10)";
    assert_eq!(type_of(LISTS_AND_PRINT, recursive), "Number");

    let polymorphic_apply = "apply = program(f, x) do f(x) done \
                             n = 10 \
                             t = true \
                             addn = program(x) do x + n done \
                             pick = program(b) do if t then b else false done done \
                             if apply(pick, true) then apply(addn, 1) else 0 done";
    assert_eq!(type_of(LISTS_AND_PRINT, polymorphic_apply), "Number");

    let record_of_functions = "k = 10 \
                               r = {f: program(x) do x + k done, g: program(x) do x * k done}; \
                               (r.f)(3) + (r.g)(2)";
    assert_eq!(type_of(LISTS_AND_PRINT, record_of_functions), "Number");
}

#[test]
fn capturing_closures_reject_ill_typed_calls() {
    assert!(!checks(
        LISTS_AND_PRINT,
        "add = program(a) do program(b) do a + b done done add(1)(true)"
    ));
    assert!(!checks(
        LISTS_AND_PRINT,
        "k = 10 f = program(x) do x + k done f(true)"
    ));
}

#[test]
fn declaration_binds_and_sequences() {
    assert_eq!(type_of(LISTS_AND_PRINT, "x = 1 x + 2"), "Number");
    assert_eq!(type_of(LISTS_AND_PRINT, "x = 1"), "Number");
}

#[test]
fn unknown_name_is_an_error() {
    assert_eq!(
        first_error(LISTS_AND_PRINT, "x + 1").message,
        "unknown name `x`"
    );
}

#[test]
fn identity_function_is_polymorphic() {
    // `program(x) do x done` : (t) -> t
    let ty = type_of(LISTS_AND_PRINT, "program(x) do x done");
    assert!(ty.contains("->"), "expected a function type, got {ty}");
    // applied to a number, yields a number
    assert_eq!(
        type_of(LISTS_AND_PRINT, "id = program(x) do x done id(1)"),
        "Number"
    );
}

#[test]
fn let_polymorphism() {
    // The same identity binding is used at two different types.
    let src = "id = program(x) do x done a = id(1) b = id(true) b";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "Bool");
}

#[test]
fn function_application_checks_arguments() {
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            "add = program(a, b) do a + b done add(1, 2)"
        ),
        "Number"
    );
    // wrong argument type
    assert!(!checks(
        LISTS_AND_PRINT,
        "add = program(a, b) do a + b done add(1, true)"
    ));
    // wrong arity
    assert!(!checks(
        LISTS_AND_PRINT,
        "add = program(a, b) do a + b done add(1)"
    ));
}

#[test]
fn recursion_checks() {
    // A recursive countdown: program(n) do if n < 1 then 0 else count(n - 1) done done
    let src = "count = program(n) do if n < 1 then 0 else count(n - 1) done done count(5)";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "Number");
}

/// The contract mono relies on: a let-bound symbol's scheme, `Var`
/// use sites typed at their instantiation, and the generalized body still
/// mentioning the scheme's quantified variable.
#[test]
fn schemes_and_instantiated_node_types() {
    use goat_checker::hir::ExprKind;
    use goat_checker::ty::Ty;

    let checked = accepted(
        LISTS_AND_PRINT,
        "id = program(x) do x done\na = id(1)\nb = id(true)\nb",
    );
    let typed = &checked.typed;

    let hir::ExprKind::Let {
        symbol: id_sym,
        value: id_value,
        rest: Some(rest_a),
        ..
    } = &checked.root.kind
    else {
        panic!("expected `id` let");
    };
    let hir::ExprKind::Let {
        value: a_value,
        rest: Some(rest_b),
        ..
    } = &rest_a.kind
    else {
        panic!("expected `a` let");
    };
    let hir::ExprKind::Let { value: b_value, .. } = &rest_b.kind else {
        panic!("expected `b` let");
    };

    let scheme = &typed.schemes[id_sym];
    assert_eq!(scheme.vars.len(), 1);
    let quantified = scheme.vars[0];
    assert_eq!(
        scheme.ty,
        Ty::Func(
            vec![Ty::Var(quantified)],
            std::sync::Arc::new(Ty::Var(quantified))
        )
    );

    let callee_ty = |call: &goat_checker::hir::Expr| {
        let ExprKind::App { callee, .. } = &call.kind else {
            panic!("expected a call");
        };
        assert!(matches!(&callee.kind, ExprKind::Var { symbol, .. } if symbol == id_sym));
        typed.node_types[&callee.id].to_string()
    };
    assert_eq!(callee_ty(a_value), "(Number) -> Number");
    assert_eq!(callee_ty(b_value), "(Bool) -> Bool");

    let ExprKind::Func { body, .. } = &id_value.kind else {
        panic!("expected a function");
    };
    assert_eq!(typed.node_types[&body.id], Ty::Var(quantified));
}

#[test]
fn calls_on_any_callee() {
    let src = "vec = {add: program(p, q) do p.x + q.x done}; (vec.add)({x: 1}, {x: 2})";
    assert_eq!(type_of(LISTS_AND_PRINT, src), "Number");
    // chained calls and accesses nest left to right
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            "f = program(x) do program(y) do x + y done done f(1)(2)"
        ),
        "Number"
    );
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            "a = {b: {c: program(x) do x done}}; (a.b.c)(1)"
        ),
        "Number"
    );
    // a call result can be accessed
    assert_eq!(
        type_of(LISTS_AND_PRINT, "f = program() do {x: true} done f().x"),
        "Bool"
    );
    // a grouped expression is not a call
    assert_eq!(type_of(LISTS_AND_PRINT, "(1 + 2) < 3"), "Bool");
    // calling a non-function is a checker error, not a panic
    assert!(!checks(LISTS_AND_PRINT, "1(2)"));
}

#[test]
fn mismatch_reads_expected_then_found_on_the_offending_span() {
    let errors = errors_of(LISTS_AND_PRINT, "1 + true");
    assert_eq!(
        errors[0].message,
        "type mismatch: expected `Number`, found `Bool`"
    );
    assert_eq!((errors[0].span.start, errors[0].span.end), (4, 8));
    assert_eq!(
        first_error(
            LISTS_AND_PRINT,
            "add = program(a, b) do a + b done add(1, true)"
        )
        .message,
        "type mismatch: expected `Number`, found `Bool`"
    );
}

#[test]
fn reusing_a_parameter_at_two_types_names_the_parameter() {
    assert_eq!(
        first_error(
            LISTS_AND_PRINT,
            "use = program(m) do a = m.id + 1\n if m.id then 1 else 2 done done use(1)"
        )
        .message,
        "`m.id` gets a Number here and a Bool there, but a value you pass in can only be one kind of thing.\nPass a separate value for each kind, or give it a name with `=` where you use it."
    );
    assert_eq!(
        first_error(
            LISTS_AND_PRINT,
            "both = program(f) do a = f(1)\n b = f(true)\n b done"
        )
        .message,
        "`f` gets a Number here and a Bool there, but a function you pass in can only take one kind of thing.\nPass a separate function for each kind, or give the function a name with `=` where you use it."
    );
    assert_eq!(
        first_error(
            LISTS_AND_PRINT,
            "use2 = program(g) do a = g({x: 1})\n b = g({x: 2, y: 3})\n b done use2(1)"
        )
        .message,
        "`g` gets `{x: Number}` here and `{x: Number, y: Number}` there, but a function you pass in can only take one kind of thing.\nPass a separate function for each kind, or give the function a name with `=` where you use it."
    );
}

#[test]
fn ordinary_mismatches_and_bound_functions_keep_their_messages() {
    assert_eq!(
        first_error(LISTS_AND_PRINT, "1 + true").message,
        "type mismatch: expected `Number`, found `Bool`"
    );
    assert_eq!(
        type_of(
            LISTS_AND_PRINT,
            "f = program(x) do x done\n a = f(1)\n b = f(true)\n b"
        ),
        "Bool"
    );
    assert_eq!(
        first_error(
            LISTS_AND_PRINT,
            "f = program(n) do n + 1 done\n g = program(h) do h(true) done\n g(f)"
        )
        .message,
        "type mismatch: expected `Number`, found `Bool`"
    );
}

#[test]
fn mutual_recursion_works_in_either_order() {
    let even_first = "is_even = program(n) do if n < 1 then true else is_odd(n - 1) done done \
                      is_odd = program(n) do if n < 1 then false else is_even(n - 1) done done \
                      is_even(4)";
    let odd_first = "is_odd = program(n) do if n < 1 then false else is_even(n - 1) done done \
                     is_even = program(n) do if n < 1 then true else is_odd(n - 1) done done \
                     is_even(4)";
    assert_eq!(type_of(LISTS_AND_PRINT, even_first), "Bool");
    assert_eq!(type_of(LISTS_AND_PRINT, odd_first), "Bool");
}

#[test]
fn mutual_recursion_rejects_ill_typed_calls() {
    let src = "f = program(n) do g(true) done g = program(n) do n + 1 done f(1)";
    assert!(!checks(LISTS_AND_PRINT, src));
}

#[test]
fn value_bindings_shadow() {
    assert_eq!(
        type_of(LISTS_AND_PRINT, "score = 1 score = score + 1 score"),
        "Number"
    );
    assert_eq!(
        first_error(LISTS_AND_PRINT, "score = score + 1").message,
        "unknown name `score`"
    );
    assert_eq!(
        first_error(LISTS_AND_PRINT, "ones = Link(1, ones)").message,
        "unknown name `ones`"
    );
    assert_eq!(
        first_error(LISTS_AND_PRINT, "ones = {a: ones}").message,
        "unknown name `ones`"
    );
}

#[test]
fn duplicate_parameter_is_an_error() {
    assert_eq!(
        first_error(LISTS_AND_PRINT, "program(a, a) do a done").message,
        "duplicate parameter `a`"
    );
}
