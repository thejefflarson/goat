//! `foreign` declarations: a host function's type is written out, and only the
//! boundary types (Number, Bool, Unit, String) may appear in it.

use goat_checker::hir::{Boundary, ExprKind};
use goat_testkit::turtle::check_with_prelude;
use goat_testkit::{NO_PRELUDE, accepted, checks, errors_of, first_error, type_of, type_or_error};

#[test]
fn a_call_has_the_declared_result_type() {
    for (signature, call, ty) in [
        ("(Number) -> Unit", "f(1)", "Unit"),
        ("(Bool, String) -> Number", "f(true, \"s\")", "Number"),
        ("() -> Bool", "f()", "Bool"),
        ("(Unit) -> String", "f(f2())", "String"),
        ("(Number, Number,) -> Number", "f(1, 2)", "Number"),
    ] {
        let source = format!(
            "f2 = foreign \"m\" \"f2\" () -> Unit\nf = foreign \"m\" \"f\" {signature}\n{call}"
        );
        assert_eq!(
            type_or_error(NO_PRELUDE, &source).as_deref(),
            Ok(ty),
            "{source}"
        );
    }
}

#[test]
fn the_scheme_is_fixed_and_not_generalized() {
    let checked = accepted(
        NO_PRELUDE,
        "f = foreign \"turtle\" \"forward\" (Number) -> Unit f(1)",
    );
    let scheme = checked
        .typed
        .schemes
        .values()
        .next()
        .expect("f has a scheme");
    assert!(scheme.vars.is_empty());
    assert_eq!(scheme.ty.to_string(), "(Number) -> Unit");
}

#[test]
fn a_foreign_declaration_lowers_to_a_let_of_a_foreign_node() {
    let checked = accepted(
        NO_PRELUDE,
        "f = foreign \"turtle\" \"forward\" (Number, Bool) -> String f",
    );
    let ExprKind::Let { value, .. } = &checked.root.kind else {
        panic!("a declaration is a let");
    };
    let ExprKind::Foreign {
        module,
        name,
        params,
        ret,
    } = &value.kind
    else {
        panic!("the value is a foreign node");
    };
    assert_eq!((module.as_str(), name.as_str()), ("turtle", "forward"));
    assert_eq!(params, &[Boundary::Number, Boundary::Bool]);
    assert_eq!(*ret, Boundary::Str);
}

#[test]
fn calls_are_checked_against_the_declared_types() {
    let decl = "forward = foreign \"turtle\" \"forward\" (Number) -> Unit\n";
    assert_eq!(type_of(NO_PRELUDE, &format!("{decl}forward(10)")), "Unit");
    assert!(
        first_error(NO_PRELUDE, &format!("{decl}forward(true)"))
            .message
            .contains("Number")
    );
    assert!(
        first_error(NO_PRELUDE, &format!("{decl}forward(1, 2)"))
            .message
            .contains("expects 1 argument")
    );
    assert!(
        first_error(NO_PRELUDE, &format!("{decl}forward(1) + 1"))
            .message
            .contains("Unit")
    );
}

#[test]
fn a_foreign_function_is_not_generic() {
    let decl = "id = foreign \"m\" \"id\" (Number) -> Number\n";
    assert!(!checks(NO_PRELUDE, &format!("{decl}id(\"s\")")));
}

#[test]
fn a_foreign_function_can_be_called_from_a_function() {
    let source = "forward = foreign \"turtle\" \"forward\" (Number) -> Unit\n\
                  square = program(n) do forward(n); forward(n) done\n\
                  square(3)";
    assert_eq!(type_of(NO_PRELUDE, source), "Unit");
}

#[test]
fn a_user_may_shadow_a_foreign_name() {
    let source = "f = foreign \"m\" \"f\" (Number) -> Unit\nf = 1\nf + 1";
    assert_eq!(type_of(NO_PRELUDE, source), "Number");
}

#[test]
fn foreign_is_still_a_name() {
    assert_eq!(type_of(NO_PRELUDE, "foreign = 1 foreign + 1"), "Number");
}

#[test]
fn types_beyond_the_boundary_are_spanned_errors() {
    for (ty, shape) in [
        ("{x: Number}", "a record"),
        ("[Number]", "a list"),
        ("(Number) -> Number", "a function"),
    ] {
        let params = format!("f = foreign \"m\" \"f\" ({ty}) -> Unit");
        let errors = errors_of(NO_PRELUDE, &params);
        assert_eq!(
            errors[0].message,
            format!("foreign functions can't take {shape} yet")
        );
        let at = params.find(ty).unwrap();
        assert_eq!(
            (errors[0].span.start, errors[0].span.end),
            (at, at + ty.len())
        );

        let ret = format!("f = foreign \"m\" \"f\" (Number) -> {ty}");
        let errors = errors_of(NO_PRELUDE, &ret);
        assert_eq!(
            errors[0].message,
            format!("foreign functions can't return {shape} yet")
        );
    }
}

#[test]
fn a_wildcard_type_is_a_spanned_error() {
    for (source, verb) in [
        ("f = foreign \"m\" \"f\" (_) -> Unit", "take"),
        ("f = foreign \"m\" \"f\" (Number) -> _", "return"),
    ] {
        let at = source.find('_').unwrap();
        let errors = errors_of(NO_PRELUDE, source);
        assert_eq!(
            errors[0].message,
            format!("foreign functions can't {verb} `_` yet; write the type out")
        );
        assert_eq!((errors[0].span.start, errors[0].span.end), (at, at + 1));
    }
}

#[test]
fn a_wildcard_inside_a_list_or_record_is_rejected_as_that_shape() {
    for (ty, shape) in [("[_]", "a list"), ("{x: _}", "a record")] {
        let source = format!("f = foreign \"m\" \"f\" ({ty}) -> Unit");
        assert_eq!(
            errors_of(NO_PRELUDE, &source)[0].message,
            format!("foreign functions can't take {shape} yet")
        );
    }
}

#[test]
fn an_unknown_type_name_is_a_spanned_error() {
    let source = "f = foreign \"m\" \"f\" (Point) -> Unit";
    let errors = errors_of(NO_PRELUDE, source);
    assert!(
        errors[0]
            .message
            .starts_with("foreign functions can't take `Point` yet")
    );
    assert_eq!(&source[errors[0].span.start..errors[0].span.end], "Point");
}

#[test]
fn the_module_and_name_must_be_strings() {
    for (source, what) in [
        ("f = foreign turtle \"f\" (Number) -> Unit", "module"),
        ("f = foreign \"m\" 3 (Number) -> Unit", "name"),
    ] {
        let errors = errors_of(NO_PRELUDE, source);
        assert_eq!(
            errors[0].message,
            format!("the {what} of a foreign function must be a string in quotes")
        );
    }
}

#[test]
fn a_signature_without_a_return_type_does_not_parse() {
    assert!(!checks(NO_PRELUDE, "f = foreign \"m\" \"f\" (Number)"));
    assert!(!checks(
        NO_PRELUDE,
        "f = foreign \"m\" \"f\" Number -> Unit"
    ));
}

const IMAGE: &str = "image = foreign type \"canvas\" \"image\"\n\
                     load = foreign \"canvas\" \"load_image\" (String) -> image\n\
                     draw = foreign \"canvas\" \"draw_image\" (image, Number, Number) -> Unit\n";

#[test]
fn a_foreign_type_is_the_type_a_foreign_function_returns_and_takes() {
    assert_eq!(
        type_or_error(NO_PRELUDE, &format!("{IMAGE}draw(load(\"cat.png\"), 1, 2)")).as_deref(),
        Ok("Unit")
    );
    assert_eq!(
        type_or_error(NO_PRELUDE, &format!("{IMAGE}load(\"cat.png\")")).as_deref(),
        Ok("image")
    );
    assert_eq!(
        type_or_error(NO_PRELUDE, &format!("{IMAGE}load")).as_deref(),
        Ok("(String) -> image")
    );
}

#[test]
fn a_foreign_signature_lowers_to_the_host_name_of_its_type() {
    let checked = accepted(NO_PRELUDE, &format!("{IMAGE}load"));
    let mut node = &checked.root;
    let mut found = None;
    while let ExprKind::Let { value, rest, .. } = &node.kind {
        if let ExprKind::Foreign { ret, .. } = &value.kind {
            found = Some(ret.clone());
            break;
        }
        match rest {
            Some(rest) => node = rest,
            None => break,
        }
    }
    assert_eq!(found, Some(Boundary::Foreign("canvas.image".to_string())));
}

#[test]
fn a_handle_can_be_held_and_passed_through_goat_functions() {
    let source = format!(
        "{IMAGE}twice = program(i) do draw(i, 0, 0); draw(i, 1, 1) done\n\
         twice(load(\"cat.png\"))"
    );
    assert_eq!(type_or_error(NO_PRELUDE, &source).as_deref(), Ok("Unit"));
}

#[test]
fn two_foreign_types_never_mix() {
    let source = "image = foreign type \"canvas\" \"image\"\n\
                  sound = foreign type \"audio\" \"sound\"\n\
                  load = foreign \"canvas\" \"load_image\" (String) -> image\n\
                  play = foreign \"audio\" \"play\" (sound) -> Unit\n\
                  play(load(\"cat.png\"))";
    let message = first_error(NO_PRELUDE, source).message;
    assert!(
        message.contains("image") && message.contains("sound"),
        "{message}"
    );
}

#[test]
fn a_foreign_type_is_not_a_number_or_a_string() {
    for (use_, other) in [("draw(1, 1, 2)", "Number"), ("draw(\"x\", 1, 2)", "String")] {
        let message = first_error(NO_PRELUDE, &format!("{IMAGE}{use_}")).message;
        assert!(
            message.contains("image") && message.contains(other),
            "{message}"
        );
    }
    let message = first_error(NO_PRELUDE, &format!("{IMAGE}load(load(\"x\"))")).message;
    assert!(
        message.contains("image") && message.contains("String"),
        "{message}"
    );
}

#[test]
fn a_foreign_type_cannot_be_used_as_a_number() {
    for use_ in [
        "load(\"x\") + 1",
        "load(\"x\") * load(\"y\")",
        "load(\"x\") < load(\"y\")",
        "load(\"x\") <= load(\"y\")",
        "-load(\"x\")",
    ] {
        let source = format!("{IMAGE}{use_}");
        assert!(!checks(NO_PRELUDE, &source), "{source} should not check");
    }
}

#[test]
fn handles_of_one_foreign_type_compare_for_identity() {
    for use_ in [
        "load(\"x\") == load(\"y\")",
        "load(\"x\") != load(\"y\")",
        "{a: load(\"x\")} == {a: load(\"y\")}",
    ] {
        let source = format!("{IMAGE}{use_}");
        assert_eq!(
            type_or_error(NO_PRELUDE, &source).as_deref(),
            Ok("Bool"),
            "{source}"
        );
    }
}

#[test]
fn handles_of_different_foreign_types_do_not_compare() {
    let source = format!(
        "{IMAGE}sound = foreign type \"audio\" \"sound\"\nhear = foreign \"audio\" \"hear\" (String) -> sound\nload(\"x\") == hear(\"y\")"
    );
    assert!(!checks(NO_PRELUDE, &source), "{source} should not check");
}

#[test]
fn a_foreign_type_has_no_fields_and_cannot_be_spread() {
    for use_ in [
        "load(\"x\").width",
        "{...load(\"x\"), w: 1}",
        "match load(\"x\") do Link(a, b) then 1 done",
    ] {
        let source = format!("{IMAGE}{use_}");
        assert!(!checks(NO_PRELUDE, &source), "{source} should not check");
    }
}

#[test]
fn a_program_cannot_build_a_handle() {
    for use_ in ["image", "image(1)", "image()", "Image"] {
        let source = format!("{IMAGE}{use_}");
        assert!(!checks(NO_PRELUDE, &source), "{source} should not check");
    }
    let message = first_error(NO_PRELUDE, &format!("{IMAGE}image")).message;
    assert!(
        message.contains("`image` is a type the host owns"),
        "{message}"
    );
}

#[test]
fn a_misspelled_foreign_type_is_a_spanned_error_naming_the_declared_one() {
    let source = "image = foreign type \"canvas\" \"image\"\n\
                  draw = foreign \"canvas\" \"draw_image\" (imgae, Number) -> Unit";
    let errors = errors_of(NO_PRELUDE, source);
    assert_eq!(
        errors[0].message,
        "foreign functions can't take `imgae` yet; did you mean the foreign type `image`?"
    );
    assert_eq!(&source[errors[0].span.start..errors[0].span.end], "imgae");
}

#[test]
fn a_foreign_type_is_declared_before_the_signature_that_uses_it() {
    let source = "load = foreign \"canvas\" \"load_image\" (String) -> image\n\
                  image = foreign type \"canvas\" \"image\"\n\
                  load";
    assert!(first_error(NO_PRELUDE, source).message.contains("`image`"));
}

#[test]
fn a_foreign_type_cannot_take_a_built_in_type_name() {
    let message = first_error(NO_PRELUDE, "Number = foreign type \"m\" \"n\"\n1").message;
    assert!(message.contains("`Number` is already a type"), "{message}");
}

#[test]
fn a_foreign_type_names_a_module_and_a_name_in_quotes() {
    let errors = errors_of(NO_PRELUDE, "image = foreign type canvas \"image\"\n1");
    assert_eq!(
        errors[0].message,
        "the module of a foreign function must be a string in quotes"
    );
}

#[test]
fn a_value_may_shadow_a_foreign_type() {
    let source = format!("{IMAGE}image = 1\nimage + 1");
    assert_eq!(type_or_error(NO_PRELUDE, &source).as_deref(), Ok("Number"));
}

#[test]
fn type_is_still_a_name_elsewhere() {
    assert_eq!(
        type_or_error(NO_PRELUDE, "type = 1 type + 1").as_deref(),
        Ok("Number")
    );
}

#[test]
fn one_host_name_declared_twice_is_one_type() {
    let source = "a = foreign type \"canvas\" \"image\"\n\
                  b = foreign type \"canvas\" \"image\"\n\
                  load = foreign \"canvas\" \"load_image\" (String) -> a\n\
                  draw = foreign \"canvas\" \"draw_image\" (b) -> Unit\n\
                  draw(load(\"cat.png\"))";
    assert_eq!(type_or_error(NO_PRELUDE, source).as_deref(), Ok("Unit"));
}

#[test]
fn a_model_cannot_hold_a_handle() {
    let source = "image = foreign type \"canvas\" \"image\"\n\
         load = foreign \"canvas\" \"load_image\" (String) -> image\n\
         init = {picture: load(\"a\"), n: 0}\n\
         update = program(model, event) do match event do Tick(dt) then model done done\n\
         draw = program(model) do [Circle({x: 1, y: 1, r: 1, color: \"red\"})] done";
    let errors = match check_with_prelude(goat_testkit::turtle::PRELUDE, source) {
        Ok(_) => panic!("a model holding a handle should not check"),
        Err(errors) => errors,
    };
    assert!(
        errors[0]
            .message
            .starts_with("the model can't hold `image`"),
        "{}",
        errors[0].message
    );
    assert!(errors[0].span.end > errors[0].span.start);
}

#[test]
fn two_declarations_of_one_host_name_are_one_type() {
    let declarations = "a = foreign type \"canvas\" \"image\"\n\
                        b = foreign type \"canvas\" \"image\"\n\
                        make = foreign \"canvas\" \"make\" () -> a\n\
                        show = foreign \"canvas\" \"show\" (b) -> Unit\n";
    let source = format!("{declarations}show(make())");
    assert!(
        checks(NO_PRELUDE, &source),
        "{:?}",
        check_with_prelude(NO_PRELUDE, &source).err()
    );
}

#[test]
fn the_same_name_in_another_module_is_another_type() {
    let source = "a = foreign type \"canvas\" \"image\"\n\
                  b = foreign type \"audio\" \"image\"\n\
                  make = foreign \"canvas\" \"make\" () -> a\n\
                  show = foreign \"audio\" \"show\" (b) -> Unit\n\
                  show(make())";
    assert!(!checks(NO_PRELUDE, source), "{source} should not check");
}

#[test]
fn an_unknown_compiler_function_is_an_error_at_the_declaration() {
    let source = "f = foreign \"math\" \"sqrt\" (Int) -> Int\nf(4)";
    let error = first_error(NO_PRELUDE, source);
    assert_eq!(
        goat_testkit::covered(source, &error),
        "foreign \"math\" \"sqrt\" (Int) -> Int"
    );
    assert!(error.message.contains("`math`"), "{}", error.message);
    accepted(
        NO_PRELUDE,
        "f = foreign \"math\" \"sqrt\" (Number) -> Number\nf(4)",
    );
    accepted(
        NO_PRELUDE,
        "f = foreign \"host\" \"sqrt\" (Int) -> Int\nf(4)",
    );
}

#[test]
fn a_foreign_type_in_a_compiler_module_is_an_error_at_the_declaration() {
    for module in ["math", "text"] {
        let source = format!("t = foreign type \"{module}\" \"thing\"\n1");
        let error = first_error(NO_PRELUDE, &source);
        assert_eq!(
            goat_testkit::covered(&source, &error),
            format!("foreign type \"{module}\" \"thing\"")
        );
        assert!(
            error.message.contains(&format!("`{module}`")),
            "{}",
            error.message
        );
    }
    accepted(NO_PRELUDE, "t = foreign type \"host\" \"thing\"\n1");
}
