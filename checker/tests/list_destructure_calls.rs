//! A function named across a list destructuring is typed with its definition, as one named
//! across a binding or a record destructuring is.

use goat_checker::export::certify;
use goat_testkit::blame;
use goat_testkit::turtle::{PRELUDE, check};

/// `program` with `@` replaced by each way of binding `m`, the list destructuring first.
fn bound_each_way(program: &str) -> [String; 3] {
    ["xs = [3]\n[m] = xs", "m = 3", "r = {m: 3}\n{m} = r"]
        .map(|binding| program.replace('@', binding))
}

#[test]
fn a_call_across_a_destructuring_is_typed_like_any_other() {
    for program in [
        "a = program() do join_text(b(), \"x\") done\n@\nb = program() do 2 done\nprint(1)",
        "a = program() do join_text(b(), \"x\") done\n@\nb = program() do 2 done\nprint(a())",
        "a = program() do f = b\n join_text(f(), \"x\") done\n@\nb = program() do 2 done\nprint(1)",
        "a = program(x, n) do if n < 1 then x else b(\"s\", n - 1) done done\n@\n\
         b = program(y, n) do if n < 1 then y else a(1, n - 1) done done\nprint(1)",
        "o = program() do\n a = program() do join_text(b(), \"x\") done\n @\n \
         b = program() do 2 done\n 1\ndone\nprint(o())",
        "a = program() do join_text(b(), \"x\") done\n@\nprint(0);\nb = program() do 2 done\nprint(1)",
        "a = program() do b() + 1 done\n@\n[n] = [m]\nys = [n]\n[p] = ys\n\
         b = program() do \"two\" done\nprint(1)",
    ] {
        let [list, plain, record] = bound_each_way(program).map(|source| {
            let errors = check(&source).map(|_| ()).expect_err(&source);
            errors.into_iter().map(|e| e.message).collect::<Vec<_>>()
        });
        assert_eq!(list, plain, "{program}");
        assert_eq!(list, record, "{program}");
    }
}

#[test]
fn a_well_typed_call_across_a_destructuring_certifies() {
    for program in [
        "a = program() do b() done\n@\nb = program() do 2 done\nprint(a())",
        "a = program() do f = b\n f() done\n@\nb = program() do m done\nprint(a())",
        "a = program() do b() done\n@\nb = program() do c() done\nys = [m, m]\n[p, ...r] = ys\n\
         c = program() do \"two\" done\nprint(a())",
    ] {
        for source in bound_each_way(program) {
            let checked = check(&source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
            certify(&checked).unwrap_or_else(|e| panic!("{source}: {e}"));
        }
    }
}

#[test]
fn a_call_that_runs_before_the_names_are_bound_is_refused() {
    let source = "a = program() do b() done\nxs = [3]\nx = a();\n[m] = xs\n\
                  b = program() do m done\nprint(x)";
    assert_eq!(
        blame(PRELUDE, source),
        (
            "a".to_string(),
            "`a` uses `m` before it is defined".to_string()
        )
    );
}

#[test]
fn a_destructured_value_that_is_not_a_list_is_blamed_on_the_pattern() {
    let source = "a = program() do b() done\n[m, n] = 5\nb = program() do 2 done\nprint(a())";
    assert_eq!(blame(PRELUDE, source).0, "[m, n]");
}

#[test]
fn the_items_of_one_list_share_a_type() {
    let source = "a = program() do b() done\nxs = []\n[m, n] = xs\n\
                  b = program() do join_text(m, \"x\") done\nprint(n + 1)";
    assert!(check(source).is_err());
}

#[test]
fn what_follows_a_list_destructuring_is_not_part_of_the_interactive_contract() {
    let source = "helped = program() do helper() done\nxs = [3]\n[m] = xs\n\
                  helper = program() do 1 done\n\
                  init = 0\nupdate = program(model, event) do model done\n\
                  draw = program(model) do [] done\nprint(helped())";
    let checked = check(source).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(checked.interactive.is_none());
}
