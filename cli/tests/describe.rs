//! `print` is goat code over `describe` and the write builtins: a program can
//! write its own printer, and the prelude's one prints what it always did. Each
//! program runs through the interpreter and wasm, which must agree (see
//! `support::run`).

#[allow(dead_code)]
mod support;

use support::run;

const BUILD: &str = "build = program(n, acc) do \
                       if n < 1 then acc else build(n - 1, Link(n, acc)) done \
                     done\n";

/// A JSON-ish writer: lists are arrays, records are objects, a tag is an
/// object with its name and arguments.
const JSON: &str = r#"tag Shot = Miss | Hit(Int, String)

json_items = program(xs, first) do
  match xs do
    [x, ...rest] then
      if first then nothing() else write_text(",") done;
      json(x);
      json_items(rest, false)
    [] then nothing()
  done
done

json_fields = program(fs, first) do
  match fs do
    [f, ...rest] then
      if first then nothing() else write_text(",") done;
      write_text("\"");
      write_text(f.label);
      write_text("\":");
      json(f.value);
      json_fields(rest, false)
    [] then nothing()
  done
done

json = program(v) do
  match v do
    ValNumber(n) then write_number(n)
    ValWhole(n) then write_whole(n)
    ValText(s) then
      write_text("\"");
      write_text(s);
      write_text("\"")
    ValBool(b) then if b then write_text("true") else write_text("false") done
    ValUnit then write_text("null")
    ValItems(xs) then
      write_text("[");
      json_items(xs, true);
      write_text("]")
    ValFields(fs) then
      write_text("{");
      json_fields(fs, true);
      write_text("}")
    ValTag(name, args) then
      write_text("{\"tag\":\"");
      write_text(name);
      write_text("\",\"args\":[");
      json_items(args, true);
      write_text("]}")
    ValFunction then write_text("null")
  done
done

json(describe({name: "goat", tags: ["a", "b"], shot: Hit(2, "x"), ok: true, none: Miss}));
end_line()
"#;

#[test]
fn a_program_writes_its_own_printer_with_describe() {
    assert_eq!(
        run(JSON),
        r#"{"name":"goat","none":{"tag":"Miss","args":[]},"ok":true,"shot":{"tag":"Hit","args":[2,"x"]},"tags":["a","b"]}"#
    );
}

#[test]
fn print_shows_every_kind_of_value() {
    for (value, shown) in [
        ("1", "1"),
        ("2.5", "2.5"),
        ("\"hi\"", "hi"),
        ("true", "true"),
        ("nothing()", "Unit"),
        ("[]", "[]"),
        ("[[1], [2, 3]]", "[[1], [2, 3]]"),
        ("[\"a\"]", "[\"a\"]"),
        ("{b: 1, a: \"x\"}", "{a: \"x\", b: 1}"),
        ("{r: {z: [1.5], y: Miss}}", "{r: {y: Miss, z: [1.5]}}"),
        ("Hit(1, \"s\")", "Hit(1, \"s\")"),
        ("Miss", "Miss"),
        ("[Miss, Hit(0, \"\")]", "[Miss, Hit(0, \"\")]"),
        ("program(x) do x done", "<function>"),
        ("{f: program(x) do x done}", "{f: <function>}"),
    ] {
        let src = format!("tag Shot = Miss | Hit(Int, String)\nprint({value})");
        assert_eq!(run(&src), shown, "{value}");
    }
}

#[test]
fn print_works_as_a_value() {
    let each = "for_each = program(xs, f) do\n  match xs do\n    [x, ...rest] then f(x); for_each(rest, f)\n    [] then nothing()\n  done\ndone\n";
    assert_eq!(run(&format!("{each}for_each([1, 2, 3], print)")), "1\n2\n3");
}

#[test]
fn the_write_builtins_work_as_values() {
    assert_eq!(
        run("f = write_text\ng = write_whole\nh = end_line\nf(\"n=\"); g(7); h()"),
        "n=7"
    );
}

#[test]
fn a_whole_number_and_a_decimal_write_as_before() {
    assert_eq!(
        run("write_whole(7); write_text(\" \"); write_number(2.5); end_line()"),
        "7 2.5"
    );
}

#[test]
fn print_a_long_list_in_constant_stack() {
    let src = format!("{BUILD}print(build(100000, []))");
    let out = run(&src);
    assert!(out.starts_with("[1, 2, 3, "), "{}", &out[..40]);
    assert!(
        out.ends_with(", 99999, 100000]"),
        "{}",
        &out[out.len() - 40..]
    );
}

#[test]
fn a_user_defined_print_shadows_the_prelude_one() {
    assert_eq!(
        run("print = program(x) do write_text(\"mine\"); end_line() done\nprint(1)"),
        "mine"
    );
}

#[test]
fn a_program_can_still_name_its_own_value_tags() {
    assert_eq!(
        run("tag Maybe = Nothing | Just(_)\nprint(Just(1))"),
        "Just(1)"
    );
}

#[test]
fn a_user_group_nested_five_thousand_deep_still_prints() {
    let src = "tag Pile = Nil | Cons(_, Pile)\n\
               pile = program(n, acc) do if n < 1 then acc else pile(n - 1, Cons(n, acc)) done done\n\
               print(pile(5000, Nil))";
    let (lines, _) = support::compiled(src);
    let out = lines.join("\n");
    assert!(out.starts_with("Cons(1, Cons(2, "), "{}", &out[..30]);
    assert!(out.ends_with(&format!("Cons(5000, Nil){}", ")".repeat(4999))));
}
