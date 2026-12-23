//! A program's own tags win over goat's built-in ones (ADR 0016).

use goat_checker::export::certify;
use goat_checker::query::{ItemKind, complete};
use goat_checker::{GoatError, lower_prelude};
use goat_testkit::turtle::{PRELUDE, check, vocab};

fn errors(source: &str) -> Vec<GoatError> {
    check(source).err().unwrap_or_default()
}

fn one_error(source: &str) -> (String, String) {
    let errors = errors(source);
    assert_eq!(errors.len(), 1, "{source}: {errors:?}");
    let error = &errors[0];
    let covered = source[error.span.start..error.span.end].to_string();
    (error.message.clone(), covered)
}

#[test]
fn a_program_may_declare_the_preludes_tag_names() {
    for source in [
        "tag Prize = Found(Number) | Nope print(Found(1))",
        "tag Maybe = None | Some(_) match Some(1) do Some(x) then x None then 0 done",
        "tag Option = None | Some(_) match None do Some(x) then x None then 0 done",
        "tag Empty | Full print([Empty, Full])",
        "tag Lookup = Missing | Found(_) print(Found(Missing))",
        "tag Empty | Full tag Chain = Link | Rope \
         xs = [1, 2]; for x in xs do print(x) done; \
         match xs do [a, ...rest] then a + length(rest) else 0 done",
        "tag Own = DictLeaf | DictNode print([DictLeaf, DictNode])",
        "tag Missing | Sword talk = channel(); talk.send(Sword); print(talk.try_receive())",
    ] {
        let checked = check(source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        certify(&checked).unwrap_or_else(|failure| panic!("{source}: {failure}"));
    }
}

#[test]
fn one_program_still_declares_a_name_once() {
    for source in [
        "tag Found tag Found 1",
        "tag A = Missing | Missing 1",
        "tag Empty tag B = Empty | C 1",
    ] {
        let messages: Vec<String> = errors(source).into_iter().map(|e| e.message).collect();
        assert!(
            messages.iter().any(|m| m.starts_with("duplicate tag `")
                && m.ends_with("`; a tag belongs to exactly one declaration")),
            "{source}: {messages:?}"
        );
    }
}

const BAG: &str = "d = dict().set(\"a\", 1)\n";

#[test]
fn an_arm_beside_goats_tags_is_told_whose_tag_it_named() {
    let message = "`Missing` here is your own tag, from `tag Weapon`. `d.get(\"a\")` answers \
                   goat's `Missing`, so write `else` for that arm.";
    for arms in [
        "Found(x) then x Missing then 0",
        "Missing then 0 Found(x) then x",
        "Missing then 0 else 1",
    ] {
        let source =
            format!("tag Weapon = Missing | Sword\n{BAG}match d.get(\"a\") do {arms} done");
        assert_eq!(
            one_error(&source),
            (message.to_string(), "Missing".to_string())
        );
    }
}

#[test]
fn an_unnamed_group_is_named_by_its_declaration() {
    let source =
        format!("tag Sword | Missing\n{BAG}match d.get(\"a\") do Missing then 0 else 1 done");
    let (message, _) = one_error(&source);
    assert!(
        message.starts_with("`Missing` here is your own tag, from `tag Sword | Missing`."),
        "{message}"
    );
}

#[test]
fn a_program_that_replaced_both_tags_is_told_so() {
    let source = format!(
        "tag Maybe = Found(_) | Missing\n{BAG}match d.get(\"a\") do Found(x) then x Missing then 0 done"
    );
    let message = "Your `tag Maybe` replaces goat's `Missing` and `Found`, so an arm here can't \
                   name goat's. Give your tags other names.";
    assert_eq!(
        one_error(&source),
        (message.to_string(), "Found".to_string())
    );
}

#[test]
fn an_arm_of_goats_tag_is_refused_on_the_programs_own_value() {
    let source = "tag Weapon = Missing | Sword\n\
                  match Sword do Missing then 0 Found(x) then x done";
    let messages: Vec<String> = errors(source).into_iter().map(|e| e.message).collect();
    assert_eq!(
        messages,
        [
            "this arm matches `Found`, but the value is only ever `Missing` or `Sword`",
            "`match` doesn't handle `Sword`; add an arm for it or an `else`",
        ]
    );
}

#[test]
fn a_clash_met_at_a_call_says_the_two_tags_differ() {
    let source = format!(
        "tag Weapon = Missing | Sword\n\
         f = program(x) do match x do Missing then 0 else 1 done done\n{BAG}f(d.get(\"a\"))"
    );
    let (message, _) = one_error(&source);
    assert_eq!(
        message,
        "the tag `Missing` is not allowed here; the other side never has it. \
         Your `Missing` and goat's `Missing` are different tags."
    );
}

#[test]
fn goats_group_is_told_apart_from_the_programs_of_the_same_name() {
    let call = format!("{BAG}f = program(x) do x + 1 done\nf(d.get(\"a\"))");
    let (message, _) = one_error(&call);
    assert_eq!(
        message,
        "type mismatch: expected `Number`, found `Lookup(Number)`"
    );
    let (message, _) = one_error(&format!("tag Lookup = Gone | Kept\n{call}"));
    assert_eq!(
        message,
        "type mismatch: expected `Number`, found `goat's Lookup(Number)`"
    );
}

#[test]
fn no_message_or_type_carries_the_hidden_label() {
    let hidden = goat_checker::ty::SHADOW_MARK;
    for source in [
        "tag Maybe = Missing | Found(_) 1 + Found(2)",
        "tag Maybe = Missing | Found(_) x = Missing; x.name",
        "tag Missing | Sword x = Missing; x + 1",
        "tag Maybe = Missing | Found(Number) Found",
        "tag Maybe = Missing | Found(_) Missing(1)",
        "tag Maybe = Missing | Found(_) Found(1) < Sword",
        "tag Maybe = Missing | Found(_) match Missing do Missing then 1 done",
        "tag Maybe = Missing | Found(_) match Missing do Missing then 1 Found(x) then x else 2 done",
        "tag Maybe = Missing | Found(_) x = [Found(1), 2]; x",
    ] {
        let all = match check(source) {
            Ok(checked) => checked.typed.warnings,
            Err(errors) => errors,
        };
        assert!(!all.is_empty(), "{source} says nothing");
        for error in all {
            assert!(!error.message.contains(hidden), "{source}: {error:?}");
            for label in &error.labels {
                assert!(!label.message.contains(hidden), "{source}: {error:?}");
            }
        }
    }
    let checked = check("tag Maybe = Missing | Found(_) {a: Missing, b: Found(1)}").unwrap();
    let shown = checked.typed.show(&checked.typed.root_ty);
    assert!(!shown.contains(hidden), "{shown:?}");
}

#[test]
fn completion_offers_only_the_goat_tags_an_arm_can_still_name() {
    let source = "tag Weapon = Missing | Sword\nd = dict()\nmatch d.get(\"a\") do\n  ";
    let lowered = lower_prelude(PRELUDE, &vocab()).unwrap();
    let tags: Vec<String> = complete(PRELUDE, &lowered, source, source.len())
        .unwrap()
        .items
        .into_iter()
        .filter(|item| item.kind == ItemKind::Tag)
        .map(|item| item.label)
        .collect();
    assert_eq!(tags, ["Found"]);
}
