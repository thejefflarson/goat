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
        "tag Prize = Some(Number) | Nope print(Some(1))",
        "tag Prize = Ok(Number) | Nope print(Ok(1))",
        "tag Result = Ok(_) | Err(_) match Err(1) do Ok(x) then x Err(e) then e done",
        "tag Log = Err | Info print([Err, Info]); print(to_option(ok_or(first([1]), \"none\")))",
        "tag Maybe = None | Some(_) match Some(1) do Some(x) then x None then 0 done",
        "tag Option = None | Some(_) match None do Some(x) then x None then 0 done",
        "tag Empty | Full print([Empty, Full])",
        "tag Option = None | Some(_) print(Some(None))",
        "tag Empty | Full tag Chain = Link | Rope \
         xs = [1, 2]; for x in xs do print(x) done; \
         match xs do [a, ...rest] then a + length(rest) else 0 done",
        "tag Own = DictLeaf | DictNode print([DictLeaf, DictNode])",
        "tag None | Sword talk = channel(); talk.send(Sword); print(talk.try_receive())",
    ] {
        let checked = check(source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        certify(&checked).unwrap_or_else(|failure| panic!("{source}: {failure}"));
    }
}

#[test]
fn one_program_still_declares_a_name_once() {
    for source in [
        "tag Some tag Some 1",
        "tag A = None | None 1",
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
    let message = "`None` here is your own tag, from `tag Weapon`. `d.get(\"a\")` answers \
                   goat's `None`, so write `else` for that arm.";
    for arms in [
        "Some(x) then x None then 0",
        "None then 0 Some(x) then x",
        "None then 0 else 1",
    ] {
        let source = format!("tag Weapon = None | Sword\n{BAG}match d.get(\"a\") do {arms} done");
        assert_eq!(
            one_error(&source),
            (message.to_string(), "None".to_string())
        );
    }
}

#[test]
fn an_unnamed_group_is_named_by_its_declaration() {
    let source = format!("tag Sword | None\n{BAG}match d.get(\"a\") do None then 0 else 1 done");
    let (message, _) = one_error(&source);
    assert!(
        message.starts_with("`None` here is your own tag, from `tag Sword | None`."),
        "{message}"
    );
}

#[test]
fn a_program_that_replaced_both_tags_is_told_so() {
    let source = format!(
        "tag Maybe = Some(_) | None\n{BAG}match d.get(\"a\") do Some(x) then x None then 0 done"
    );
    let message = "Your `tag Maybe` replaces goat's `None` and `Some`, so an arm here can't \
                   name goat's. Give your tags other names.";
    assert_eq!(
        one_error(&source),
        (message.to_string(), "Some".to_string())
    );
}

#[test]
fn an_arm_of_goats_tag_is_refused_on_the_programs_own_value() {
    let source = "tag Weapon = None | Sword\n\
                  match Sword do None then 0 Some(x) then x done";
    let messages: Vec<String> = errors(source).into_iter().map(|e| e.message).collect();
    assert_eq!(
        messages,
        [
            "this arm matches `Some`, but the value is only ever `None` or `Sword`",
            "`match` doesn't handle `Sword`; add an arm for it or an `else`",
        ]
    );
}

#[test]
fn a_clash_met_at_a_call_says_the_two_tags_differ() {
    let source = format!(
        "tag Weapon = None | Sword\n\
         f = program(x) do match x do None then 0 else 1 done done\n{BAG}f(d.get(\"a\"))"
    );
    let (message, _) = one_error(&source);
    assert_eq!(
        message,
        "the tag `None` is not allowed here; the other side never has it. \
         Your `None` and goat's `None` are different tags."
    );
}

#[test]
fn goats_group_is_told_apart_from_the_programs_of_the_same_name() {
    let call = format!("{BAG}[d.get(\"a\"), 1]");
    let (message, _) = one_error(&call);
    assert_eq!(
        message,
        "type mismatch: expected `Option(Number)`, found `Number`"
    );
    let (message, _) = one_error(&format!("tag Option = Gone | Kept\n{call}"));
    assert_eq!(
        message,
        "type mismatch: expected `goat's Option(Number)`, found `Number`"
    );
}

#[test]
fn no_message_or_type_carries_the_hidden_label() {
    let hidden = goat_checker::ty::SHADOW_MARK;
    for source in [
        "tag Maybe = None | Some(_) 1 + Some(2)",
        "tag Maybe = None | Some(_) x = None; x.name",
        "tag None | Sword x = None; x + 1",
        "tag Maybe = None | Some(Number) Some",
        "tag Maybe = None | Some(_) None(1)",
        "tag Maybe = None | Some(_) Some(1) < Sword",
        "tag Maybe = None | Some(_) match None do None then 1 done",
        "tag Maybe = None | Some(_) match None do None then 1 Some(x) then x else 2 done",
        "tag Maybe = None | Some(_) x = [Some(1), 2]; x",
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
    let checked = check("tag Maybe = None | Some(_) {a: None, b: Some(1)}").unwrap();
    let shown = checked.typed.show(&checked.typed.root_ty);
    assert!(!shown.contains(hidden), "{shown:?}");
}

#[test]
fn completion_offers_only_the_goat_tags_an_arm_can_still_name() {
    let source = "tag Weapon = None | Sword\nd = dict()\nmatch d.get(\"a\") do\n  ";
    let lowered = lower_prelude(PRELUDE, &vocab()).unwrap();
    let tags: Vec<String> = complete(PRELUDE, &lowered, source, source.len())
        .unwrap()
        .items
        .into_iter()
        .filter(|item| item.kind == ItemKind::Tag)
        .map(|item| item.label)
        .collect();
    assert_eq!(tags, ["Some"]);
}

#[test]
fn a_hint_never_names_the_librarys_internal_tags() {
    for source in [
        "x = DictLeef x",
        "match 1 do DictLeef then 0 else 1 done",
        "d = dict() match d.tree do DictNod(a, b, c, e, f) then 0 else 1 done",
    ] {
        let messages: Vec<String> = errors(source).into_iter().map(|e| e.message).collect();
        assert!(!messages.is_empty(), "{source}");
        assert!(
            !messages.iter().any(|m| m.contains("did you mean")),
            "{source}: {messages:?}"
        );
    }
}

#[test]
fn a_hint_names_a_programs_own_tag_of_an_internal_name() {
    for source in [
        "tag Own = DictLeaf | DictNode x = DictLeef x",
        "tag Own = DictLeaf | DictNode match DictNode do DictLeef then 0 else 1 done",
    ] {
        let messages: Vec<String> = errors(source).into_iter().map(|e| e.message).collect();
        assert!(
            messages
                .iter()
                .any(|m| m.contains("did you mean") && m.contains("`DictLeaf`")),
            "{source}: {messages:?}"
        );
    }
}
