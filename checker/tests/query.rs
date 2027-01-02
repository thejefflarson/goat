//! `scope_at`, `type_of` and `complete` on buffers that do not parse: every
//! source here is incomplete, and `|` marks the cursor.

use goat_checker::lower::PreludeLowered;
use goat_checker::lower_prelude;
use goat_checker::query::{Analysis, Binding, Completions, Item, ItemKind, Origin, complete};
use goat_parser::interp::parse_recovering;
use goat_parser::rule::Rule;
use goat_testkit::turtle::PRELUDE;
use std::sync::LazyLock;

fn lowered() -> &'static PreludeLowered {
    static LOWERED: LazyLock<PreludeLowered> =
        LazyLock::new(|| lower_prelude(PRELUDE, &goat_testkit::turtle::vocab()).unwrap());
    &LOWERED
}

/// The source and the cursor: the last `|`, since a tag declaration has its own.
fn split(marked: &str) -> (String, usize) {
    let at = marked.rfind('|').expect("a cursor");
    (format!("{}{}", &marked[..at], &marked[at + 1..]), at)
}

fn analyze(marked: &str) -> (Analysis, String, usize) {
    let (source, cursor) = split(marked);
    let cst = parse_recovering(&source).cst;
    (
        Analysis::new(PRELUDE, lowered(), cst, cursor),
        source,
        cursor,
    )
}

fn scope(marked: &str) -> Vec<Binding> {
    let (analysis, _, cursor) = analyze(marked);
    analysis.scope_at(cursor)
}

/// The program's own names in scope, with their types.
fn own(marked: &str) -> Vec<(String, String)> {
    scope(marked)
        .into_iter()
        .filter(|b| b.origin == Origin::Program)
        .map(|b| (b.name, b.ty.map_or("?".into(), |t| t.to_string())))
        .collect()
}

fn own_names(marked: &str) -> Vec<String> {
    own(marked).into_iter().map(|(name, _)| name).collect()
}

fn pair(name: &str, ty: &str) -> (String, String) {
    (name.into(), ty.into())
}

fn complete_at(marked: &str) -> Option<Completions> {
    let (source, cursor) = split(marked);
    complete(PRELUDE, lowered(), &source, cursor)
}

fn labels(marked: &str) -> Vec<String> {
    complete_at(marked)
        .unwrap_or_else(|| panic!("{marked:?} completes"))
        .items
        .into_iter()
        .map(|i| i.label)
        .collect()
}

fn item(marked: &str, label: &str) -> Item {
    complete_at(marked)
        .unwrap_or_else(|| panic!("{marked:?} completes"))
        .items
        .into_iter()
        .find(|i| i.label == label)
        .unwrap_or_else(|| panic!("{label} offered at {marked:?}"))
}

#[test]
fn every_function_of_a_block_is_in_scope_above_it() {
    let below = "bee = program() do 2 done";
    for marked in [
        format!("|\n{below}"),
        format!("x = 1;\nbe|;\n{below}"),
        format!("x = be|\n;{below}"),
        format!("wrap = program() do\nbe|;\n{below}\ndone"),
        format!("wrap = program() do\n|\n{below}\ndone"),
        format!("be|;\n{{n}} = {{n: 1}}\n{below}"),
        format!("a = program() do\nbe|;\ndone;\n{below}"),
    ] {
        assert!(own_names(&marked).contains(&"bee".to_string()), "{marked}");
        assert!(labels(&marked).contains(&"bee".to_string()), "{marked}");
    }
}

#[test]
fn a_binding_above_shadows_a_later_function_of_its_name() {
    let marked = "x = 1\n|\nx = program() do \"a\" done";
    assert_eq!(own(marked), [pair("x", "Number")]);
    let above = "|\nx = 1\nx = program() do \"a\" done";
    assert_eq!(own(above), [pair("x", "() -> String")]);
}

#[test]
fn a_later_value_is_not_in_scope() {
    assert!(own_names("|\nm = 5").is_empty());
}

#[test]
fn scope_lists_earlier_bindings_latest_first_with_their_types() {
    assert_eq!(
        own("a = 1\nb = \"x\"\n|"),
        [pair("b", "String"), pair("a", "Number")]
    );
}

#[test]
fn scope_leaves_out_a_later_binding_and_the_one_being_defined() {
    assert_eq!(own_names("a = 1\nb = |\nc = 3"), ["a"]);
    assert_eq!(own_names("a = 1\nb = |"), ["a"]);
}

#[test]
fn scope_shadows_an_earlier_binding_with_a_later_one() {
    assert_eq!(own("a = 1\na = \"s\"\n|"), [pair("a", "String")]);
}

#[test]
fn scope_includes_the_prelude_and_the_builtins() {
    let found = scope("|");
    let get = |name: &str| found.iter().find(|b| b.name == name).unwrap();
    assert_eq!(get("forward").origin, Origin::Prelude);
    assert_eq!(
        get("forward").ty.as_ref().unwrap().to_string(),
        "(Number) -> Unit"
    );
    assert_eq!(
        get("item").params.as_deref(),
        Some(&["xs".into(), "n".into()][..])
    );
    assert_eq!(get("print").origin, Origin::Prelude);
    assert_eq!(get("describe").origin, Origin::Builtin);
    assert!(!found.iter().any(|b| b.name == "_"));
}

#[test]
fn a_user_binding_shadows_a_prelude_name() {
    let found = scope("color = 7\n|");
    let colors: Vec<_> = found.iter().filter(|b| b.name == "color").collect();
    assert_eq!(colors.len(), 1);
    assert_eq!(colors[0].origin, Origin::Program);
}

#[test]
fn scope_shows_a_parameter_only_inside_its_function() {
    let found = own("f = program(s, k) do\n  s == \"a\" and |\ndone");
    assert_eq!(found.len(), 3, "{found:?}");
    assert_eq!(found[0].0, "k");
    assert_eq!(found[1], pair("s", "String"));
    assert_eq!(found[2].0, "f");
    assert_eq!(own_names("f = program(n, m) do\n  n\ndone\n|"), ["f"]);
    assert_eq!(own_names("f = program(n|, m) do\n  n\ndone"), ["f"]);
}

#[test]
fn a_function_is_in_scope_inside_its_own_body() {
    let names = own_names("f = program(n) do\n  1\ndone\ng = program(k) do\n  |\ndone");
    assert_eq!(names, ["k", "f", "g"]);
}

#[test]
fn scope_shows_a_pattern_binding_in_its_arm_with_the_payload_type() {
    let found = own("tag Shape = Circle(Number) | Dot\ns = Circle(1)\n\
         match s do\n  Circle(r) then r + |\n  Dot then 0\ndone");
    assert_eq!(found[0], pair("r", "Number"));
    assert!(
        own_names(
            "tag Shape = Circle(Number) | Dot\nmatch Dot do\n  Circle(r) then 1\n  Dot then |\ndone"
        )
        .iter()
        .all(|n| n != "r")
    );
}

#[test]
fn scope_shows_a_loop_variable_only_inside_the_loop() {
    assert_eq!(own_names("for i from 1 to 3 do\n  |\ndone"), ["i"],);
    assert!(own_names("for i from 1 to 3 do\n  i\ndone\n|").is_empty());
}

#[test]
fn scope_works_on_a_buffer_that_does_not_parse() {
    assert_eq!(
        own("a = 1\nb = {x: 2\nc = |"),
        [pair("b", "{x: Number}"), pair("a", "Number")]
    );
}

#[test]
fn type_of_an_expression_before_a_dot_on_a_broken_buffer() {
    let (analysis, source, _) = analyze("p = {x: 1, y: \"s\"}\nq = p.|");
    let at = source.find("p.").unwrap();
    let node = analysis.cst().root();
    let found = analysis.type_of_span(at..at + 1);
    assert_eq!(found.unwrap().to_string(), "{x: Number, y: String}");
    assert!(node.span().len() == source.len());
}

#[test]
fn type_of_a_node_matches_type_of_its_span() {
    let (analysis, source, _) = analyze("n = 1 + 2\nm = |");
    let root = analysis.cst().root();
    let value = root
        .children()
        .flat_map(|c| c.children())
        .find(|c| c.is_rule(Rule::Declaration))
        .and_then(|d| d.child(Rule::Value))
        .unwrap();
    assert_eq!(&source[value.trimmed_span()], "1 + 2");
    assert_eq!(analysis.type_of(value).unwrap().to_string(), "Number");
}

#[test]
fn type_of_is_none_where_nothing_was_settled() {
    let (analysis, _, _) = analyze("a = |");
    assert_eq!(analysis.type_of_span(100..101), None);
}

#[test]
fn a_type_error_elsewhere_does_not_hide_the_types_of_what_is_fine() {
    let found = own("a = 1\nb = a + \"x\"\nc = {k: 2}\n|");
    assert_eq!(found[0], pair("c", "{k: Number}"));
    assert_eq!(found[2], pair("a", "Number"));
}

#[test]
fn a_field_offers_the_members_of_the_base_type_and_nothing_else() {
    let marked = "p = {x: 1, y: \"s\"}\nturtle = {heading: 90, pen_up: true}\np.|";
    let found = complete_at(marked).unwrap();
    let labels: Vec<_> = found.items.iter().map(|i| i.label.as_str()).collect();
    assert_eq!(labels, ["x", "y"]);
    assert!(found.items.iter().all(|i| i.kind == ItemKind::Field));
    assert_eq!(item(marked, "x").detail, "Number");
    assert_eq!(item(marked, "y").detail, "String");
    assert_eq!(found.from, marked.replace('|', "").len());
}

#[test]
fn a_half_typed_field_filters_by_prefix_and_ignores_the_unfinished_access() {
    let marked = "turtle = {heading: 90, height: 2, pen: true}\nturtle.he|";
    let found = complete_at(marked).unwrap();
    assert_eq!(
        found
            .items
            .iter()
            .map(|i| i.label.as_str())
            .collect::<Vec<_>>(),
        ["heading", "height"]
    );
    assert_eq!(found.from, marked.len() - 3);
}

#[test]
fn a_field_of_a_chain_uses_the_type_at_each_step() {
    let marked = "w = {pos: {x: 1, y: 2}, name: \"w\"}\nw.pos.|";
    assert_eq!(labels(marked), ["x", "y"]);
}

#[test]
fn a_field_that_holds_a_list_is_detailed_as_list_of_its_item() {
    let found = complete_at("w = {path: [1, 2], name: \"w\"}\nw.|").expect("completions");
    let details: Vec<_> = found
        .items
        .iter()
        .map(|i| (i.label.as_str(), i.detail.as_str()))
        .collect();
    assert_eq!(details, [("path", "List(Number)"), ("name", "String")]);
}

#[test]
fn a_field_of_something_with_no_members_offers_nothing() {
    assert_eq!(complete_at("n = 1\nn.|").map(|c| c.items), None);
}

#[test]
fn a_take_offers_the_members_of_the_base_type_like_a_dot() {
    let record = "p = {x: 1, f: program(a) do a done}\n";
    assert_eq!(labels(&format!("{record}p::|")), ["x", "f"]);
    assert_eq!(
        labels(&format!("{record}p::|")),
        labels(&format!("{record}p.|"))
    );
    assert_eq!(
        labels("w = {pos: {x: 1, y: 2}, n: 0}\nw.pos::|"),
        ["x", "y"]
    );
    assert_eq!(
        labels("t = {heading: 90, height: 2, pen: true}\nt::he|"),
        ["heading", "height"]
    );
}

#[test]
fn completion_after_the_dot_of_a_dot_call_offers_the_receivers_fields() {
    let marked = "ball = {x: 1, moved: program(self) do self.x done}\nball.|mo()";
    assert_eq!(labels(marked), ["x", "moved"]);
}

#[test]
fn completion_after_the_dot_of_a_computed_receiver_offers_its_fields() {
    let marked = "make = program() do {x: 1, f: program(s) do 0 done} done\nmake().|";
    assert_eq!(labels(marked), ["x", "f"]);
}

#[test]
fn a_dot_calls_hidden_receiver_binder_is_not_in_scope() {
    let marked = "make = program() do {f: program(s) do 0 done} done\nmake().f(|)";
    let names = own_names(marked);
    assert!(!names.iter().any(|name| name.contains('@')), "{names:?}");
}

#[test]
fn a_field_survives_junk_after_the_dot() {
    let marked = "p = {x: 1, y: 2}\nforward(p.|\nback(3";
    assert_eq!(labels(marked), ["x", "y"]);
}

#[test]
fn a_binding_value_offers_scope_prelude_builtins_and_tags() {
    let marked = "size = 40\nname = \"goat\"\nc = |";
    let found = labels(marked);
    let at = |l: &str| {
        found
            .iter()
            .position(|x| x == l)
            .unwrap_or_else(|| panic!("{l}"))
    };
    assert!(at("name") < at("size"), "latest first");
    assert!(at("size") < at("forward"), "the program's names first");
    for label in [
        "forward", "print", "sort", "Tick", "Empty", "if", "match", "program",
    ] {
        at(label);
    }
    assert!(at("forward") < at("Tick") && at("Tick") < at("if"));
    assert_eq!(item(marked, "size").detail, "Number");
    assert_eq!(item(marked, "size").kind, ItemKind::Variable);
    assert_eq!(item(marked, "forward").kind, ItemKind::Function);
    assert_eq!(item(marked, "forward").detail, "(Number) -> Unit");
    assert_eq!(item(marked, "item").detail, "(xs, n)");
    assert_eq!(item(marked, "Tick").kind, ItemKind::Tag);
    assert_eq!(item(marked, "if").kind, ItemKind::Keyword);
    assert!(
        !found
            .iter()
            .any(|l| l == "then" || l == "done" || l == "tag")
    );
}

#[test]
fn a_binding_value_leaves_out_the_name_being_defined_and_later_names() {
    let found = labels("a = 1\nb = |\nlater = 2");
    assert!(found.contains(&"a".to_string()));
    assert!(!found.contains(&"b".to_string()));
    assert!(!found.contains(&"later".to_string()));
}

const WINDOW: &str = "init = program() do 0 done;\n\
    update = program(s, e) do s done;\n\
    draw = program(s) do [] done;\n";

#[test]
fn a_window_program_is_not_offered_the_commands_it_is_refused() {
    for marked in [
        format!("{WINDOW}fo|"),
        format!("fo|;\n{WINDOW}"),
        format!("{WINDOW}go = program() do\n  fo|\ndone;"),
    ] {
        assert_eq!(labels(&marked), ["for"], "{marked:?}");
    }
    let all = labels(&format!("{WINDOW}x = |"));
    for command in ["forward", "back", "left", "right"] {
        assert!(!all.contains(&command.to_string()), "{command}");
    }
    assert!(all.contains(&"print".to_string()));
}

#[test]
fn a_window_programs_own_function_of_a_commands_name_is_offered() {
    let marked = format!("forward = program(steps) do steps done;\n{WINDOW}forw|");
    assert_eq!(item(&marked, "forward").detail, "(steps)");
}

#[test]
fn a_program_that_is_not_yet_a_window_program_is_offered_the_commands() {
    for bound in [
        "init = program() do 0 done;\nupdate = program(s, e) do s done;\n",
        "init = 0;\nupdate = 0;\ndraw = 0;\ndraw = 1;\n",
    ] {
        assert_eq!(labels(&format!("{bound}forw|")), ["forward"], "{bound:?}");
    }
}

#[test]
fn declared_tags_are_offered_ahead_of_the_hosts() {
    let found = labels("tag Blob\ntag Shape = Circle(Number) | Dot\nx = |");
    let at = |l: &str| found.iter().position(|x| x == l).unwrap();
    assert!(at("Blob") < at("Empty") && at("Circle") < at("Tick"));
}

#[test]
fn the_librarys_internal_tags_are_offered_only_to_a_match_on_a_value_with_them() {
    for marked in [
        "x = |",
        "x = Dict|",
        "f = program(t) do\n  match t do\n    |\ndone",
        "f = program(t) do\n  match t do\n    Dict|\ndone",
    ] {
        let found = labels(marked);
        assert!(
            !found.iter().any(|l| l == "DictLeaf" || l == "DictNode"),
            "{marked:?}"
        );
    }
    assert!(labels("x = Val|").contains(&"ValNumber".to_string()));
    for marked in [
        "d = dict()\nmatch d.tree do\n  |",
        "d = dict()\nmatch d.tree do\n  Dict|",
    ] {
        let found = labels(marked);
        assert!(found.contains(&"DictLeaf".to_string()), "{marked:?}");
        assert!(found.contains(&"DictNode".to_string()), "{marked:?}");
    }
}

#[test]
fn a_programs_own_tag_of_an_internal_name_is_offered() {
    let found = labels("tag Own = DictLeaf | DictNode\nx = Dict|");
    assert_eq!(found, ["dict_by", "dict", "DictLeaf", "DictNode"]);
}

#[test]
fn a_prefix_narrows_the_list_and_a_complete_word_is_not_offered_again() {
    let found = labels("size = 4\nx = si|");
    assert_eq!(found[0], "size");
    assert!(found.iter().all(|l| l.to_lowercase().starts_with("si")));
    assert!(!labels("size = 4\nx = size|").contains(&"size".to_string()));
}

#[test]
fn a_match_arm_offers_the_scrutinees_tags() {
    let marked = "tag Shape = Circle(Number) | Square(Number) | Dot\ns = Dot\nmatch s do\n  |";
    let found = complete_at(marked).unwrap();
    let tags: Vec<_> = found
        .items
        .iter()
        .filter(|i| i.kind == ItemKind::Tag)
        .map(|i| i.label.as_str())
        .collect();
    assert_eq!(tags, ["Circle", "Square", "Dot"]);
    assert_eq!(item(marked, "Circle").detail, "Number");
    assert_eq!(item(marked, "Dot").detail, "");
    assert!(!tags.contains(&"Tick"), "host tags are not this value's");
}

#[test]
fn a_match_over_a_list_group_offers_its_tags_and_not_another_groups() {
    let marked = "tag Pile = Nil | Cons(_, Pile)\np = Nil\nmatch p do\n  |";
    let found = complete_at(marked).unwrap();
    let tags: Vec<_> = found
        .items
        .iter()
        .filter(|i| i.kind == ItemKind::Tag)
        .map(|i| i.label.as_str())
        .collect();
    assert_eq!(tags, ["Nil", "Cons"]);
    assert_eq!(item(marked, "Cons").detail, "{0: a, 1: Pile(a)}");
}

#[test]
fn a_match_over_a_list_offers_the_preludes_list_tags() {
    let marked = "xs = [1, 2]\nmatch xs do\n  |";
    let tags: Vec<_> = complete_at(marked)
        .unwrap()
        .items
        .iter()
        .filter(|i| i.kind == ItemKind::Tag)
        .map(|i| i.label.clone())
        .collect();
    assert_eq!(tags, ["Empty", "Link"]);
}

#[test]
fn a_match_arm_leaves_out_the_tags_already_matched() {
    let marked = "tag Shape = Circle(Number) | Square(Number) | Dot\ns = Dot\n\
        match s do\n  Circle(r) then 1\n  |";
    let found = labels(marked);
    assert!(!found.contains(&"Circle".to_string()));
    assert!(found.contains(&"Square".to_string()) && found.contains(&"Dot".to_string()));
}

#[test]
fn a_match_arm_filters_a_half_typed_tag() {
    let marked = "tag Shape = Circle(Number) | Square(Number) | Dot\ns = Dot\nmatch s do\n  Sq|";
    let found = complete_at(marked).unwrap();
    assert_eq!(
        found
            .items
            .iter()
            .map(|i| i.label.as_str())
            .collect::<Vec<_>>(),
        ["Square"]
    );
    assert_eq!(found.from, marked.len() - 3);
}

#[test]
fn a_match_arm_on_a_parameter_offers_the_rest_of_the_group_an_arm_names() {
    let marked =
        "tag T = A | B(String)\nf = program(t) do\n  match t do\n    A then 1\n    |\ndone";
    let found = complete_at(marked).unwrap();
    let tags: Vec<_> = found
        .items
        .iter()
        .filter(|i| i.kind == ItemKind::Tag)
        .map(|i| (i.label.as_str(), i.detail.as_str()))
        .collect();
    assert_eq!(tags, [("B", "String")]);
}

#[test]
fn a_match_arm_on_a_parameter_with_open_tags_offers_every_tag() {
    let marked = "f = program(s) do\n  match s do\n    Tick(r) then 1\n    |\ndone";
    let found = labels(marked);
    assert!(found.contains(&"KeyDown".to_string()) && !found.contains(&"Tick".to_string()));
}

#[test]
fn a_match_arm_after_a_list_scrutinee_offers_the_list_tags() {
    let marked = "xs = [1, 2]\nmatch xs do\n  |";
    let tags = labels(marked);
    assert!(tags.contains(&"Empty".to_string()) && tags.contains(&"Link".to_string()));
}

#[test]
fn nothing_completes_where_a_name_is_introduced_or_in_text() {
    for marked in [
        "# fo|",
        "x = \"fo|",
        "x = 12|",
        "f = program(a, |",
        "for |",
        "tag |",
    ] {
        assert_eq!(complete_at(marked), None, "{marked:?}");
    }
}

#[test]
fn a_construct_waiting_for_a_keyword_offers_it() {
    assert_eq!(labels("if x |"), ["then", "done"]);
    assert_eq!(labels("if x th|"), ["then"]);
}

#[test]
fn completing_never_panics_on_any_prefix_of_a_program() {
    let source = "tag Shape = Circle(Number) | Dot\n\
        area = program(s) do\n  match s do\n    Circle(r) then r * r\n    Dot then 0\n  done\ndone\n\
        p = {x: 1, y: [1, 2]}\nfor i from 1 to 3 do\n  area(Circle(i)) + p.x\ndone\n";
    for end in (0..=source.len())
        .filter(|&i| source.is_char_boundary(i))
        .step_by(3)
    {
        let _ = complete(PRELUDE, lowered(), &source[..end], end);
    }
    let _ = complete(PRELUDE, lowered(), "é = 1\né.", 7);
}

#[test]
fn a_question_mark_in_the_buffer_leaves_completion_working() {
    for source in [
        "f = program(o) do p = {x: 1}; o?; p.|",
        "f = program(o) do p = {x: 1}; q = o?; p.|",
        "f = program(o) do p = {x: 1}; q = o?; p.|; p.x done;",
        "f = program(o) do p = {x: 1}; o? + p.|; 2 done;",
        "f = program() do p = Some({x: 1})?; p.|; Some(1) done;",
    ] {
        assert_eq!(labels(source)[0], "x", "{source}");
    }
}

const RECORD: &str = "p = {x: 1, y: 2};\n";

fn assert_offers_the_fields(sites: &[&str]) {
    let returned = "make = program() do {x: 1, y: 2} done;\np = make();\n";
    for record in [RECORD, returned] {
        for site in sites {
            let marked = format!("{record}{site}");
            assert_eq!(
                complete_at(&marked).map(|c| c.items.into_iter().map(|i| i.label).collect()),
                Some(vec!["x".to_string(), "y".to_string()]),
                "{marked:?}"
            );
        }
    }
}

#[test]
fn a_field_completes_before_a_semicolon() {
    assert_offers_the_fields(&[
        "p.|;",
        "p. |;",
        "f = program() do p.|; forward(1) done; f();",
        "q = p.|;\nforward(1);",
    ]);
}

#[test]
fn a_field_completes_wherever_a_value_goes() {
    assert_offers_the_fields(&[
        "q = [p.|",
        "q = [p.|]",
        "q = [p.|, 2]",
        "q = [1, p.|]",
        "add = program(a, b) do a + b done;\nadd(p.|, 2);",
        "forward(p.|);",
        "q = 1 + p.| * 2",
        "q = -p.|",
        "q = not (p.| == 1)",
        "if p.| > 0 then forward(1) done;",
        "match p.| do 1 then 2 else 3 done",
        "q = {a: p.|, b: 2}",
        "repeat p.| times do forward(1) done",
        "for i from p.| to 3 do done",
    ]);
}

#[test]
fn a_loop_variable_completes_in_a_body_that_is_a_unit() {
    assert_offers_the_fields(&[
        "for v in [p] do v.| done",
        "for v in [p] do\n  v.|\ndone",
        "for v in [p] do v.|; done",
        "for v in [p] do v.x; v.| done",
        "repeat 2 times do p.| done",
        "for v in [p] do for w in [v] do w.| done done",
        "xs = [p];\nfor v in xs do forward(v.x); v.| done",
    ]);
}

#[test]
fn a_half_typed_dot_call_and_a_take_complete_before_a_semicolon() {
    let record = "p = {x: 1, moved: program(self) do self.x done};\n";
    assert_eq!(labels(&format!("{record}p.mo|();")), ["moved"]);
    assert_eq!(labels(&format!("{record}p.|moved();")), ["x", "moved"]);
    let record = "m = {twice: program(n) do n * 2 done};\n";
    assert_eq!(labels(&format!("{record}m::|;")), ["twice"]);
}

#[test]
fn a_field_that_is_a_condition_completes_before_then() {
    assert_eq!(
        labels("b = {on: true};\nif b.| then forward(1) done;"),
        ["on"]
    );
}

#[test]
fn a_field_completes_after_an_access_with_no_name() {
    assert_offers_the_fields(&["q = p.;\np.|", "q = p::;\np.|", "forward(p.);\np.|"]);
}

#[test]
fn a_field_of_a_chain_completes_before_a_semicolon() {
    let marked = "w = {pos: {x: 1, y: 2}};\nw.pos.|;";
    assert_eq!(labels(marked), ["x", "y"]);
    assert_eq!(
        labels("w = {pos: {x: 1, y: 2}};\nq = [w.pos.|]"),
        ["x", "y"]
    );
}

#[test]
fn a_field_completes_after_a_statement_with_no_semicolon() {
    assert_offers_the_fields(&[
        "print(1)\np.|",
        "p.|\nforward(2)",
        "print(1)\np.|;",
        "print(1)\np.|\nforward(2)",
        "print(1)\nforward(2)\np.|",
        "f = program() do\n  print(1)\n  p.|\ndone",
    ]);
    let marked = "p = {heading: 1};\nprint(1)\np.he|";
    let found = complete_at(marked).unwrap();
    assert_eq!(found.from, marked.len() - 3);
}

#[test]
fn a_parameter_offers_the_fields_its_body_uses() {
    assert_eq!(labels("f = program(v) do forward(v.x); v.| done;"), ["x"]);
    assert_eq!(labels("for v in [] do v.x; v.| done"), ["x"]);
}

#[test]
fn text_comments_numbers_and_values_without_fields_offer_no_fields() {
    for site in [
        "print(\"at p.|\");",
        "print(\"at {p.|}\")",
        "print(\"at |{p.x}\")",
        "print(\"at {|p.x}\")",
        "print(\"at {p|.x}\")",
        "print(\"at {p.x|}\")",
        "print(\"at {p.x}|\")",
        "q = [\"{p.|}\"]",
        "for v in [p] do print(\"{v.|}\") done",
        "# p.|;",
        "q = 1.|;",
        "n = 3;\nn.|;",
        "n = 3\nprint(1)\nn.|",
        "for v in [1] do v.| done",
    ] {
        let marked = format!("{RECORD}{site}");
        assert_eq!(complete_at(&marked).map(|c| c.items), None, "{marked:?}");
    }
}

#[test]
fn completing_never_panics_on_any_prefix_of_a_program_with_fields() {
    let source = "p = {x: 1, y: [1, 2]}\nprint(1)\np.x;\nq = [p.x, -p.x + 2];\n\
        for v in [p] do v.y::x; done\nprint(\"é {p.x}\")\nif p.x.z(1) then 1 done # p.\n";
    for end in (0..=source.len()).filter(|&i| source.is_char_boundary(i)) {
        let _ = complete(PRELUDE, lowered(), &source[..end], end);
        let _ = complete(PRELUDE, lowered(), source, end);
    }
}

/// A window program whose names are bound past a line that takes a list apart.
const APART: &str = "xs = [3]\n[k] = xs\ninit = {x: k};\n\
    update = program(m, e) do m done;\ndraw = program(model) do [] done;\n";

#[test]
fn a_window_program_past_a_list_destructuring_is_analyzed_as_one() {
    assert_eq!(labels(&format!("{APART}fo|")), ["for"]);
    let inside = "xs = [3]\n[k] = xs\ninit = {x: k};\n\
        update = program(model, e) do model done;\ndraw = program(model) do init.| done;\n";
    assert_eq!(labels(inside), ["x"]);
    let own = own(&format!("{APART}q = k|"));
    let names: Vec<&str> = own.iter().map(|(name, _)| name.as_str()).collect();
    assert_eq!(names, ["draw", "update", "init", "k", "xs"]);
    assert_eq!(
        own[2..4],
        [pair("init", "{x: Number}"), pair("k", "Number")]
    );
}

#[test]
fn a_mistake_in_a_function_past_a_list_destructuring_leaves_the_rest_typed() {
    let marked = "xs = [3]\n[k] = xs\ninit = {x: k};\n\
        update = program(m, e) do join_text(m.x, 1) done;\ndraw = program(m) do [] done;\nq = k|";
    let (analysis, source, _) = analyze(marked);
    let at = source.rfind('k').unwrap();
    let found = analysis.type_of_span(at..at + 1);
    assert_eq!(analysis.show(&found.unwrap()), "Number");
}

/// The fields a completion offers, each with its type.
fn fields(marked: &str) -> Vec<(String, String)> {
    complete_at(marked)
        .map_or_else(Vec::new, |found| found.items)
        .into_iter()
        .map(|i| (i.label, i.detail))
        .collect()
}

const INIT: &str = "init = {x: 1, name: \"a\"};\n";
const UPDATE: &str = "update = program(m, e) do {...m, x: m.x + 1} done;\n";
const DRAW: &str = "draw = program(m) do [] done;\n";

fn model_fields() -> [(String, String); 2] {
    [pair("x", "Number"), pair("name", "String")]
}

#[test]
fn draw_is_offered_the_model_the_contract_gives_it() {
    for draw in [
        "draw = program(m) do m.| done;",
        "draw = program(m) do [circle(m.|)] done;",
        "draw = program(m) do y = m.x; m.| done;",
        "draw = program(world) do world.| done;",
        "draw = program(m) do f = program() do m.| done; [] done;",
    ] {
        let marked = format!("{INIT}{UPDATE}{draw}");
        assert_eq!(fields(&marked), model_fields(), "{draw}");
    }
    let inside = format!("{INIT}{UPDATE}draw = program(m) do init.| done;");
    assert_eq!(fields(&inside), model_fields());
}

#[test]
fn update_is_offered_the_model_the_contract_gives_it() {
    for update in [
        "update = program(m, e) do m.| done;",
        "update = program(m, e) do {...m, x: m.|} done;",
        "update = program(state, event) do {...state, x: state.|} done;",
        "update = program(m, e) do y = m.x; m.| done;",
    ] {
        let marked = format!("{INIT}{update}\n{DRAW}");
        assert_eq!(fields(&marked), model_fields(), "{update}");
    }
    let event = format!("{INIT}update = program(m, e) do e.| done;\n{DRAW}");
    assert!(fields(&event).is_empty());
}

#[test]
fn the_model_is_known_when_init_comes_last() {
    for marked in [
        format!("{UPDATE}draw = program(m) do m.| done;\n{INIT}"),
        format!("update = program(m, e) do m.| done;\n{DRAW}{INIT}"),
    ] {
        assert_eq!(fields(&marked), model_fields(), "{marked}");
    }
}

#[test]
fn a_half_typed_window_program_still_offers_the_model() {
    for marked in [
        format!("{INIT}{UPDATE}draw = program(m) do m.|"),
        format!("{INIT}{UPDATE}draw = program(m) do [circle(m.|"),
        format!("{INIT}{UPDATE}draw = program(m) do m.na|"),
        format!("{INIT}{DRAW}update = program(m, e) do {{...m, x: m.|"),
        format!("{INIT}update = program(m, e) do {{...m, x: m.| done;\n{DRAW}"),
        format!("{INIT}update = program(m, e) do\n    m.|\ndone;\n{DRAW}"),
    ] {
        let found = fields(&marked);
        assert!(
            found.contains(&pair("name", "String")),
            "{marked}: {found:?}"
        );
    }
}

#[test]
fn a_field_of_the_model_is_offered_its_own_fields() {
    let init = "init = {ball: {at: {x: 1}, color: \"red\"}};\n";
    let update = "update = program(m, e) do m done;\n";
    let ball = format!("{init}{update}draw = program(m) do m.ball.| done;");
    assert_eq!(
        fields(&ball),
        [pair("at", "{x: Number}"), pair("color", "String")]
    );
    let at = format!("{init}{update}draw = program(m) do m.ball.at.| done;");
    assert_eq!(fields(&at), [pair("x", "Number")]);
}

#[test]
fn a_model_holding_a_method_and_a_list_offers_both() {
    let init = "init = {items: [1], twice: program(self, n) do n * 2 done};\n";
    let marked = format!("{init}update = program(m, e) do m done;\ndraw = program(m) do m.| done;");
    let found = labels(&marked);
    assert_eq!(found, ["items", "twice"]);
    assert_eq!(item(&marked, "items").detail, "List(Number)");
}

#[test]
fn a_mistake_elsewhere_leaves_the_model_offered() {
    for mistake in [
        "bad = join_text(\"a\", 1);\n",
        "bad = program() do 1 + \"a\" done;\n",
    ] {
        let marked = format!("{mistake}{INIT}{UPDATE}draw = program(m) do m.| done;");
        assert_eq!(fields(&marked), model_fields(), "{mistake}");
    }
    let marked = format!("{INIT}update = program(m, e) do 1 done;\ndraw = program(m) do m.| done;");
    assert_eq!(fields(&marked), model_fields());
}

#[test]
fn without_all_three_a_parameter_has_only_what_its_body_uses() {
    for marked in [
        format!("{INIT}draw = program(m) do y = m.x; m.| done;"),
        format!("{UPDATE}draw = program(m) do y = m.x; m.| done;"),
        format!("{INIT}update = program(m, e) do y = m.x; m.| done;"),
        format!("{INIT}{UPDATE}{DRAW}other = program(m) do y = m.x; m.| done;"),
    ] {
        let found = labels(&marked);
        assert_eq!(found, ["x"], "{marked}");
    }
}

#[test]
fn a_model_of_no_known_shape_leaves_the_parameter_its_own_fields() {
    let marked = format!("init = 1;\n{UPDATE}draw = program(m) do y = m.x; m.| done;");
    assert_eq!(labels(&marked), ["x"]);
}

#[test]
fn a_preludes_helpers_are_not_offered() {
    for marked in ["x = |", "x = dict_|", "x = sort_|", "x = key_|"] {
        let found = labels(marked);
        for helper in ["dict_rotate_left", "sort_onto", "queue_put", "key_of"] {
            assert!(!found.iter().any(|l| l == helper), "{helper} at {marked:?}");
        }
    }
    let found = labels("x = |");
    for public in ["sort", "dict_by", "print", "forward"] {
        assert!(found.iter().any(|l| l == public), "{public}");
    }
}

#[test]
fn a_programs_own_name_of_a_helper_is_offered() {
    let found = item("sort_onto = program(a) do a done\nx = sort_|", "sort_onto");
    assert_eq!(found.detail, "(a)");
    assert_eq!(
        labels("f = program(dict_size) do dict_| done"),
        ["dict_size", "dict_by"]
    );
}
