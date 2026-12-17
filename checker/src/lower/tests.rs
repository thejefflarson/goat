use super::*;

fn lower(source: &str) -> Result<Lowered, Vec<GoatError>> {
    lower_with_prelude("tag List = Empty | Link(_, List)", source)
}

fn string_value(source: &str) -> Result<String, String> {
    let lowered = lower(source).map_err(|e| e[0].message.clone())?;
    if let Some(e) = lowered.errors.first() {
        return Err(e.message.clone());
    }
    match &lowered.root.kind {
        ExprKind::Str(s) => Ok(s.clone()),
        other => panic!("expected a string, got {other:?}"),
    }
}

#[test]
fn decodes_escapes() {
    assert_eq!(string_value(r#""say \"hi\"""#).unwrap(), "say \"hi\"");
    assert_eq!(string_value(r#""line\nbreak""#).unwrap(), "line\nbreak");
    assert_eq!(string_value(r#""a\tb""#).unwrap(), "a\tb");
    assert_eq!(string_value(r#""\\""#).unwrap(), "\\");
}

#[test]
fn rejects_unknown_escape() {
    let err = string_value(r#""bad \q""#).unwrap_err();
    assert!(err.contains("unknown escape `\\q`"), "{err}");
}

fn lowered(source: &str) -> Lowered {
    let lowered = lower(source).expect("parses");
    assert!(lowered.errors.is_empty(), "{:?}", lowered.errors);
    lowered
}

fn tag_parts(e: &Expr) -> (&str, Option<&Expr>) {
    match &e.kind {
        ExprKind::Tag { name, payload, .. } => (name, payload.as_deref()),
        other => panic!("expected a tag, got {other:?}"),
    }
}

#[test]
fn nullary_tag_has_no_payload() {
    for src in ["Empty", "Empty()"] {
        let root = lowered(src).root;
        let (name, payload) = tag_parts(&root);
        assert_eq!(name, "Empty");
        assert!(payload.is_none());
    }
}

#[test]
fn single_argument_tag_carries_the_argument_as_its_payload() {
    let root = lowered("tag Ring(_) Ring(5)").root;
    let (name, payload) = tag_parts(&root);
    assert_eq!(name, "Ring");
    assert!(matches!(payload.unwrap().kind, ExprKind::Int(5)));
}

#[test]
fn multi_argument_tag_payload_is_a_positionally_labelled_record() {
    let root = lowered("x = 1 Link(x, Empty, 3)").root;
    let ExprKind::Let { rest, .. } = &root.kind else {
        panic!("expected a let");
    };
    let (name, payload) = tag_parts(rest.as_ref().unwrap());
    assert_eq!(name, "Link");
    let ExprKind::Record { fields } = &payload.unwrap().kind else {
        panic!("expected a record payload");
    };
    let labels: Vec<_> = fields.iter().map(|(l, _)| l.as_str()).collect();
    assert_eq!(labels, ["0", "1", "2"]);
    assert!(matches!(fields[0].1.kind, ExprKind::Var { .. }));
    assert!(matches!(fields[1].1.kind, ExprKind::Tag { .. }));
    assert!(matches!(fields[2].1.kind, ExprKind::Int(3)));
}

#[test]
fn match_lowers_arms_binders_and_else() {
    let root = lowered(
        "tag Pile = Two(_, _) | One(_) | Zero s = Zero match s do Two(a, b) then a One(r) then r Zero then 0 else 1 done",
    )
    .root;
    let ExprKind::Let { rest, .. } = &root.kind else {
        panic!("expected a let");
    };
    let ExprKind::Match {
        scrutinee,
        arms,
        else_branch,
    } = &rest.as_ref().unwrap().kind
    else {
        panic!("expected a match");
    };
    assert!(matches!(scrutinee.kind, ExprKind::Var { .. }));
    assert!(else_branch.is_some());
    assert_eq!(arms.len(), 3);

    let PatternPayload::Fields(fields) = &arms[0].pattern.payload else {
        panic!("two binders are positional fields");
    };
    let labelled: Vec<_> = fields
        .iter()
        .map(|(l, p)| (l.as_str(), p.name.as_str()))
        .collect();
    assert_eq!(labelled, [("0", "a"), ("1", "b")]);
    let ExprKind::Var { symbol, .. } = arms[0].body.kind else {
        panic!("arm body reads a binder");
    };
    assert_eq!(symbol, fields[0].1.symbol);

    assert!(matches!(&arms[1].pattern.payload, PatternPayload::Whole(p) if p.name == "r"));
    assert_eq!(arms[1].pattern.tag, "One");
    assert!(matches!(arms[2].pattern.payload, PatternPayload::None));
}

#[test]
fn match_without_else_has_no_catch_all() {
    let root = lowered("match Empty do Empty then 0 done").root;
    let ExprKind::Match { else_branch, .. } = &root.kind else {
        panic!("expected a match");
    };
    assert!(else_branch.is_none());
}

#[test]
fn pattern_binders_are_scoped_to_their_arm() {
    let lowered =
        lower("tag Shape = Ring(_) | Dot match Dot do Ring(r) then r Dot then r done").unwrap();
    assert_eq!(lowered.errors.len(), 1);
    assert!(lowered.errors[0].message.contains("unknown name `r`"));
}

fn link_parts(e: &Expr) -> (&Expr, &Expr) {
    let (name, payload) = tag_parts(e);
    assert_eq!(name, "Link");
    let ExprKind::Record { fields } = &payload.expect("Link has a payload").kind else {
        panic!("Link's payload is a record");
    };
    let labels: Vec<_> = fields.iter().map(|(l, _)| l.as_str()).collect();
    assert_eq!(labels, ["0", "1"]);
    (&fields[0].1, &fields[1].1)
}

#[test]
fn the_empty_list_is_the_empty_tag() {
    let root = lowered("[]").root;
    let (name, payload) = tag_parts(&root);
    assert_eq!(name, "Empty");
    assert!(payload.is_none());
}

#[test]
fn a_list_literal_nests_links_ending_in_empty() {
    let root = lowered("[1, 2, 3,]").root;
    let mut node = &root;
    for expected in [1, 2, 3] {
        let (item, tail) = link_parts(node);
        assert!(matches!(item.kind, ExprKind::Int(n) if n == expected));
        node = tail;
    }
    assert_eq!(tag_parts(node).0, "Empty");
}

#[test]
fn list_literals_nest_and_mix_expressions() {
    let root = lowered("x = 1 [[x], [], x + 1]").root;
    let ExprKind::Let { rest, .. } = &root.kind else {
        panic!("expected a let");
    };
    let (first, tail) = link_parts(rest.as_ref().unwrap());
    let (inner, inner_tail) = link_parts(first);
    assert!(matches!(inner.kind, ExprKind::Var { .. }));
    assert_eq!(tag_parts(inner_tail).0, "Empty");
    let (second, tail) = link_parts(tail);
    assert_eq!(tag_parts(second).0, "Empty");
    let (third, _) = link_parts(tail);
    assert!(matches!(third.kind, ExprKind::Bin { .. }));
}

#[test]
fn each_link_of_a_list_literal_spans_its_item() {
    let root = lowered("  [1, 22]").root;
    let (first, tail) = link_parts(&root);
    assert_eq!((root.span.start, root.span.end), (3, 4));
    assert_eq!((first.span.start, first.span.end), (3, 4));
    assert_eq!((tail.span.start, tail.span.end), (6, 8));
}

#[test]
fn an_overlong_list_literal_is_a_clean_error() {
    let items = vec!["1"; MAX_DEPTH + 1].join(", ");
    let lowered = lower(&format!("[{items}]")).unwrap();
    assert_eq!(lowered.errors.len(), 1);
    assert!(lowered.errors[0].message.contains("too many items"));
}

fn arm_tags(root: &Expr) -> Vec<&str> {
    let ExprKind::Match { arms, .. } = &root.kind else {
        panic!("expected a match");
    };
    arms.iter().map(|a| a.pattern.tag.as_str()).collect()
}

#[test]
fn the_standard_list_arms_are_a_match_on_empty_and_link() {
    let lowered = lowered("xs = [] match xs do [] then 0 [first, ...rest] then first + 1 done");
    assert!(lowered.errors.is_empty(), "{:?}", lowered.errors);
    let ExprKind::Let { rest, .. } = &lowered.root.kind else {
        panic!("expected a let");
    };
    let tree = rest.as_ref().unwrap();
    assert_eq!(arm_tags(tree), ["Empty", "Link"]);
    let ExprKind::Match {
        scrutinee, arms, ..
    } = &tree.kind
    else {
        unreachable!()
    };
    assert!(matches!(scrutinee.kind, ExprKind::Var { .. }));
    assert!(matches!(arms[0].pattern.payload, PatternPayload::None));
    let PatternPayload::Fields(fields) = &arms[1].pattern.payload else {
        panic!("Link binds its head and tail");
    };
    assert_eq!(fields.len(), 2);
}

#[test]
fn a_fixed_length_pattern_checks_for_the_end_of_the_list() {
    let lowered = lowered("match [] do [a, b] then a done");
    assert!(lowered.errors.is_empty(), "{:?}", lowered.errors);
    let mut node = &lowered.root;
    for _ in 0..2 {
        assert_eq!(arm_tags(node), ["Link"]);
        let ExprKind::Match { arms, .. } = &node.kind else {
            unreachable!()
        };
        node = &arms[0].body;
    }
    assert_eq!(arm_tags(node), ["Empty"]);
}

#[test]
fn a_shadowed_list_arm_is_an_error_and_is_still_checked() {
    let lowered = lower("match [] do [] then 0 [] then zzz done").unwrap();
    let messages: Vec<_> = lowered.errors.iter().map(|e| e.message.as_str()).collect();
    assert_eq!(messages.len(), 2, "{messages:?}");
    assert!(messages[0].contains("never matches"), "{messages:?}");
    assert!(messages[1].contains("unknown name `zzz`"), "{messages:?}");
}

#[test]
fn an_arm_body_lowered_at_several_leaves_reports_its_mistakes_once() {
    let src = "match [] do [a, b] then 0 [a, ...r] then zzz [] then 1 done";
    let lowered = lower(src).unwrap();
    let unknown: Vec<_> = lowered
        .errors
        .iter()
        .filter(|e| e.message.contains("zzz"))
        .collect();
    assert_eq!(unknown.len(), 1, "{:?}", lowered.errors);
}

#[test]
fn mixing_list_and_tag_patterns_is_an_error() {
    let lowered = lower("match [] do [] then 0 Link(a, b) then 1 done").unwrap();
    assert_eq!(lowered.errors.len(), 1);
    assert!(lowered.errors[0].message.contains("can't mix"));
}

#[test]
fn duplicate_list_pattern_names_are_errors() {
    for src in [
        "match [] do [a, a] then a done",
        "match [] do [a, ...a] then a done",
        "[a, a] = [1, 2] a",
    ] {
        let lowered = lower(src).unwrap();
        assert!(
            lowered
                .errors
                .iter()
                .any(|e| e.message.contains("duplicate binding `a`")),
            "{src}: {:?}",
            lowered.errors
        );
    }
}

#[test]
fn list_pattern_names_are_scoped_to_their_arm() {
    let lowered = lower("match [] do [a] then 0 [] then a done").unwrap();
    assert!(
        lowered
            .errors
            .iter()
            .any(|e| e.message.contains("unknown name `a`")),
        "{:?}",
        lowered.errors
    );
}

#[test]
fn a_destructured_list_binds_its_names_for_the_rest() {
    let lowered = lower("[a, ...r] = [1, 2] a + 1").unwrap();
    assert!(lowered.errors.is_empty(), "{:?}", lowered.errors);
}

#[test]
fn duplicate_pattern_binder_is_an_error() {
    let lowered = lower("tag Pair(_) match Empty do Pair(a, a) then a done").unwrap();
    assert_eq!(lowered.errors.len(), 1);
    assert!(lowered.errors[0].message.contains("duplicate binding `a`"));
}
