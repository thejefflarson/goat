//! A board refuses a `foreign` function it does not provide, by name, at each
//! place the program names it.

use goat_checker::board::BoardFunction;
use goat_checker::hir::walk::for_each_node;
use goat_checker::hir::{Boundary, ExprKind};
use goat_testkit::interface::{HostInterface, HostKind};
use std::collections::HashSet;

fn board() -> HostInterface {
    HostInterface::of(HostKind::Board).providing(vec![BoardFunction {
        module: "timer".to_string(),
        name: "delay".to_string(),
        params: vec![Boundary::Int],
        ret: Boundary::Unit,
    }])
}

fn errors(source: &str) -> Vec<(usize, String, String)> {
    let Err(errors) = board().check(source) else {
        return Vec::new();
    };
    errors
        .into_iter()
        .map(|e| {
            let named = source[e.span.start..e.span.end].to_string();
            (e.span.start, named, e.message)
        })
        .collect()
}

fn refused(source: &str, at: &[&str]) {
    let found = errors(source);
    let named: Vec<&str> = found.iter().map(|(_, named, _)| named.as_str()).collect();
    assert_eq!(named, at, "{source}");
}

#[test]
fn a_call_is_refused_on_its_name() {
    assert_eq!(
        errors("forward(10)"),
        [(
            0,
            "forward".to_string(),
            "this board has no `forward`".to_string()
        )]
    );
}

#[test]
fn a_function_the_board_provides_is_accepted() {
    refused(
        "wait = foreign \"timer\" \"delay\" (Int) -> Unit\nwait(1)",
        &[],
    );
}

#[test]
fn printing_and_the_compilers_own_functions_are_accepted() {
    refused("print(\"hi\");\nprint(sqrt(2));\nprint(1)", &[]);
}

#[test]
fn a_programs_own_declaration_is_refused_only_where_it_is_named() {
    let declared = "beep = foreign \"synth\" \"beep\" () -> Unit\n";
    refused(&format!("{declared}print(1)"), &[]);
    refused(declared, &[]);
    refused(&format!("{declared}beep()"), &["beep"]);
}

#[test]
fn the_wrong_signature_says_what_the_board_has() {
    let found = errors("delay = foreign \"timer\" \"delay\" (Number) -> Unit\ndelay(1)");
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].2, "this board's `delay` is `(Int) -> Unit`");
}

#[test]
fn every_way_of_naming_one_is_refused() {
    refused("f = forward\nf(1)", &["forward"]);
    refused("turns = {go: forward}\ngo = turns.go\ngo(1)", &["forward"]);
    refused(
        "each = program(f) do f(1) done\neach(forward)",
        &["forward"],
    );
    refused(
        "unused = program() do forward(1) done\nprint(1)",
        &["forward"],
    );
    refused("if false then forward(1) done", &["forward"]);
}

#[test]
fn a_declaration_that_ends_an_inner_block_hands_the_function_on() {
    let source = "make = program() do y = foreign \"synth\" \"y\" () -> Unit done\nmake()()";
    let found = errors(source);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].2, "this board has no `y`");
}

#[test]
fn every_use_is_reported_in_source_order_whatever_the_order_of_statements() {
    let a = "turn = program() do right(90) done\nmove = program() do forward(1) done\n";
    let b = "move = program() do forward(1) done\nturn = program() do right(90) done\n";
    refused(a, &["right", "forward"]);
    refused(b, &["forward", "right"]);
    refused("forward(1);\nforward(2)", &["forward", "forward"]);
}

#[test]
fn a_program_already_refused_keeps_its_errors() {
    let found = errors("forward(true)");
    assert!(!found.is_empty());
    assert!(
        found.iter().all(|e| !e.2.contains("this board")),
        "{found:?}"
    );
}

#[test]
fn the_board_vocabulary_alone_refuses_nothing() {
    assert!(
        HostInterface::of(HostKind::Board)
            .check("forward(1)")
            .is_ok()
    );
}

#[test]
fn the_board_prelude_names_no_hardware_of_its_own() {
    let interface = HostInterface::of(HostKind::Board);
    let lowered =
        goat_checker::lower::lower_with_vocab(interface.prelude(), interface.vocab(), "").unwrap();
    let mut hardware = HashSet::new();
    let mut named = Vec::new();
    for_each_node(&lowered.root, &mut |e| match &e.kind {
        ExprKind::Let { symbol, value, .. } => {
            if let ExprKind::Foreign { module, .. } = &value.kind
                && !goat_abi::is_intrinsic_module(module)
            {
                hardware.insert(*symbol);
            }
        }
        ExprKind::Var { symbol, name } if hardware.contains(symbol) => named.push(name.clone()),
        _ => {}
    });
    assert!(!hardware.is_empty());
    assert_eq!(named, Vec::<String>::new());
}
