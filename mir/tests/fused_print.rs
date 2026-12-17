//! `print` writes through a fused per-type writer, not the `Value` tree that
//! `describe` builds. The prelude's `write_value` is the definition, so the two
//! must print the same text for every value.

use goat_mir::interp::{Piece, run};
use goat_mir::{Program, mono, mono_unfused, verify};
use goat_testkit::turtle::check;

const DECLARATIONS: &str = "tag Shot = Miss | Hit(Int, String)\n\
                            tag Pile = Nil | Cons(_, Pile)\n\
                            pile = program(n, acc) do \
                              if n < 1 then acc else pile(n - 1, Cons(n, acc)) done \
                            done\n";

const CORPUS: [&str; 22] = [
    "1",
    "2.5",
    "\"hi\"",
    "true",
    "nothing()",
    "[]",
    "[[1], [2, 3]]",
    "[\"a\", \"b\"]",
    "[1.5, 2]",
    "{b: 1, a: \"x\"}",
    "{r: {z: [1.5], y: Miss}}",
    "{u: nothing(), n: [[]], s: \"q\"}",
    "Hit(1, \"s\")",
    "Miss",
    "[Miss, Hit(0, \"\")]",
    "{shots: [Hit(1, \"a\"), Miss], over: false}",
    "program(x) do x done",
    "{f: program(x) do x done}",
    "[program(x) do x done]",
    "pile(5, Nil)",
    "{p: pile(3, Nil), q: [pile(2, Nil)]}",
    "[[Hit(1, \"x\")], []]",
];

fn lowered(source: &str, fused: bool) -> Program {
    let checked = check(source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
    let program = if fused {
        mono(&checked)
    } else {
        mono_unfused(&checked)
    }
    .unwrap_or_else(|e| panic!("{source}: {e:?}"));
    assert_eq!(verify(&program), Ok(()), "{source}");
    program
}

/// The printed lines with adjacent text joined, since the two paths write the
/// same text in differently sized pieces.
fn printed(program: &Program, source: &str) -> Vec<Vec<Piece>> {
    let outcome = run(program).unwrap_or_else(|e| panic!("{source}: {e:?}"));
    assert_eq!(outcome.live_allocations, 0, "{source}");
    outcome
        .printed
        .into_iter()
        .map(|line| {
            let mut joined: Vec<Piece> = Vec::new();
            for piece in line {
                match (joined.last_mut(), piece) {
                    (Some(Piece::Text(text)), Piece::Text(more)) => text.extend(more),
                    (_, piece) => joined.push(piece),
                }
            }
            joined
        })
        .collect()
}

#[test]
fn the_fused_writer_prints_what_the_prelude_writes() {
    for value in CORPUS {
        let source = format!("{DECLARATIONS}print({value})");
        let (fused, unfused) = (lowered(&source, true), lowered(&source, false));
        let text = printed(&fused, &source);
        assert!(!text.is_empty(), "{value} printed nothing");
        assert_eq!(text, printed(&unfused, &source), "{value}");
    }
}

#[test]
fn a_final_value_prints_what_the_prelude_writes() {
    for value in CORPUS.iter().filter(|v| **v != "nothing()") {
        let source = format!("{DECLARATIONS}{value}");
        let (fused, unfused) = (lowered(&source, true), lowered(&source, false));
        assert_eq!(
            printed(&fused, &source),
            printed(&unfused, &source),
            "{value}"
        );
    }
}

#[test]
fn fusing_leaves_out_the_value_tree() {
    let source = format!("{DECLARATIONS}print({{a: [1, 2], b: Miss}})");
    let fused = lowered(&source, true);
    let unfused = lowered(&source, false);
    assert!(
        fused.funcs.len() < unfused.funcs.len(),
        "{} functions fused, {} unfused",
        fused.funcs.len(),
        unfused.funcs.len()
    );
}

#[test]
fn a_nested_flag_that_is_not_a_literal_runs_the_prelude() {
    let source = format!("{DECLARATIONS}write_value(describe([\"a\"]), 1 < 0, []); end_line()");
    let (fused, unfused) = (lowered(&source, true), lowered(&source, false));
    assert_eq!(fused.funcs.len(), unfused.funcs.len());
    assert_eq!(printed(&fused, &source), printed(&unfused, &source));
}
