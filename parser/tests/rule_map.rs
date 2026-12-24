//! Every rule of `grammar/goat.peg` is classified against the core fragment of
//! `proofs/goat_ln.ott` (ADR 0030): each names the Ott productions the rule
//! takes part in, separated by `|` (or `e`/`fs` for a rule that dispatches
//! among them), or is listed as outside it. Adding a rule without classifying
//! it, or leaving a stale entry, fails here.

use goat_parser::peg::Grammar;
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

/// Rules the parsing theorems leave out: `?` is rewritten to `match` after
/// inference (ADR 0051).
const OUTSIDE_FRAGMENT: &[&str] = &["try_op"];

const RULES: &[(&str, &str)] = &[
    ("goat", "e"),
    ("tag_decl", "e_con"),
    ("tag_kw", "e_con"),
    ("group_name", "e_con"),
    ("tag_case", "e_con"),
    ("expr", "e"),
    ("sequel", "e_let"),
    ("_part", "e_letrec"),
    ("_statement", "e"),
    ("_more_math", "e_bin"),
    ("_operand", "e"),
    ("value", "e"),
    ("_infix", "e_bin"),
    ("and_op", "e_ite"),
    ("or_op", "e_ite"),
    ("not_op", "e_ite"),
    ("plus", "e_bin"),
    ("minus", "e_bin"),
    ("multiply", "e_bin"),
    ("floor_divide", "e_bin"),
    ("divide", "e_bin"),
    ("remainder", "e_bin"),
    ("equal", "e_bin"),
    ("not_equal", "e_bin"),
    ("lte", "e_bin"),
    ("lt", "e_bin"),
    ("gte", "e_bin"),
    ("gt", "e_bin"),
    ("_term", "e"),
    ("negation", "e_bin|e_num|e_dec"),
    ("_postfix", "e"),
    ("access", "e_proj"),
    ("take", "e_proj"),
    ("call", "e_app"),
    ("arguments", "e_app"),
    ("_primary", "e"),
    ("number", "e_num|e_dec"),
    ("string", "e_str"),
    ("boolean", "e"),
    ("true_lit", "e_true"),
    ("false_lit", "e_false"),
    ("name", "e_fvar"),
    ("record", "e_rec|e_spread"),
    ("_record_item", "fs_cons"),
    ("spread", "e_spread"),
    ("field", "fs_cons"),
    ("local", "e_let"),
    ("declaration", "e_let"),
    ("foreign_kw", "e_fvar"),
    ("foreign_decl", "e_fvar|e_unit"),
    ("foreign_name", "e_fvar"),
    ("fn_type", "e_fvar"),
    ("_type_expr", "e_con"),
    ("list_type", "e_con"),
    ("record_type", "e_con"),
    ("field_type", "e_con"),
    ("type_name", "e_con"),
    ("infer_type", "e_con"),
    ("destructure", "e_let|e_proj|e_restrict"),
    ("record_pattern", "e_let|e_proj"),
    ("list_pattern", "e_let|e_match"),
    ("rest_binding", "e_restrict"),
    ("function", "e_abs"),
    ("params", "e_abs"),
    ("_param", "e_abs"),
    ("conditional", "e_ite|e_unit"),
    ("_else_branch", "e_ite"),
    ("list", "e_con"),
    ("match_expr", "e_match|e_ite|e_bin|e_let"),
    ("arm", "e_match|e_ite|e_bin|e_let"),
    ("pattern", "e_match"),
    ("labels", "e_match"),
    ("literal_pattern", "e_bin"),
    ("repeat_loop", "e_let|e_letrec|e_abs|e_app|e_ite|e_bin"),
    ("count_loop", "e_let|e_letrec|e_abs|e_app|e_ite|e_bin"),
    ("each_loop", "e_let|e_letrec|e_abs|e_app|e_match|e_proj"),
    ("for_kw", "e_letrec"),
    ("from_kw", "e_letrec"),
    ("to_kw", "e_letrec"),
    ("in_kw", "e_letrec"),
];

/// The names `proofs/goat_ln.ott` gives the productions of `exp` and `fields`
/// (`e_abs`, `fs_cons`, ...), plus the two nonterminals.
fn ott_names() -> BTreeSet<String> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../proofs/goat_ln.ott");
    let ott = fs::read_to_string(path).expect("proofs/goat_ln.ott is readable");
    let mut names: BTreeSet<String> = ["e".to_string(), "fs".to_string()].into();
    let mut prefix = "";
    for line in ott.lines() {
        let line = line.trim_start();
        if line.starts_with("exp, e ::") {
            prefix = "e_";
        } else if line.starts_with("fields, fs ::") {
            prefix = "fs_";
        } else if line.contains("::=") {
            prefix = "";
        } else if line.starts_with('|') && !prefix.is_empty() {
            let mut parts = line.split("::").skip(1);
            if let (Some(flag), Some(name)) = (parts.next(), parts.next())
                && flag.trim().is_empty()
                && let Some(name) = name.split_whitespace().next()
            {
                names.insert(format!("{prefix}{name}"));
            }
        }
    }
    names
}

#[test]
fn every_grammar_rule_is_classified_and_no_entry_is_stale() {
    let grammar: BTreeSet<&str> = Grammar::goat()
        .rules
        .iter()
        .map(|rule| rule.name.as_str())
        .collect();
    let mapped: BTreeSet<&str> = RULES
        .iter()
        .map(|(name, _)| *name)
        .chain(OUTSIDE_FRAGMENT.iter().copied())
        .collect();
    assert_eq!(
        mapped.len(),
        RULES.len() + OUTSIDE_FRAGMENT.len(),
        "a rule is classified twice"
    );
    let unclassified: Vec<_> = grammar.difference(&mapped).collect();
    let stale: Vec<_> = mapped.difference(&grammar).collect();
    assert!(
        unclassified.is_empty(),
        "unclassified rules: {unclassified:?}"
    );
    assert!(
        stale.is_empty(),
        "classified but not in the grammar: {stale:?}"
    );
}

#[test]
fn core_rules_name_real_ott_productions() {
    let ott = ott_names();
    for (rule, productions) in RULES {
        for production in productions.split('|') {
            assert!(
                ott.contains(production),
                "`{rule}` maps to `{production}`, which goat_ln.ott lacks (has {ott:?})"
            );
        }
    }
}

#[test]
fn every_ott_production_is_reached_by_some_core_rule() {
    let reached: BTreeSet<&str> = RULES
        .iter()
        .flat_map(|(_, productions)| productions.split('|'))
        .collect();
    for production in ott_names() {
        // `e_tofloat` is inserted by elaboration, so no source text parses to
        // it. `e_unit` has no literal: it is the missing branch of an `if`
        // without an `else`, and `e_letrec` is the group a block's leading
        // function bindings form (ADR 0003). `e_fold` and `e_unfold` are
        // inserted by elaboration of recursive types, which have no surface
        // syntax (ADR 0037, iso-recursive types). `fs_meth` marks a
        // method field, which the differential reader writes from a record
        // literal's `self` function; the surface grammar has no mark for it.
        if !matches!(
            production.as_str(),
            "e" | "fs" | "fs_nil" | "fs_meth" | "e_tofloat" | "e_fold" | "e_unfold"
        ) {
            assert!(
                reached.contains(production.as_str()),
                "no rule takes part in `{production}`"
            );
        }
    }
}

/// `proofs/Syntax/Shape.v` lists the core rules that make nodes; it must agree
/// with this map, or the Coq claim covers a different fragment than the Rust
/// side tests.
#[test]
fn coq_core_rule_list_matches_the_map() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../proofs/Syntax/Shape.v");
    let coq = fs::read_to_string(path).expect("proofs/Syntax/Shape.v is readable");
    let start = coq
        .find("Definition core_rule")
        .expect("Syntax/Shape.v defines core_rule");
    let definition = &coq[start..];
    let definition = &definition[..definition.find("end.").expect("core_rule ends")];
    let in_coq: BTreeSet<&str> = definition
        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .filter_map(|word| word.strip_prefix("R_"))
        .collect();
    let in_map: BTreeSet<&str> = RULES
        .iter()
        .filter(|(name, _)| !name.starts_with('_'))
        .map(|(name, _)| *name)
        .collect();
    assert_eq!(in_coq, in_map);
}
