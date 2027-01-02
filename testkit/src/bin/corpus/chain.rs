//! List destructurings lowered as a chain, as calculus terms for `differential/chain_driver.ml`,
//! which builds the same term from the proofs' `chain_links`. Each program calls, in the value it
//! takes apart, a function written below, which is what makes lowering build the chain.
//!
//!     NAMES <TAB> REST <TAB> RESULT <TAB> GROUP <TAB> TERM <TAB> SOURCE
//!
//! `NAMES` leading names and a rest name when `REST` is 1; the program ends in the `RESULT`th of
//! the pattern's names, or in `0` when the pattern binds none.

use std::sync::Arc;

use goat_checker::Checked;
use goat_checker::export::Reader;
use goat_checker::hir::ExprKind;
use goat_checker::hir::walk::for_each_node;
use goat_checker::ty::Group;
use goat_testkit::turtle::{check_with_prelude, lower_with_prelude};

pub(crate) const PRELUDE: &str = "tag List = Empty | Link(_, List)\n";

const NAMES: [&str; 3] = ["a", "b", "c"];

/// The list the function returns has one item more than the most names, so that no sample is
/// rejected for a literal's length, which lowering cannot see through a call anyway.
const LIST: &str = "[1, 2, 3, 4]";

/// A pattern that always tests the list's tags, so that lowering attaches their group.
const TESTS_A_TAG: &str = "f = program(xs) do [] = xs\n0 done";

pub(crate) fn list_group() -> Arc<Group> {
    let lowered = lower_with_prelude(PRELUDE, TESTS_A_TAG).expect("a sample parses");
    let mut group = None;
    for_each_node(&lowered.root, &mut |e| {
        if let ExprKind::Match { arms, .. } = &e.kind {
            group = group.take().or_else(|| arms[0].pattern.group.clone());
        }
    });
    group.expect("a pattern matches on the list's tags")
}

fn line(group: &Arc<Group>, leading: usize, rest: bool, result: usize) -> String {
    let mut names = NAMES[..leading].to_vec();
    let mut pattern = names.join(", ");
    if rest {
        names.push("r");
        pattern.push_str(if leading == 0 { "...r" } else { ", ...r" });
    }
    let last = names.get(result).copied().unwrap_or("0");
    let source = format!("[{pattern}] = g()\ng = program() do {LIST} done\n{last}");
    let checked = check_with_prelude(PRELUDE, &source).expect("a sample checks");
    let (group, term) = terms(group, &checked);
    let source = source.replace('\n', "\\n");
    let rest = u8::from(rest);
    format!("{leading}\t{rest}\t{result}\t{group}\t{term}\t{source}")
}

/// The list group and the whole of `checked`, as calculus terms.
pub(crate) fn terms(group: &Arc<Group>, checked: &Checked) -> (String, String) {
    let mut reader = Reader::new(Some(&checked.typed.node_types), true);
    let (name, tags) = reader
        .group_decl(group)
        .expect("the list group is writable");
    let tags: String = tags
        .iter()
        .map(|codes| {
            let codes: Vec<String> = codes.iter().map(usize::to_string).collect();
            format!(" ({})", codes.join(" "))
        })
        .collect();
    let at = |tag: &str| {
        group
            .tags
            .iter()
            .position(|(n, _)| n == tag)
            .expect("a list tag")
    };
    let group = format!("(list (grp {name}{tags}) {} {})", at("Empty"), at("Link"));
    let mut core = reader
        .read(&checked.root)
        .expect("a sample is in the calculus");
    reader.number_labels_by_name(&mut core);
    let mut term = String::new();
    core.sexp(&mut term);
    (group, term)
}

pub fn write() {
    let group = list_group();
    for leading in 0..=NAMES.len() {
        for rest in [false, true] {
            for result in 0..(leading + usize::from(rest)).max(1) {
                println!("{}", line(&group, leading, rest, result));
            }
        }
    }
}
