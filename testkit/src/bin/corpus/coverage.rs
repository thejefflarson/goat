use goat_checker::hir::Builtin;
use goat_checker::hir::ExprKind;
use goat_checker::hir::walk::for_each_node;
use goat_checker::lower::lower_with_vocab;
use goat_checker::ty::{Row, Ty};
use goat_testkit::turtle::{self, PRELUDE};
use std::collections::{BTreeMap, BTreeSet, HashSet};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum NoRule {
    Describe,
    WriteBuiltin,
    Trap,
    Foreign,
    HostTag,
    Interactive,
    OpenVariantType,
    RecursiveType,
}

impl NoRule {
    const ALL: [NoRule; 8] = [
        NoRule::Describe,
        NoRule::WriteBuiltin,
        NoRule::Trap,
        NoRule::Foreign,
        NoRule::HostTag,
        NoRule::Interactive,
        NoRule::OpenVariantType,
        NoRule::RecursiveType,
    ];

    fn name(self) -> &'static str {
        match self {
            NoRule::Describe => "describe builtin",
            NoRule::WriteBuiltin => "write_text, write_number, write_whole or end_line",
            NoRule::Trap => "trap",
            NoRule::Foreign => "foreign declaration",
            NoRule::HostTag => "tag with no declared group (host tag)",
            NoRule::Interactive => "interactive contract (init, update, draw)",
            NoRule::OpenVariantType => "open variant type on some node",
            NoRule::RecursiveType => "recursive type on some node",
        }
    }
}

fn node_gap(kind: &ExprKind) -> Option<NoRule> {
    match kind {
        ExprKind::Builtin(Builtin::Describe) => Some(NoRule::Describe),
        ExprKind::Builtin(Builtin::Trap) | ExprKind::Trap(_) | ExprKind::TrapText(_) => {
            Some(NoRule::Trap)
        }
        ExprKind::Builtin(Builtin::Channel | Builtin::BoundedChannel | Builtin::Spawn) => None,
        ExprKind::Builtin(_) => Some(NoRule::WriteBuiltin),
        ExprKind::Foreign { .. } => Some(NoRule::Foreign),
        ExprKind::Tag { group: None, .. } => Some(NoRule::HostTag),
        ExprKind::Match { arms, .. } if arms.iter().any(|a| a.pattern.group.is_none()) => {
            Some(NoRule::HostTag)
        }
        _ => None,
    }
}

fn type_gaps(ty: &Ty, found: &mut BTreeSet<NoRule>) {
    match ty {
        Ty::Rec(_, body) => {
            found.insert(NoRule::RecursiveType);
            type_gaps(body, found);
        }
        Ty::Func(params, ret) => {
            params.iter().for_each(|p| type_gaps(p, found));
            type_gaps(ret, found);
        }
        Ty::Record(row) => row_gaps(row, false, found),
        Ty::Variant(row) => row_gaps(row, true, found),
        _ => {}
    }
}

fn row_gaps(row: &Row, variant: bool, found: &mut BTreeSet<NoRule>) {
    match row {
        Row::Empty => {}
        Row::Var(_) => {
            if variant {
                found.insert(NoRule::OpenVariantType);
            }
        }
        Row::Extend { field, rest, .. } | Row::Maybe { field, rest, .. } => {
            type_gaps(field, found);
            row_gaps(rest, variant, found);
        }
    }
}

#[derive(Default)]
struct Tally {
    distinct: usize,
    accepted: usize,
    with_gap: usize,
    with_gap_but_recursion: usize,
    by_rule: BTreeMap<NoRule, usize>,
}

impl Tally {
    fn add(&mut self, other: Tally) {
        self.distinct += other.distinct;
        self.accepted += other.accepted;
        self.with_gap += other.with_gap;
        self.with_gap_but_recursion += other.with_gap_but_recursion;
        for (rule, n) in other.by_rule {
            *self.by_rule.entry(rule).or_default() += n;
        }
    }
}

fn tally(sources: &[String]) -> Tally {
    let mut tally = Tally::default();
    let mut seen = HashSet::new();
    for source in sources {
        if !seen.insert(source.as_str()) {
            continue;
        }
        tally.distinct += 1;
        let Ok(checked) = turtle::check(source) else {
            continue;
        };
        tally.accepted += 1;
        let mut found = BTreeSet::new();
        for_each_node(&checked.root, &mut |e| {
            if !e.span.in_prelude() {
                found.extend(node_gap(&e.kind));
            }
        });
        if checked.interactive.is_some() {
            found.insert(NoRule::Interactive);
        }
        for ty in checked.typed.node_types.values() {
            type_gaps(ty, &mut found);
        }
        tally.with_gap += usize::from(!found.is_empty());
        tally.with_gap_but_recursion +=
            usize::from(found.iter().any(|rule| *rule != NoRule::RecursiveType));
        for rule in found {
            *tally.by_rule.entry(rule).or_default() += 1;
        }
    }
    tally
}

pub fn report(sources: &[String], origins: &[(&str, usize)]) {
    println!(
        "| source | distinct | accepted | uses a construct with no rule | the same, ignoring recursive types |"
    );
    println!("|---|---:|---:|---:|---:|");
    let mut total = Tally::default();
    let mut start = 0;
    for &(label, end) in origins {
        let part = tally(&sources[start..end]);
        println!(
            "| {label} | {} | {} | {} | {} |",
            part.distinct, part.accepted, part.with_gap, part.with_gap_but_recursion
        );
        total.add(part);
        start = end;
    }
    println!(
        "| all (per-source rows may repeat a program) | {} | {} | {} | {} |",
        total.distinct, total.accepted, total.with_gap, total.with_gap_but_recursion
    );
    println!();
    println!("| construct with no rule | accepted programs using it |");
    println!("|---|---:|");
    for rule in NoRule::ALL {
        let n = total.by_rule.get(&rule).copied().unwrap_or(0);
        println!("| {} | {n} |", rule.name());
    }
    println!();
    let lowered = lower_with_vocab(PRELUDE, &turtle::vocab(), "").expect("the prelude lowers");
    let (mut nodes, mut gaps) = (0usize, BTreeMap::<NoRule, usize>::new());
    for_each_node(&lowered.root, &mut |e| {
        if e.span.in_prelude() {
            nodes += 1;
            if let Some(rule) = node_gap(&e.kind) {
                *gaps.entry(rule).or_default() += 1;
            }
        }
    });
    println!("prelude (stdlib, turtle vocabulary, turtle keys): {nodes} HIR nodes");
    for (rule, n) in gaps {
        println!("  {n} nodes: {}", rule.name());
    }
}
