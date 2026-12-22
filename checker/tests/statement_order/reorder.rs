//! Rewrites a program with the independent statements of its blocks in another order.

use goat_parser::cst::{Child, Cst, Node};
use goat_parser::rule::Rule;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

/// Calls that have no effect another statement could see.
const PURE_CALLS: [&str; 6] = ["item", "sqrt", "round", "floor", "truncate", "length"];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    AsWritten,
    /// The latest statement that may run next, at every step.
    LatestFirst,
    SwapEvenPairs,
    SwapOddPairs,
    /// The nth order, counting from 0, of those that keep dependent statements in place.
    Nth(usize),
}

struct Unit<'a> {
    nodes: Vec<Node<'a>>,
    /// A statement's text, which may start or end with a parenthesis no node holds.
    span: Range<usize>,
    /// The pattern and value of a destructure, whose node also holds the rest of its block.
    destructure: bool,
    binds: BTreeSet<&'a str>,
    uses: BTreeSet<&'a str>,
    function: bool,
    effect: bool,
}

pub struct Program {
    cst: Cst,
}

impl Program {
    pub fn parse(source: &str) -> Program {
        let cst = goat_parser::interp::parse(source)
            .unwrap_or_else(|e| panic!("does not parse: {source}\n{e:?}"));
        Program { cst }
    }

    /// The program with every block in `order`.
    pub fn arranged(&self, order: Order) -> String {
        let root = self.cst.root();
        let impure = impure_names(root);
        Rewrite {
            source: self.cst.source(),
            order,
            impure,
        }
        .node(root)
    }

    /// How many orders the block with the most of them has.
    pub fn orders(&self) -> usize {
        let root = self.cst.root();
        let impure = impure_names(root);
        let mut most = 1;
        visit(root, &mut |node| {
            if node.is_rule(Rule::Expr) {
                let units = units(node, &impure);
                most = most.max(extensions(&before(&units)).len());
            }
        });
        most
    }
}

struct Rewrite<'a> {
    source: &'a str,
    order: Order,
    impure: BTreeSet<&'a str>,
}

impl<'a> Rewrite<'a> {
    fn node(&self, node: Node<'a>) -> String {
        if node.is_rule(Rule::Expr) {
            return self.block(node);
        }
        self.splice(node.span(), node.children())
    }

    /// The source of `span`, with `nodes`, which lie inside it, rewritten.
    fn splice(&self, span: Range<usize>, nodes: impl Iterator<Item = Node<'a>>) -> String {
        let mut text = String::new();
        let mut at = span.start;
        for node in nodes {
            text.push_str(&self.source[at..node.span().start]);
            text.push_str(&self.node(node));
            at = node.span().end.min(span.end);
        }
        text.push_str(&self.source[at..span.end]);
        text
    }

    fn block(&self, block: Node<'a>) -> String {
        let units = units(block, &self.impure);
        let rendered: Vec<String> = units.iter().map(|unit| self.unit(unit)).collect();
        let order = arrangement(&before(&units), self.order);
        // A separator on its own line stays out of a comment that ends a unit.
        let mut text = order
            .iter()
            .map(|&i| rendered[i].as_str())
            .collect::<Vec<_>>()
            .join("\n;\n");
        if block
            .children()
            .next_back()
            .is_some_and(|last| last.is_rule(Rule::Sequel))
        {
            text.push_str("\n;");
        }
        if block.tokens().last().is_some_and(|last| last.is_trivia()) {
            text.push('\n');
        }
        text
    }

    fn unit(&self, unit: &Unit<'a>) -> String {
        let parts: Vec<Node> = if unit.destructure {
            unit.nodes.clone()
        } else if unit.nodes[0].is_rule(Rule::Declaration) {
            unit.nodes[0].children().collect()
        } else {
            return self.splice(unit.span.clone(), unit.nodes.iter().copied());
        };
        let [bound, value] = parts[..] else {
            panic!("a binding is a name or a pattern, and a value");
        };
        format!("{} = {}", self.node(bound), self.node(value))
    }
}

fn visit<'a>(node: Node<'a>, f: &mut impl FnMut(Node<'a>)) {
    f(node);
    for child in node.children() {
        visit(child, f);
    }
}

/// The statements and bindings of a block, in the order written.
fn units<'a>(block: Node<'a>, impure: &BTreeSet<&'a str>) -> Vec<Unit<'a>> {
    let mut units = Vec::new();
    let mut statement: Vec<Child<'a>> = Vec::new();
    for child in block.elements() {
        let ends = match child {
            Child::Node(node) => node.is_rule(Rule::Sequel) || node.is_rule(Rule::Declaration),
            Child::Token(token) if token.is_trivia() => continue,
            Child::Token(_) => false,
        };
        if !ends {
            statement.push(child);
            continue;
        }
        push_statement(&mut units, &mut statement, impure);
        if let Child::Node(node) = child
            && node.is_rule(Rule::Declaration)
        {
            units.push(unit(vec![node], node.span(), false, impure));
        }
    }
    push_statement(&mut units, &mut statement, impure);
    units
}

fn push_statement<'a>(
    units: &mut Vec<Unit<'a>>,
    statement: &mut Vec<Child<'a>>,
    impure: &BTreeSet<&'a str>,
) {
    let elements = std::mem::take(statement);
    let bounds = |child: &Child| match child {
        Child::Node(node) => node.span(),
        Child::Token(token) => token.start..token.end,
    };
    let (Some(first), Some(last)) = (elements.first(), elements.last()) else {
        return;
    };
    let span = bounds(first).start..bounds(last).end;
    let nodes: Vec<Node<'a>> = elements
        .iter()
        .filter_map(|child| match child {
            Child::Node(node) => Some(*node),
            Child::Token(_) => None,
        })
        .collect();
    if let [Child::Node(only)] = elements[..]
        && only.is_rule(Rule::Destructure)
    {
        let mut parts = only.children();
        let (Some(pattern), Some(value)) = (parts.next(), parts.next()) else {
            panic!("a destructure is a pattern and a value");
        };
        units.push(unit(vec![pattern, value], span, true, impure));
        if let Some(rest) = parts.next() {
            units.extend(self::units(rest, impure));
        }
        return;
    }
    units.push(unit(nodes, span, false, impure));
}

fn unit<'a>(
    nodes: Vec<Node<'a>>,
    span: Range<usize>,
    destructure: bool,
    impure: &BTreeSet<&'a str>,
) -> Unit<'a> {
    let mut binds = BTreeSet::new();
    let mut uses = BTreeSet::new();
    let mut function = false;
    if destructure {
        visit(nodes[0], &mut |n| {
            if n.is_rule(Rule::Name) {
                binds.insert(n.text());
            }
        });
        names(nodes[1], &mut uses);
    } else if nodes[0].is_rule(Rule::Declaration) {
        let mut parts = nodes[0].children();
        if let Some(name) = parts.next() {
            binds.insert(name.text());
        }
        for part in parts {
            names(part, &mut uses);
            function = part.is_rule(Rule::Value)
                && matches!(
                    part.children().collect::<Vec<_>>()[..],
                    [only] if only.is_rule(Rule::Function)
                );
        }
    } else {
        for node in &nodes {
            names(*node, &mut uses);
        }
    }
    let effect = has_effect(nodes.iter().copied(), impure);
    Unit {
        nodes,
        span,
        destructure,
        binds,
        uses,
        function,
        effect,
    }
}

/// Every name `node` reads or binds, field labels aside.
fn names<'a>(node: Node<'a>, out: &mut BTreeSet<&'a str>) {
    if node.is_rule(Rule::Name) || node.is_rule(Rule::TypeName) {
        out.insert(node.text());
        return;
    }
    let labelled = [Rule::Access, Rule::Take, Rule::Field, Rule::FieldType]
        .iter()
        .any(|&rule| node.is_rule(rule));
    for child in node.children().skip(usize::from(labelled)) {
        names(child, out);
    }
}

/// Whether running these sibling nodes may call something with an effect. A function literal
/// runs nothing.
fn has_effect<'a>(nodes: impl Iterator<Item = Node<'a>>, impure: &BTreeSet<&str>) -> bool {
    let mut callee = None;
    for node in nodes {
        if node.is_rule(Rule::Call) && callee.is_none_or(|name| impure.contains(name)) {
            return true;
        }
        callee = node.is_rule(Rule::Name).then(|| node.text().trim_end());
        if !node.is_rule(Rule::Function) && has_effect(node.children(), impure) {
            return true;
        }
    }
    false
}

/// The names whose call may have an effect: all but [`PURE_CALLS`] and the functions bound
/// here that call only pure names.
fn impure_names<'a>(root: Node<'a>) -> BTreeSet<&'a str> {
    let mut bodies: BTreeMap<&str, Vec<Node<'a>>> = BTreeMap::new();
    let mut names = BTreeSet::new();
    visit(root, &mut |node| {
        if node.is_rule(Rule::Name) {
            names.insert(node.text());
        }
        if node.is_rule(Rule::Declaration)
            && let [name, value] = node.children().collect::<Vec<_>>()[..]
            && let [function] = value.children().collect::<Vec<_>>()[..]
            && function.is_rule(Rule::Function)
        {
            bodies.entry(name.text()).or_default().push(function);
        }
    });
    let mut impure: BTreeSet<&str> = names
        .into_iter()
        .filter(|name| !PURE_CALLS.contains(name) && !bodies.contains_key(name))
        .collect();
    loop {
        let more: Vec<&str> = bodies
            .iter()
            .filter(|(name, _)| !impure.contains(*name))
            .filter(|(_, functions)| functions.iter().any(|f| has_effect(f.children(), &impure)))
            .map(|(name, _)| *name)
            .collect();
        if more.is_empty() {
            return impure;
        }
        impure.extend(more);
    }
}

/// For each unit, the units that must stay ahead of it. The last one is the block's value and
/// stays last.
fn before(units: &[Unit]) -> Vec<BTreeSet<usize>> {
    // What a unit reads includes what the bindings it reads go on to read.
    let reads: Vec<BTreeSet<&str>> = units
        .iter()
        .map(|unit| {
            let mut reads = unit.uses.clone();
            loop {
                let more: Vec<&str> = units
                    .iter()
                    .filter(|other| !other.binds.is_disjoint(&reads))
                    .flat_map(|other| other.uses.iter().copied())
                    .filter(|name| !reads.contains(name))
                    .collect();
                if more.is_empty() {
                    return reads;
                }
                reads.extend(more);
            }
        })
        .collect();
    let independent = |i: usize, j: usize| {
        let (a, b) = (&units[i], &units[j]);
        a.binds.is_disjoint(&b.binds)
            && (a.function && b.function
                || a.binds.is_disjoint(&reads[j])
                    && b.binds.is_disjoint(&reads[i])
                    && !(a.effect && b.effect))
    };
    (0..units.len())
        .map(|j| {
            (0..j)
                .filter(|&i| j + 1 == units.len() || !independent(i, j))
                .collect()
        })
        .collect()
}

fn arrangement(before: &[BTreeSet<usize>], order: Order) -> Vec<usize> {
    let mut at: Vec<usize> = (0..before.len()).collect();
    match order {
        Order::AsWritten => {}
        Order::LatestFirst => {
            at.clear();
            while at.len() < before.len() {
                let next = (0..before.len())
                    .rev()
                    .find(|i| !at.contains(i) && before[*i].iter().all(|b| at.contains(b)))
                    .expect("the earliest unplaced unit is ready");
                at.push(next);
            }
        }
        Order::SwapEvenPairs | Order::SwapOddPairs => {
            let first = usize::from(order == Order::SwapOddPairs);
            for i in (first..before.len().saturating_sub(1)).step_by(2) {
                if !before[i + 1].contains(&i) {
                    at.swap(i, i + 1);
                }
            }
        }
        Order::Nth(n) => {
            let all = extensions(before);
            at = all[n.min(all.len() - 1)].clone();
        }
    }
    at
}

/// Every order that keeps each unit behind the ones it must follow, up to 720 of them.
fn extensions(before: &[BTreeSet<usize>]) -> Vec<Vec<usize>> {
    fn extend(before: &[BTreeSet<usize>], placed: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if placed.len() == before.len() {
            out.push(placed.clone());
            return;
        }
        for i in 0..before.len() {
            if out.len() < 720
                && !placed.contains(&i)
                && before[i].iter().all(|b| placed.contains(b))
            {
                placed.push(i);
                extend(before, placed, out);
                placed.pop();
            }
        }
    }
    let mut out = Vec::new();
    // Only a small block is counted; a large one is covered by the whole-block orders.
    if before.len() <= 8 {
        extend(before, &mut Vec::new(), &mut out);
    } else {
        out.push((0..before.len()).collect());
    }
    out
}
