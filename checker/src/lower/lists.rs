//! Lists: literals, and list patterns compiled to a decision tree over `Empty` and `Link`.

use super::*;
use crate::invariant::required;

/// What a `[a, b] = xs` binding says when `xs` has a length the pattern does
/// not fit: how many items the pattern takes, and whether it takes more.
#[derive(Clone, Copy)]
pub(super) struct Leftover {
    pub(super) takes: usize,
    pub(super) at_least: bool,
}

impl Leftover {
    pub(super) fn takes(self) -> String {
        match self.at_least {
            true => format!("at least {}", self.takes),
            false => self.takes.to_string(),
        }
    }

    pub(super) fn too_short(self, has: usize) -> String {
        let takes = self.takes();
        match has {
            0 => format!("this list is empty but the pattern takes {takes}"),
            1 => format!("this list has 1 item but the pattern takes {takes}"),
            _ => format!("this list has {has} items but the pattern takes {takes}"),
        }
    }

    pub(super) fn too_long(self) -> String {
        let takes = self.takes();
        format!(
            "this list has more than {} items but the pattern takes {takes}",
            self.takes
        )
    }
}

/// How many items the list literal `expr` writes out; `None` for anything else.
pub(super) fn literal_len(expr: &Expr) -> Option<usize> {
    let mut len = 0;
    let mut cursor = expr;
    loop {
        match &cursor.kind {
            ExprKind::Tag { name, payload, .. } if name == "Empty" && payload.is_none() => {
                return Some(len);
            }
            ExprKind::Tag {
                name,
                payload: Some(payload),
                ..
            } if name == "Link" => {
                let ExprKind::Record { fields } = &payload.kind else {
                    return None;
                };
                let [(first, _), (second, tail)] = fields.as_slice() else {
                    return None;
                };
                if (first.as_str(), second.as_str()) != ("0", "1") {
                    return None;
                }
                len += 1;
                cursor = tail;
            }
            _ => return None,
        }
    }
}

/// The items of a list literal [`literal_len`] accepted.
pub(super) fn literal_items(mut expr: Expr) -> Vec<Expr> {
    let mut items = Vec::new();
    while let ExprKind::Tag {
        payload: Some(payload),
        ..
    } = &mut expr.kind
        && let ExprKind::Record { fields } = &mut payload.kind
    {
        let tail = required(fields.pop(), "a Link has a tail").1;
        items.push(required(fields.pop(), "a Link has an item").1);
        expr = tail;
    }
    items
}

/// A `[a, b, ...rest]` pattern: the names for its leading items, and for what
/// follows them.
pub(super) struct ListPattern {
    pub(super) span: Span,
    pub(super) items: Vec<(String, Span)>,
    pub(super) rest: Option<(String, Span)>,
}

/// What runs once a list pattern has matched.
#[derive(Clone)]
pub(super) enum Then<'i> {
    /// A `match` arm's body.
    Arm(Node<'i>),
    /// The rest of a `[..] = value` chain, if there is any.
    Rest(Option<Node<'i>>),
    /// The list-pattern parameters still to unpack, then the function body.
    Params(Vec<(Symbol, Node<'i>)>, Option<Node<'i>>),
}

/// The arms of one list `match`, which compile together into a decision tree
/// over `Empty` and `Link`.
pub(super) struct ListMatch<'i> {
    /// Each arm's pattern, what follows it, and whether it has been lowered.
    rows: Vec<(ListPattern, Then<'i>, bool)>,
    otherwise: Option<Node<'i>>,
    otherwise_lowered: bool,
    /// Set for a destructuring binding, whose missing arms stop the program.
    leftover: Option<Leftover>,
}

impl<'i> ListMatch<'i> {
    pub(super) fn new(
        rows: Vec<(ListPattern, Then<'i>, bool)>,
        otherwise: Option<Node<'i>>,
        leftover: Option<Leftover>,
    ) -> Self {
        ListMatch {
            rows,
            otherwise,
            otherwise_lowered: false,
            leftover,
        }
    }

    fn takes(&self, row: usize) -> usize {
        self.rows[row].0.items.len()
    }

    fn has_rest(&self, row: usize) -> bool {
        self.rows[row].0.rest.is_some()
    }
}

/// The decision tree of one list match, which is a single path: at each depth a
/// match on the list that follows that many items, going on to the next depth
/// at `Link`.
struct Spine {
    levels: Vec<Level>,
    /// The arm that takes every list reaching past the last level.
    last: Option<usize>,
}

struct Level {
    span: Span,
    /// The first arm a list of exactly this length fits.
    empty: Option<usize>,
}

/// How many of the leading names, in order, `body` has to have bound to read
/// every one it mentions.
fn names_read(body: &Expr, names: impl Iterator<Item = Symbol>) -> usize {
    let mut read = HashSet::new();
    for_each_node(body, &mut |e| {
        if let ExprKind::Var { symbol, .. } = e.kind {
            read.insert(symbol);
        }
    });
    names
        .enumerate()
        .filter(|(_, symbol)| read.contains(symbol))
        .map(|(at, _)| at + 1)
        .last()
        .unwrap_or(0)
}

/// What a leaf of the tree runs.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Leaf {
    Arm(usize),
    Else,
}

/// What can run after a tree that has chosen: a leaf the tree reaches more than
/// once, or the tree again with every other leaf in place.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Item {
    Shared(Leaf),
    Direct,
}

impl Spine {
    fn of(m: &ListMatch<'_>) -> Spine {
        let mut live: Vec<usize> = (0..m.rows.len()).collect();
        let mut levels = Vec::new();
        while let Some(&first) = live.first() {
            let depth = levels.len();
            if m.takes(first) <= depth && m.has_rest(first) {
                let last = Some(first);
                return Spine { levels, last };
            }
            let span = m.rows[first].0.span;
            let empty = live.iter().copied().find(|&row| m.takes(row) <= depth);
            live.retain(|&row| m.takes(row) > depth || m.has_rest(row));
            levels.push(Level { span, empty });
        }
        Spine { levels, last: None }
    }

    fn links(&self, depth: usize) -> bool {
        depth + 1 < self.levels.len() || self.last.is_some()
    }

    /// Every place the tree runs a leaf, in the order they are lowered: a
    /// level's `Empty`, what is under its `Link`, its `else`.
    fn places(&self, m: &ListMatch<'_>) -> Vec<Place> {
        let levels = self.levels.iter().enumerate();
        let empties = levels.clone().filter_map(|(depth, level)| {
            Some(Place {
                leaf: Leaf::Arm(level.empty?),
                depth,
                span: level.span,
            })
        });
        let last = self.last.map(|row| Place {
            leaf: Leaf::Arm(row),
            depth: self.levels.len(),
            span: m.rows[row].0.span,
        });
        let elses = levels
            .rev()
            .filter(|&(depth, level)| {
                m.otherwise.is_some() && level.empty.is_some() != self.links(depth)
            })
            .map(|(depth, level)| Place {
                leaf: Leaf::Else,
                depth,
                span: level.span,
            });
        empties.chain(last).chain(elses).collect()
    }
}

/// One place the tree runs a leaf: how many items are matched there, and the
/// span of the match it hangs from.
#[derive(Clone, Copy)]
struct Place {
    leaf: Leaf,
    depth: usize,
    span: Span,
}

/// How a tree that reaches some leaf from more than one place runs it once. At
/// `depth` one walk down the tree answers the number of what to run: a repeated
/// leaf, or the tree walked again, where each other leaf runs at its place.
struct Choice {
    depth: usize,
    shared: HashSet<Leaf>,
    /// Each item once, with the last place the tree reaches it, in that order,
    /// so that inference meets them in the order it joins the tree's leaves.
    order: Vec<(Item, Place)>,
}

impl Choice {
    fn of(places: &[Place]) -> Option<Choice> {
        let mut seen = HashSet::new();
        let shared: HashSet<Leaf> = places
            .iter()
            .filter(|place| !seen.insert(place.leaf))
            .map(|place| place.leaf)
            .collect();
        let depth = places
            .iter()
            .filter(|place| shared.contains(&place.leaf))
            .map(|place| place.depth)
            .min()?;

        let mut listed = HashSet::new();
        let mut order: Vec<(Item, Place)> = places
            .iter()
            .filter(|place| place.depth >= depth)
            .rev()
            .map(|place| match shared.contains(&place.leaf) {
                true => (Item::Shared(place.leaf), *place),
                false => (Item::Direct, *place),
            })
            .filter(|&(item, _)| listed.insert(item))
            .collect();
        order.reverse();
        Some(Choice {
            depth,
            shared,
            order,
        })
    }

    fn number(&self, leaf: Leaf) -> usize {
        let item = match self.shared.contains(&leaf) {
            true => Item::Shared(leaf),
            false => Item::Direct,
        };
        required(
            self.order.iter().position(|&(listed, _)| listed == item),
            "every leaf under the choice has a number",
        )
    }

    fn has_direct(&self) -> bool {
        self.order.iter().any(|&(item, _)| item == Item::Direct)
    }
}

/// What a walk down the tree puts at its leaves.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Pass {
    /// Above the choice, or a tree that has none: the leaf itself.
    Tree,
    /// The number of what to run.
    Choose,
    /// The leaf itself where the tree reaches it once, and nothing where it
    /// runs apart.
    Direct,
}

/// The walks down a [`Spine`].
struct Walk<'s> {
    spine: &'s Spine,
    choice: Option<&'s Choice>,
    pass: Pass,
    /// The symbol the scrutinee reads, for a `...rest` that names the whole list.
    source: Symbol,
    /// The item and the rest each `Link` above has bound.
    path: Vec<(Symbol, Symbol)>,
    /// The bodies that run apart, by their number, as the tree reaches them.
    apart: Vec<Option<Expr>>,
    /// Where the arm past the last level is, in the tree walked again.
    last_in_place: Option<Span>,
}

impl Lower {
    /// The list sugar builds the tags of the prelude's `tag List = Empty | Link(_, List)`.
    pub(super) fn require_list(&mut self, span: Span) {
        if LIST_TAGS
            .iter()
            .any(|tag| self.tags.list_group(tag).is_none())
        {
            self.diag.errors.push(GoatError::new(
                span,
                "lists come from the prelude's `tag List = Empty | Link(_, List)`, which this program doesn't have",
            ));
        }
    }

    /// `[a, b]` is `Link(a, Link(b, Empty))`.
    pub(super) fn lower_list(&mut self, pair: Node) -> Expr {
        let span = self.span_of(&pair);
        self.require_list(span);
        let items: Vec<Node> = pair.children().flat_map(|a| a.children()).collect();
        if self.budget.depth + items.len() > MAX_DEPTH {
            self.diag
                .errors
                .push(GoatError::new(span, "list has too many items to write out"));
            return self.node(span, ExprKind::Unit);
        }
        self.budget.depth += items.len();
        let items: Vec<Expr> = items.into_iter().map(|a| self.lower_expr(a)).collect();
        self.budget.depth -= items.len();
        let empty = self.list_node(span, "Empty", Vec::new());
        items.into_iter().rev().fold(empty, |tail, item| {
            let at = item.span;
            self.list_node(at, "Link", vec![item, tail])
        })
    }

    pub(super) fn list_pattern(&mut self, pair: Node) -> ListPattern {
        let span = self.span_of(&pair);
        self.require_list(span);
        let mut items: Vec<(String, Span)> = Vec::new();
        let mut rest = None;
        for item in pair.children() {
            let is_rest = item.is_rule(Rule::RestBinding);
            let name_pair = if is_rest {
                required(item.first_child(), "`...` is followed by a name")
            } else {
                item
            };
            let name = name_pair.text().to_string();
            let name_span = self.span_of(&name_pair);
            let taken = items.iter().any(|(n, _)| *n == name)
                || rest
                    .as_ref()
                    .is_some_and(|(n, _): &(String, Span)| *n == name);
            if taken {
                self.diag.errors.push(GoatError::new(
                    name_span,
                    format!("duplicate binding `{name}` in pattern"),
                ));
            }
            if is_rest {
                rest = Some((name, name_span));
            } else {
                items.push((name, name_span));
            }
        }
        ListPattern { span, items, rest }
    }

    /// A `match` whose arms are list patterns: `[]`, `[a, b]`, `[a, ...rest]`.
    pub(super) fn lower_list_match<'i>(
        &mut self,
        span: Span,
        scrutinee: Expr,
        children: Vec<Node<'i>>,
    ) -> Expr {
        let mut rows = Vec::new();
        let mut otherwise = None;
        for child in children {
            if child.is_rule(Rule::Expr) {
                otherwise = Some(child);
                continue;
            }
            let mut inner = child.children();
            let pattern = required(inner.next(), "an arm begins with a pattern");
            let body = required(inner.next(), "an arm has a body");
            if pattern.is_rule(Rule::ListPattern) {
                let pattern = self.list_pattern(pattern);
                rows.push((pattern, Then::Arm(body), false));
            } else {
                self.diag.errors.push(GoatError::new(
                    self.span_of(&pattern),
                    "a `match` on a list can't mix list patterns with tag patterns",
                ));
            }
        }
        if rows.is_empty() {
            return self.node(span, ExprKind::Unit);
        }
        let m = ListMatch::new(rows, otherwise, None);
        if let ExprKind::Var { symbol, .. } = scrutinee.kind {
            return self.compile_list_match(span, scrutinee, symbol, m);
        }
        let source = self.fresh_symbol();
        // A `...rest` with no items before it names the scrutinee itself, and so
        // does an arm chosen before any item is matched, so both need it bound.
        let named_rest = (0..m.rows.len()).any(|row| m.takes(row) == 0 && m.has_rest(row));
        let chooses_first = !named_rest
            && self.fits_depth(&m)
            && Choice::of(&Spine::of(&m).places(&m)).is_some_and(|choice| choice.depth == 0);
        if !named_rest && !chooses_first {
            return self.compile_list_match(span, scrutinee, source, m);
        }
        let var = self.list_var(scrutinee.span, source);
        self.known.stands_for.insert(var.id, scrutinee.span);
        if chooses_first && matches!(scrutinee.kind, ExprKind::App { .. }) {
            self.known.behind.insert(var.id, scrutinee.clone());
        }
        let rest = self.compile_list_match(span, var, source, m);
        self.node(
            span,
            ExprKind::Let {
                symbol: source,
                name: LIST_NAME.into(),
                value: Box::new(scrutinee),
                rest: Some(Box::new(rest)),
            },
        )
    }

    pub(super) fn list_var(&mut self, span: Span, symbol: Symbol) -> Expr {
        let name = LIST_NAME.into();
        self.node(span, ExprKind::Var { symbol, name })
    }

    /// Compile the rows into nested matches on `Empty` and `Link`, trying
    /// them in order. `source` is the symbol `scrutinee` reads, for a
    /// `...rest` that names the whole list.
    pub(super) fn compile_list_match<'i>(
        &mut self,
        span: Span,
        scrutinee: Expr,
        source: Symbol,
        mut m: ListMatch<'i>,
    ) -> Expr {
        let extra = Self::list_depth(&m);
        if !self.enter_list_pattern(span, extra) {
            return self.node(span, ExprKind::Unit);
        }
        let spine = Spine::of(&m);
        let choice = Choice::of(&spine.places(&m));
        let mut walk = Walk {
            spine: &spine,
            choice: choice.as_ref(),
            pass: Pass::Tree,
            source,
            path: Vec::new(),
            last_in_place: None,
            apart: choice
                .iter()
                .flat_map(|choice| &choice.order)
                .map(|_| None)
                .collect(),
        };
        let tree = self.build_list_tree(&mut m, &mut walk, scrutinee);
        self.lower_unreached_arms(&mut m);
        self.budget.depth -= extra;
        tree.unwrap_or_else(|| self.node(span, ExprKind::Unit))
    }

    /// Each item adds a nested match, and each name a binding around the body.
    fn list_depth(m: &ListMatch<'_>) -> usize {
        (0..m.rows.len())
            .map(|row| 2 * m.takes(row) + 2)
            .max()
            .unwrap_or(0)
    }

    fn fits_depth(&self, m: &ListMatch<'_>) -> bool {
        self.budget.depth + Self::list_depth(m) <= MAX_DEPTH
    }

    fn enter_list_pattern(&mut self, span: Span, extra: usize) -> bool {
        let fits = self.budget.depth + extra <= MAX_DEPTH;
        if fits {
            self.budget.depth += extra;
        } else {
            self.diag
                .errors
                .push(GoatError::new(span, "list pattern nested too deeply"));
        }
        fits
    }

    /// The tree from the depth `walk` has reached, matching on `scrutinee`.
    /// `None` when no arm can match what remains.
    fn build_list_tree(
        &mut self,
        m: &mut ListMatch<'_>,
        walk: &mut Walk<'_>,
        scrutinee: Expr,
    ) -> Option<Expr> {
        let depth = walk.path.len();
        let spine = walk.spine;
        if let Some(choice) = walk.choice
            && walk.pass == Pass::Tree
            && depth == choice.depth
        {
            return self.run_chosen(m, walk, choice, scrutinee);
        }
        let Some(level) = spine.levels.get(depth) else {
            return spine.last.map(|row| {
                let span = m.rows[row].0.span;
                let leaf = self.list_leaf(m, walk, Leaf::Arm(row), span);
                if walk.pass == Pass::Direct {
                    walk.last_in_place = Some(leaf.span);
                }
                leaf
            });
        };
        let span = level.span;
        let mut arms = Vec::new();
        if let Some(row) = level.empty {
            let body = self.list_leaf(m, walk, Leaf::Arm(row), m.rows[row].0.span);
            let pattern = Pattern {
                tag: "Empty".into(),
                group: self.tags.list_group("Empty"),
                span,
                payload: PatternPayload::None,
            };
            arms.push(MatchArm { pattern, body });
        }

        let head = self.fresh_symbol();
        let tail = self.fresh_symbol();
        let tail_var = self.list_var(span, tail);
        walk.path.push((head, tail));
        let deeper = self.build_list_tree(m, walk, tail_var);
        walk.path.pop();
        if let Some(body) = deeper {
            let pattern = self.link_pattern(span, head, tail);
            arms.push(MatchArm { pattern, body });
        }

        let else_branch = match (m.otherwise, m.leftover) {
            (Some(_), _) if arms.len() < 2 => {
                Some(Box::new(self.list_leaf(m, walk, Leaf::Else, span)))
            }
            (None, Some(leftover)) if arms.len() < 2 => {
                let message = match arms[0].pattern.tag.as_str() {
                    "Empty" => leftover.too_long(),
                    _ => leftover.too_short(depth),
                };
                Some(Box::new(self.node(span, ExprKind::Trap(message))))
            }
            _ => None,
        };
        if walk.pass == Pass::Direct {
            self.known.rereads.insert(scrutinee.id);
        }
        Some(self.node(
            span,
            ExprKind::Match {
                scrutinee: Box::new(scrutinee),
                arms,
                else_branch,
            },
        ))
    }

    fn link_pattern(&mut self, span: Span, head: Symbol, tail: Symbol) -> Pattern {
        let binder = |symbol, name: &str| Param {
            symbol,
            name: name.into(),
            span,
        };
        Pattern {
            tag: "Link".into(),
            group: self.tags.list_group("Link"),
            span,
            payload: PatternPayload::Fields(vec![
                ("0".into(), binder(head, "head")),
                ("1".into(), binder(tail, "tail")),
            ]),
        }
    }

    fn list_leaf(
        &mut self,
        m: &mut ListMatch<'_>,
        walk: &mut Walk<'_>,
        leaf: Leaf,
        span: Span,
    ) -> Expr {
        if let Some(choice) = walk.choice {
            let number = choice.number(leaf);
            match walk.pass {
                Pass::Choose => return self.node(span, ExprKind::Int(number as i64)),
                Pass::Direct if choice.shared.contains(&leaf) => {
                    self.lower_apart(m, walk, leaf, number);
                    return self.node(span, ExprKind::Trap(String::new()));
                }
                Pass::Direct | Pass::Tree => {}
            }
        }
        match leaf {
            Leaf::Arm(row) => {
                let cells = walk.path[..m.takes(row)].to_vec();
                self.arm_body(m, row, cells, m.takes(row), walk.source).0
            }
            Leaf::Else => self.lower_otherwise(m),
        }
    }

    fn lower_otherwise(&mut self, m: &mut ListMatch<'_>) -> Expr {
        m.otherwise_lowered = true;
        let body = required(m.otherwise, "an `else` leaf has an `else`");
        self.lower_expr(body)
    }

    /// Lower the repeated leaf numbered `number`, if the tree has not before.
    fn lower_apart(
        &mut self,
        m: &mut ListMatch<'_>,
        walk: &mut Walk<'_>,
        leaf: Leaf,
        number: usize,
    ) {
        if walk.apart[number].is_some() {
            return;
        }
        let body = match leaf {
            Leaf::Arm(row) => self.reread_arm(m, walk, row),
            Leaf::Else => self.lower_otherwise(m),
        };
        walk.apart[number] = Some(body);
    }

    /// An arm's body, with the names its pattern bound read off the list
    /// nodes: `cells` hold the item and the rest of each, and `source` is the
    /// whole list. The first `held` cells are bound around the body already. Of
    /// the others, only those up to the last one the body names are bound, and
    /// their count with the `held` ones is answered.
    fn arm_body(
        &mut self,
        m: &mut ListMatch<'_>,
        row: usize,
        cells: Vec<(Symbol, Symbol)>,
        held: usize,
        source: Symbol,
    ) -> (Expr, usize) {
        let (pattern, then, lowered) = &mut m.rows[row];
        let span = pattern.span;
        *lowered = true;
        let then = then.clone();
        let rest_from = cells.last().map_or(source, |&(_, tail)| tail);
        let names: Vec<(String, Span, Symbol)> = pattern
            .items
            .iter()
            .zip(&cells)
            .map(|((name, span), &(head, _))| (name.clone(), *span, head))
            .chain(
                pattern
                    .rest
                    .as_ref()
                    .map(|(name, span)| (name.clone(), *span, rest_from)),
            )
            .collect();

        self.names.scopes.push();
        let bindings: Vec<_> = names
            .into_iter()
            .map(|(name, span, from)| (self.bind(&name), name, span, from))
            .collect();
        let body = self.lower_then(then, span);
        self.names.scopes.pop();

        let takes = cells.len();
        let read = match held < takes {
            true => held.max(names_read(&body, bindings.iter().map(|b| b.0))),
            false => takes,
        };
        let bound = bindings
            .into_iter()
            .enumerate()
            .filter(|&(at, _)| at < read || read == takes)
            .map(|(_, binding)| binding);
        let body = bound.collect::<Vec<_>>().into_iter().rev().fold(
            body,
            |rest, (symbol, name, span, from)| {
                let value = self.list_var(span, from);
                self.node(
                    span,
                    ExprKind::Let {
                        symbol,
                        name,
                        value: Box::new(value),
                        rest: Some(Box::new(rest)),
                    },
                )
            },
        );
        (body, read)
    }

    /// `number = tree`, then what `number` names.
    fn run_chosen(
        &mut self,
        m: &mut ListMatch<'_>,
        walk: &mut Walk<'_>,
        choice: &Choice,
        scrutinee: Expr,
    ) -> Option<Expr> {
        let second = choice
            .has_direct()
            .then(|| (scrutinee.kind.clone(), scrutinee.span));
        walk.pass = Pass::Choose;
        let tree = self.build_list_tree(m, walk, scrutinee)?;
        let mut direct = second.and_then(|(kind, span)| {
            let again = self.node(span, kind);
            walk.pass = Pass::Direct;
            self.build_list_tree(m, walk, again)
        });
        walk.pass = Pass::Tree;
        for (number, &(item, _)) in choice.order.iter().enumerate() {
            match item {
                Item::Shared(leaf) => self.lower_apart(m, walk, leaf, number),
                Item::Direct => walk.apart[number] = direct.take(),
            }
        }

        let span = tree.span;
        let number = self.fresh_symbol();
        let mut numbered = walk
            .apart
            .iter_mut()
            .map(Option::take)
            .zip(&choice.order)
            .collect::<Vec<_>>();
        // The `else` comes last in `order`, and is joined with all the others
        // together, as the tree joins it.
        let otherwise = numbered
            .pop_if(|(_, (item, _))| *item == Item::Shared(Leaf::Else) && choice.order.len() > 1)
            .map(|(body, (_, place))| (body, place, numbered.len()));
        let mut numbered = numbered.into_iter().enumerate().rev();
        // A branch is reported where the tree has it: at the match its place
        // hangs from, or at the arm itself past the last level.
        let levels = walk.spine.levels.len();
        let last_in_place = walk.last_in_place;
        let joined = |body: &Expr, (item, place): (Item, &Place)| match place.depth < levels {
            true => place.span,
            false => match item {
                Item::Direct => last_in_place.unwrap_or(body.span),
                Item::Shared(_) => body.span,
            },
        };
        let (mut chain, (item, place)) = required(
            numbered
                .next()
                .and_then(|(_, (body, listed))| Some((body?, listed))),
            "a choice has leaves",
        );
        // The span of an arm that binds nothing is the user's own expression.
        if !matches!(*item, Item::Shared(Leaf::Arm(row)) if m.takes(row) == 0 && !m.has_rest(row)) {
            chain.span = joined(&chain, (*item, place));
        }
        for (at, (body, (item, place))) in numbered {
            let body = required(body, "every item of a choice is lowered");
            let at_span = joined(&body, (*item, place));
            let test = self.number_test(number, BinOp::Eq, at, place.span);
            chain = self.branch(at_span, test, body, chain);
        }
        if let Some((body, place, at)) = otherwise {
            let body = required(body, "every item of a choice is lowered");
            let test = self.number_test(number, BinOp::Lt, at, place.span);
            chain = self.branch(place.span, test, chain, body);
        }
        Some(self.node(
            span,
            ExprKind::Let {
                symbol: number,
                name: ARM_NAME.into(),
                value: Box::new(tree),
                rest: Some(Box::new(chain)),
            },
        ))
    }

    fn number_test(&mut self, number: Symbol, op: BinOp, against: usize, span: Span) -> Expr {
        let read = self.node(
            span,
            ExprKind::Var {
                symbol: number,
                name: ARM_NAME.into(),
            },
        );
        let against = self.node(span, ExprKind::Int(against as i64));
        self.node(
            span,
            ExprKind::Bin {
                op,
                lhs: Box::new(read),
                rhs: Box::new(against),
            },
        )
    }

    /// The body of `row` run after the tree, which has found that the list
    /// fits it: the cells matched above the choice are still bound, and those
    /// its names read further down are taken apart again.
    fn reread_arm(&mut self, m: &mut ListMatch<'_>, walk: &Walk<'_>, row: usize) -> Expr {
        let span = m.rows[row].0.span;
        let takes = m.takes(row);
        let held = walk.choice.map_or(0, |choice| choice.depth);
        let mut cells = walk.path[..takes.min(held)].to_vec();
        let above = cells.len();
        cells.extend((above..takes).map(|_| (self.fresh_symbol(), self.fresh_symbol())));
        let (body, read) = self.arm_body(m, row, cells.clone(), above, walk.source);
        // A branch is reported where the arm it runs is, not at its pattern.
        let ran = body.span;
        let mut taken = cells.iter().enumerate().take(read).skip(above).rev().fold(
            body,
            |body, (at, &(head, tail))| {
                let from = at.checked_sub(1).map_or(walk.source, |up| cells[up].1);
                let list = self.list_var(span, from);
                if from == walk.source {
                    self.known.rereads.insert(list.id);
                }
                let payload = self.link_pattern(span, head, tail).payload;
                self.sole_arm(span, list, ("Link", payload, body), String::new())
            },
        );
        taken.span = ran;
        taken
    }

    pub(super) fn lower_then(&mut self, then: Then<'_>, span: Span) -> Expr {
        match then {
            Then::Arm(body) | Then::Rest(Some(body)) => self.lower_expr(body),
            Then::Rest(None) => self.node(span, ExprKind::Unit),
            Then::Params(params, body) => self.lower_list_params(&params, body, span),
        }
    }

    /// Arms the tree never reaches are shadowed by earlier ones. They are
    /// still lowered so their own mistakes get reported.
    pub(super) fn lower_unreached_arms(&mut self, m: &mut ListMatch<'_>) {
        for row in 0..m.rows.len() {
            if m.rows[row].2 {
                continue;
            }
            let span = m.rows[row].0.span;
            self.diag.errors.push(GoatError::new(
                span,
                "this arm never matches; earlier arms already cover every list it would",
            ));
            let cells: Vec<(Symbol, Symbol)> = (0..m.takes(row))
                .map(|_| (self.fresh_symbol(), self.fresh_symbol()))
                .collect();
            let source = self.fresh_symbol();
            self.arm_body(m, row, cells, m.takes(row), source);
        }
        if let Some(body) = m.otherwise
            && !m.otherwise_lowered
        {
            self.lower_expr(body);
        }
    }

    /// `[a, b] = value` (or a `[a, b]` parameter): match `source` against the
    /// pattern, then run `then` with its names bound.
    pub(super) fn lower_list_binding<'i>(
        &mut self,
        source: Symbol,
        pattern: Node<'i>,
        then: Then<'i>,
    ) -> Expr {
        let pattern = self.list_pattern(pattern);
        self.bind_list_pattern(source, pattern, then)
    }

    pub(super) fn bind_list_pattern<'i>(
        &mut self,
        source: Symbol,
        pattern: ListPattern,
        then: Then<'i>,
    ) -> Expr {
        let span = pattern.span;
        let scrutinee = self.list_var(span, source);
        let leftover = Leftover {
            takes: pattern.items.len(),
            at_least: pattern.rest.is_some(),
        };
        let rows = vec![(pattern, then, false)];
        self.compile_list_match(
            span,
            scrutinee,
            source,
            ListMatch::new(rows, None, Some(leftover)),
        )
    }

    /// [`Self::bind_list_pattern`] as links of the block's own chain: each
    /// cell is checked and read in turn, and `rest` follows the names rather
    /// than sitting inside a `match` arm. Inference types one chain at a time,
    /// so a function named above the pattern needs this to be typed with its
    /// definition below, and the `init`/`update`/`draw` contract is read off
    /// the chain.
    pub(super) fn chain_list_pattern(
        &mut self,
        source: Symbol,
        pattern: ListPattern,
        rest: Option<Node>,
    ) -> Expr {
        let span = pattern.span;
        let takes = pattern.items.len();
        let extra = 2 * takes + 2;
        if !self.enter_list_pattern(span, extra) {
            return self.node(span, ExprKind::Unit);
        }
        let leftover = Leftover {
            takes,
            at_least: pattern.rest.is_some(),
        };
        let mut links = Vec::new();
        let mut list = self.list_var(span, source);
        self.names.scopes.push();
        for (has, (name, name_span)) in pattern.items.iter().enumerate() {
            let cell = self.fresh_symbol();
            let value = self.checked_cell(span, list, leftover.too_short(has));
            links.push((cell, LIST_NAME.to_string(), span, value));
            let item = self.cell_part(span, cell, 0);
            links.push((self.bind(name), name.clone(), *name_span, item));
            list = self.cell_part(span, cell, 1);
        }
        match &pattern.rest {
            Some((name, name_span)) => {
                links.push((self.bind(name), name.clone(), *name_span, list));
            }
            None => {
                let value = self.checked_end(span, list, leftover.too_long());
                links.push((self.fresh_symbol(), DISCARD_NAME.to_string(), span, value));
            }
        }
        let body = self.lower_then(Then::Rest(rest), span);
        self.names.scopes.pop();
        self.budget.depth -= extra;
        links
            .into_iter()
            .rev()
            .fold(body, |rest, (symbol, name, span, value)| {
                let value = Box::new(value);
                let rest = Some(Box::new(rest));
                self.node(
                    span,
                    ExprKind::Let {
                        symbol,
                        name,
                        value,
                        rest,
                    },
                )
            })
    }

    /// The head and tail of `list` as the record `{0, 1}`, or stop with `message`.
    fn checked_cell(&mut self, span: Span, list: Expr, message: String) -> Expr {
        let parts = [self.fresh_symbol(), self.fresh_symbol()];
        let fields = parts
            .iter()
            .enumerate()
            .map(|(i, &part)| (payload::label(i), self.list_var(span, part)))
            .collect();
        let binders = parts
            .into_iter()
            .enumerate()
            .map(|(i, symbol)| {
                let name = LIST_NAME.into();
                (payload::label(i), Param { symbol, name, span })
            })
            .collect();
        let body = self.node(span, ExprKind::Record { fields });
        let payload = PatternPayload::Fields(binders);
        self.sole_arm(span, list, ("Link", payload, body), message)
    }

    fn checked_end(&mut self, span: Span, list: Expr, message: String) -> Expr {
        let body = self.node(span, ExprKind::Unit);
        self.sole_arm(span, list, ("Empty", PatternPayload::None, body), message)
    }

    fn sole_arm(
        &mut self,
        span: Span,
        scrutinee: Expr,
        (tag, payload, body): (&str, PatternPayload, Expr),
        message: String,
    ) -> Expr {
        let pattern = Pattern {
            tag: tag.into(),
            group: self.tags.list_group(tag),
            span,
            payload,
        };
        let trap = self.node(span, ExprKind::Trap(message));
        self.node(
            span,
            ExprKind::Match {
                scrutinee: Box::new(scrutinee),
                arms: vec![MatchArm { pattern, body }],
                else_branch: Some(Box::new(trap)),
            },
        )
    }

    fn cell_part(&mut self, span: Span, cell: Symbol, index: usize) -> Expr {
        let record = Box::new(self.list_var(span, cell));
        let label = payload::label(index);
        self.node(span, ExprKind::Field { record, label })
    }

    /// `[a, b] = [x, y]`: a list literal's length is known, so each name takes
    /// its item directly and no `match` has to cover other lengths. The items
    /// are bound first, in order, so a name in the pattern can't capture one
    /// the items mention.
    pub(super) fn bind_literal_items<'i>(
        &mut self,
        pattern: ListPattern,
        items: Vec<Expr>,
        rest: Option<Node<'i>>,
    ) -> Expr {
        let span = pattern.span;
        let sources: Vec<Symbol> = items.iter().map(|_| self.fresh_symbol()).collect();
        let (named, spare) = sources.split_at(pattern.items.len());
        self.names.scopes.push();
        let mut bindings: Vec<(Symbol, String, Span, Expr)> = Vec::new();
        for ((name, name_span), from) in pattern.items.iter().zip(named) {
            let value = self.list_var(*name_span, *from);
            bindings.push((self.bind(name), name.clone(), *name_span, value));
        }
        if let Some((name, name_span)) = &pattern.rest {
            let empty = self.list_node(*name_span, "Empty", Vec::new());
            let value = spare.iter().rev().fold(empty, |tail, from| {
                let item = self.list_var(*name_span, *from);
                self.list_node(*name_span, "Link", vec![item, tail])
            });
            bindings.push((self.bind(name), name.clone(), *name_span, value));
        }
        let body = self.lower_then(Then::Rest(rest), span);
        self.names.scopes.pop();
        let named = bindings
            .into_iter()
            .rev()
            .fold(body, |rest, (symbol, name, span, value)| {
                let rest = Some(Box::new(rest));
                let value = Box::new(value);
                self.node(
                    span,
                    ExprKind::Let {
                        symbol,
                        name,
                        value,
                        rest,
                    },
                )
            });
        sources
            .into_iter()
            .zip(items)
            .rev()
            .fold(named, |rest, (symbol, item)| {
                let rest = Some(Box::new(rest));
                let value = Box::new(item);
                self.node(
                    span,
                    ExprKind::Let {
                        symbol,
                        name: LIST_NAME.into(),
                        value,
                        rest,
                    },
                )
            })
    }

    /// Unpack each list-pattern parameter in turn around `body`.
    pub(super) fn lower_list_params<'i>(
        &mut self,
        params: &[(Symbol, Node<'i>)],
        body: Option<Node<'i>>,
        span: Span,
    ) -> Expr {
        match params.split_first() {
            None => match body {
                Some(body) => self.lower_expr(body),
                None => self.node(span, ExprKind::Unit),
            },
            Some(((source, pattern), later)) => {
                let then = Then::Params(later.to_vec(), body);
                self.lower_list_binding(*source, *pattern, then)
            }
        }
    }
}
