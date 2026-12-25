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
    /// Each arm's pattern, what follows it, and whether a leaf lowered it yet.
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

    pub(super) fn is_done(&self, at: &Progress) -> bool {
        at.bound.len() == self.rows[at.row].0.items.len()
    }

    pub(super) fn is_catch_all(&self, at: &Progress) -> bool {
        self.is_done(at) && self.rows[at.row].0.rest.is_some()
    }
}

/// How far one arm has matched on the way down the decision tree.
#[derive(Clone)]
pub(super) struct Progress {
    row: usize,
    /// The list node each leading item was read from, in order.
    bound: Vec<Symbol>,
    /// The list that follows the leading items matched so far, which `...rest`
    /// names.
    rest_from: Symbol,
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
        // A `...rest` with no items before it names the scrutinee itself, so
        // the scrutinee needs a binding to read it from.
        let needs_name = rows
            .iter()
            .any(|(p, ..)| p.items.is_empty() && p.rest.is_some());
        if let ExprKind::Var { symbol, .. } = scrutinee.kind {
            return self.compile_list_match(
                span,
                scrutinee,
                symbol,
                ListMatch::new(rows, otherwise, None),
            );
        }
        let source = self.fresh_symbol();
        if !needs_name {
            return self.compile_list_match(
                span,
                scrutinee,
                source,
                ListMatch::new(rows, otherwise, None),
            );
        }
        let var = self.list_var(scrutinee.span, source);
        let rest =
            self.compile_list_match(span, var, source, ListMatch::new(rows, otherwise, None));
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
        // Each item adds a nested match, and each name a binding around the body.
        let extra = m
            .rows
            .iter()
            .map(|(p, ..)| 2 * p.items.len() + 2)
            .max()
            .unwrap_or(0);
        if !self.enter_list_pattern(span, extra) {
            return self.node(span, ExprKind::Unit);
        }
        let live = (0..m.rows.len())
            .map(|row| Progress {
                row,
                bound: Vec::new(),
                rest_from: source,
            })
            .collect();
        let tree = self.build_list_tree(&mut m, scrutinee, live);
        self.lower_unreached_arms(&mut m);
        self.budget.depth -= extra;
        tree.unwrap_or_else(|| self.node(span, ExprKind::Unit))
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

    /// The match on `scrutinee` for the arms in `live`, in order. `None` when
    /// none of them can match what remains.
    pub(super) fn build_list_tree<'i>(
        &mut self,
        m: &mut ListMatch<'i>,
        scrutinee: Expr,
        live: Vec<Progress>,
    ) -> Option<Expr> {
        let first = live.first()?;
        if m.is_catch_all(first) {
            return Some(self.list_leaf(m, first));
        }
        let span = m.rows[first.row].0.span;
        let depth = first.bound.len();
        let mut arms = Vec::new();
        if let Some(at) = live.iter().find(|at| m.is_done(at)) {
            let body = self.list_leaf(m, at);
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
        let deeper: Vec<Progress> = live
            .iter()
            .filter_map(|at| {
                if !m.is_done(at) {
                    let mut at = at.clone();
                    at.bound.push(head);
                    at.rest_from = tail;
                    Some(at)
                } else {
                    m.rows[at.row].0.rest.is_some().then(|| at.clone())
                }
            })
            .collect();
        let tail_var = self.list_var(span, tail);
        if let Some(body) = self.build_list_tree(m, tail_var, deeper) {
            let binder = |symbol, name: &str| Param {
                symbol,
                name: name.into(),
                span,
            };
            let pattern = Pattern {
                tag: "Link".into(),
                group: self.tags.list_group("Link"),
                span,
                payload: PatternPayload::Fields(vec![
                    ("0".into(), binder(head, "head")),
                    ("1".into(), binder(tail, "tail")),
                ]),
            };
            arms.push(MatchArm { pattern, body });
        }
        if arms.is_empty() {
            return None;
        }

        let else_branch = match (m.otherwise, m.leftover) {
            (Some(body), _) if arms.len() < 2 => {
                let first_time = !std::mem::replace(&mut m.otherwise_lowered, true);
                Some(Box::new(
                    self.relower(first_time, |this| this.lower_expr(body)),
                ))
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
        Some(self.node(
            span,
            ExprKind::Match {
                scrutinee: Box::new(scrutinee),
                arms,
                else_branch,
            },
        ))
    }

    /// An arm's body, with the names its pattern bound read off the list
    /// nodes the tree took apart to reach it.
    pub(super) fn list_leaf(&mut self, m: &mut ListMatch<'_>, at: &Progress) -> Expr {
        let (pattern, then, lowered) = &mut m.rows[at.row];
        let span = pattern.span;
        let first_time = !std::mem::replace(lowered, true);
        let then = then.clone();

        self.budget.list_leaves += 1;
        if self.budget.list_leaves > MAX_LIST_LEAVES {
            if self.budget.list_leaves == MAX_LIST_LEAVES + 1 {
                self.diag
                    .errors
                    .push(GoatError::new(span, "list patterns expand too far here"));
            }
            return self.node(span, ExprKind::Unit);
        }

        let names: Vec<(String, Span, Symbol)> = pattern
            .items
            .iter()
            .zip(&at.bound)
            .map(|((name, span), from)| (name.clone(), *span, *from))
            .chain(
                pattern
                    .rest
                    .as_ref()
                    .map(|(name, span)| (name.clone(), *span, at.rest_from)),
            )
            .collect();

        self.names.scopes.push();
        let bindings: Vec<_> = names
            .into_iter()
            .map(|(name, span, from)| (self.bind(&name), name, span, from))
            .collect();
        let body = self.relower(first_time, |this| this.lower_then(then, span));
        self.names.scopes.pop();

        bindings
            .into_iter()
            .rev()
            .fold(body, |rest, (symbol, name, span, from)| {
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
            })
    }

    /// Lower with `f`, discarding the diagnostics it adds when an earlier
    /// lowering of the same source already reported them.
    pub(super) fn relower<T>(&mut self, first_time: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        let (errors, warnings) = (self.diag.errors.len(), self.diag.warnings.len());
        let out = f(self);
        if !first_time {
            self.diag.errors.truncate(errors);
            self.diag.warnings.truncate(warnings);
        }
        out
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
            let bound = m.rows[row]
                .0
                .items
                .iter()
                .map(|_| self.fresh_symbol())
                .collect();
            let rest_from = self.fresh_symbol();
            let at = Progress {
                row,
                bound,
                rest_from,
            };
            self.list_leaf(m, &at);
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
