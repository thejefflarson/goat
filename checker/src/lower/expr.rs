//! Expressions: operators and their precedence, calls, numbers, strings, and names.

use super::decl::{Binding, Link};
use super::*;
use crate::invariant::required;

/// An operator while a chain is being folded: `and`/`or` lower to `if` rather
/// than to a `Bin`, and `not` is the one prefix operator.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Op {
    Bin(BinOp),
    And,
    Or,
    Not,
}

pub(super) fn infix_op(node: Node) -> Op {
    match node.rule() {
        Some(Rule::AndOp) => Op::And,
        Some(Rule::OrOp) => Op::Or,
        Some(Rule::Plus) => Op::Bin(BinOp::Add),
        Some(Rule::Minus) => Op::Bin(BinOp::Sub),
        Some(Rule::Multiply) => Op::Bin(BinOp::Mul),
        Some(Rule::Divide) => Op::Bin(BinOp::Div),
        Some(Rule::FloorDivide) => Op::Bin(BinOp::FloorDiv),
        Some(Rule::Remainder) => Op::Bin(BinOp::Mod),
        Some(Rule::Lt) => Op::Bin(BinOp::Lt),
        Some(Rule::Lte) => Op::Bin(BinOp::Lte),
        Some(Rule::Gt) => Op::Bin(BinOp::Gt),
        Some(Rule::Gte) => Op::Bin(BinOp::Gte),
        Some(Rule::Equal) => Op::Bin(BinOp::Eq),
        Some(Rule::NotEqual) => Op::Bin(BinOp::Ne),
        other => unreachable!("not an operator rule: {other:?}"),
    }
}

/// Binding strength, loosest first: `or`, `and`, `not`, equality,
/// comparison, `+ -`, `* / // %`.
pub(super) fn prec(op: Op) -> u8 {
    match op {
        Op::Or => 1,
        Op::And => 2,
        Op::Not => 3,
        Op::Bin(BinOp::Eq | BinOp::Ne) => 4,
        Op::Bin(BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte) => 5,
        Op::Bin(BinOp::Add | BinOp::Sub) => 6,
        Op::Bin(BinOp::Mul | BinOp::Div | BinOp::FloorDiv | BinOp::Mod) => 7,
    }
}

/// How deep the statement at the front of `kids` can get: a left-leaning tree
/// of its operands, plus a level for each `not`. The statements after a `;`
/// are lowered on their own.
pub(super) fn chain_depth(kids: &Peekable<Children>) -> usize {
    let (mut nots, mut others) = (0, 0);
    for child in kids.clone().take_while(|p| !p.is_rule(Rule::Sequel)) {
        match child.rule() {
            Some(Rule::NotOp) => nots += 1,
            _ => others += 1,
        }
    }
    others / 2 + 1 + nots
}

/// Whether the statement at the front of `kids` is a destructuring and nothing else.
fn is_last_unpacking(kids: &Peekable<Children>) -> bool {
    let mut kids = kids.clone();
    kids.next()
        .is_some_and(|first| first.is_rule(Rule::Destructure))
        && kids.next().is_none()
}

impl Lower {
    pub(super) fn lower_goat(&mut self, goat: Goat) -> Expr {
        let span = self.span_of(&goat.node());
        self.names.scopes.push();
        let body = goat.body().map(|block| {
            if self.file == FileId::User {
                self.names.contract_chains =
                    interactive::contract_chains(block.node(), |link| self.span_of(link).start);
            }
            self.lower_expr(block.node())
        });
        self.names.scopes.pop();
        body.unwrap_or_else(|| self.node(span, ExprKind::Unit))
    }

    /// Lower an `expr` pair — a flat list of operands and operators — into a
    /// precedence-correct tree. Each operand is a primary followed by zero or
    /// more postfix accesses and calls; the grammar leaves those `access` pairs as
    /// siblings, so [`Self::lower_operand`] consumes them before the next
    /// operator.
    pub(super) fn lower_expr(&mut self, pair: Node) -> Expr {
        let scopes = self.names.scopes.len();
        let mut end = self.span_of(&pair);
        if !self.names.continuations.remove(&end.start) {
            self.names.scopes.push();
            self.reserve_block(pair, &mut HashSet::new());
        }
        let mut inner = pair.children().peekable();
        let mut spine = Vec::new();
        let mut tail = None;
        // The statements and bindings of a block hang off a spine of `Let`s,
        // beside the trees they build rather than under them, so the spine is
        // walked in this loop and only a statement's own nesting costs depth.
        while let Some(first) = inner.peek() {
            if first.is_rule(Rule::Sequel) {
                inner.next();
                continue;
            }
            let is_binding = first.is_rule(Rule::Declaration);
            let span = self.span_of(first);
            let added = if is_binding { 1 } else { chain_depth(&inner) };
            if self.budget.depth + added > MAX_DEPTH {
                self.refuse_depth(span, "expression nested too deeply");
                tail = Some(self.node(span, ExprKind::Unit));
                break;
            }
            self.budget.depth += added;
            if is_binding {
                let declaration = required(inner.next(), "a declaration was peeked");
                let mut binding = self.lower_declaration_head(declaration);
                binding.span = binding.span.to(end);
                spine.push(Link::Bind(binding));
                self.budget.depth -= added;
                continue;
            }
            if self.budget.flat_unpackings && is_last_unpacking(&inner) {
                self.budget.depth -= added;
                let pair = required(inner.next(), "a destructuring was peeked");
                let (rest, empty) = self.destructure_flat(pair, &mut spine);
                tail = empty;
                let Some(rest) = rest else { break };
                end = self.span_of(&rest);
                let reserved = self.names.continuations.remove(&end.start);
                debug_assert!(reserved, "reserving a block follows its destructurings");
                inner = rest.children().peekable();
                continue;
            }
            let (expr, sequenced) = self.lower_expr_chain(&mut inner);
            self.budget.depth -= added;
            if !sequenced {
                tail = Some(expr);
                break;
            }
            let span = expr.span.to(end);
            self.known.dropped.insert(expr.id);
            spine.push(Link::Bind(Binding {
                span,
                symbol: None,
                name: DISCARD_NAME.into(),
                value: expr,
            }));
            if inner.peek().is_none() {
                tail = Some(self.node(span, ExprKind::Unit));
            }
        }
        self.names.scopes.truncate(scopes);
        while let Some(link) = spine.pop() {
            tail = match link {
                Link::Bind(binding) => Some(self.bound(binding, tail)),
                Link::Fields(source, name, pattern) => self.unpack(source, &name, pattern, tail),
            };
        }
        required(tail, "a chain of statements ends in an expression")
    }

    pub(super) fn bound(&mut self, binding: Binding, rest: Option<Expr>) -> Expr {
        let symbol = binding.symbol.unwrap_or_else(|| self.fresh_symbol());
        self.node(
            binding.span,
            ExprKind::Let {
                symbol,
                name: binding.name,
                value: Box::new(binding.value),
                rest: rest.map(Box::new),
            },
        )
    }

    /// Lower the statement at the front of `inner`, through the `;` that ends
    /// it. The flag is whether there was one.
    pub(super) fn lower_expr_chain(&mut self, inner: &mut Peekable<Children>) -> (Expr, bool) {
        let mut operands = Vec::new();
        let mut ops: Vec<(Op, Span)> = Vec::new();
        self.push_operand(inner, &mut operands, &mut ops);
        let mut sequenced = false;

        while let Some(op_pair) = inner.next() {
            if op_pair.is_rule(Rule::Sequel) {
                sequenced = true;
                break;
            }
            let op = infix_op(op_pair);
            let op_span = self.span_of(&op_pair);
            while let Some((top, _)) = ops.last() {
                if prec(*top) >= prec(op) {
                    self.reduce(&mut operands, &mut ops);
                } else {
                    break;
                }
            }
            ops.push((op, op_span));
            self.push_operand(inner, &mut operands, &mut ops);
        }

        while !ops.is_empty() {
            self.reduce(&mut operands, &mut ops);
        }
        let expr = required(operands.pop(), "exactly one operand remains");
        (expr, sequenced)
    }

    /// Any `not`s are pushed as prefix operators, then the operand they apply to.
    pub(super) fn push_operand(
        &mut self,
        inner: &mut Peekable<Children>,
        operands: &mut Vec<Expr>,
        ops: &mut Vec<(Op, Span)>,
    ) {
        while let Some(not) = inner.next_if(|p| p.is_rule(Rule::NotOp)) {
            ops.push((Op::Not, self.span_of(&not)));
        }
        operands.push(self.lower_operand(inner));
    }

    pub(super) fn discard(&mut self, span: Span, value: Expr, rest: Expr) -> Expr {
        let symbol = self.fresh_symbol();
        self.known.dropped.insert(value.id);
        self.node(
            span,
            ExprKind::Let {
                symbol,
                name: DISCARD_NAME.into(),
                value: Box::new(value),
                rest: Some(Box::new(rest)),
            },
        )
    }

    pub(super) fn lower_operand(&mut self, inner: &mut Peekable<Children>) -> Expr {
        let first = required(inner.next(), "an operand begins with a primary");
        if first.is_rule(Rule::Negation) {
            return self.lower_negation(first);
        }
        let mut tag = None;
        if first.is_rule(Rule::Name) {
            let written = first.text();
            let span = self.span_of(&first);
            if let Some(now) = self.old_tag_name(written, span) {
                let bare = inner.peek().is_none_or(|p| !p.is_rule(Rule::Call));
                // Written the wrong way for its new name too, which one message covers.
                if bare == (now == "Some") {
                    let gone = self.unknown_value(span, now);
                    return self.lower_postfixes(gone, inner);
                }
                tag = Some(now.to_string());
            } else if self.is_tag(written) {
                tag = Some(written.to_string());
            }
        }
        let expr = match tag {
            Some(tag) => self.lower_tag(first, tag, inner),
            None => self.lower_primary(first),
        };
        self.lower_postfixes(expr, inner)
    }

    /// `a.b(x).c` nests as `((a.b)(x)).c`. A call straight after an access is a
    /// dot call: `r.f(x)` is `(r.f)(r, x)`. `r::f(x)` is `(r.f)(x)`, with no
    /// dot call.
    pub(super) fn lower_postfixes(
        &mut self,
        mut expr: Expr,
        inner: &mut Peekable<Children>,
    ) -> Expr {
        let mut after_access = false;
        while let Some(postfix) = inner.next_if(|p| {
            matches!(
                p.rule(),
                Some(Rule::Access | Rule::Take | Rule::Call | Rule::TryOp)
            )
        }) {
            let span = expr.span.to(self.span_of(&postfix));
            let was_access = std::mem::replace(&mut after_access, postfix.is_rule(Rule::Access));
            expr = match postfix.rule() {
                Some(Rule::TryOp) => self.lower_try(span, expr),
                Some(Rule::Access | Rule::Take) => {
                    let label = required(
                        postfix.first_child(),
                        "a field postfix is its operator then an identifier",
                    )
                    .text()
                    .to_string();
                    let receiver = expr.span;
                    let field = self.node(
                        span,
                        ExprKind::Field {
                            record: Box::new(expr),
                            label: label.clone(),
                        },
                    );
                    if postfix.is_rule(Rule::Take) {
                        self.rewrites.takes.insert(
                            field.id,
                            Take {
                                receiver,
                                span,
                                label,
                            },
                        );
                    }
                    field
                }
                _ => {
                    let args: Vec<Expr> = postfix
                        .children()
                        .flat_map(|a| a.children())
                        .map(|a| self.lower_expr(a))
                        .collect();
                    if matches!(expr.kind, ExprKind::Builtin(Builtin::Trap)) {
                        self.lower_trap(span, args)
                    } else if was_access {
                        self.lower_dot_call(span, expr, args)
                    } else {
                        self.node(
                            span,
                            ExprKind::App {
                                callee: Box::new(expr),
                                args,
                            },
                        )
                    }
                }
            };
        }
        expr
    }

    /// `callee` is the `r.f` of `r.f(args)`.
    pub(super) fn lower_dot_call(
        &mut self,
        span: Span,
        mut callee: Expr,
        mut args: Vec<Expr>,
    ) -> Expr {
        let callee_span = callee.span;
        let ExprKind::Field { record, label } = std::mem::replace(&mut callee.kind, ExprKind::Unit)
        else {
            unreachable!("a call after an access calls a field")
        };
        let receiver_span = record.span;
        let (field_record, receiver, bound) = match self.repeat_path(&record) {
            Some(receiver) => (*record, receiver, None),
            None => {
                let symbol = self.fresh_symbol();
                let var = ExprKind::Var {
                    symbol,
                    name: RECEIVER_NAME.into(),
                };
                let field_record = self.node(receiver_span, var.clone());
                let receiver = self.node(receiver_span, var);
                (field_record, receiver, Some((symbol, *record)))
            }
        };
        let callee = self.node(
            callee_span,
            ExprKind::Field {
                record: Box::new(field_record),
                label: label.clone(),
            },
        );
        let callee_id = callee.id;
        args.insert(0, receiver);
        let app = self.node(
            span,
            ExprKind::App {
                callee: Box::new(callee),
                args,
            },
        );
        let receiver_kind = if bound.is_some() {
            ReceiverKind::Computed
        } else {
            ReceiverKind::Path
        };
        self.rewrites.dot_calls.insert(
            app.id,
            DotCall {
                span,
                callee: callee_id,
                receiver: receiver_span,
                label,
                receiver_kind,
            },
        );
        match bound {
            None => app,
            Some((symbol, value)) => {
                let kind = ExprKind::Let {
                    symbol,
                    name: RECEIVER_NAME.into(),
                    value: Box::new(value),
                    rest: Some(Box::new(app)),
                };
                self.node(span, kind)
            }
        }
    }

    /// A copy of a variable or a path of field accesses with fresh ids, since
    /// each use is typed on its own.
    pub(super) fn repeat_path(&mut self, e: &Expr) -> Option<Expr> {
        let kind = match &e.kind {
            ExprKind::Var { symbol, name } => ExprKind::Var {
                symbol: *symbol,
                name: name.clone(),
            },
            ExprKind::Field { record, label } => ExprKind::Field {
                record: Box::new(self.repeat_path(record)?),
                label: label.clone(),
            },
            _ => return None,
        };
        Some(self.node(e.span, kind))
    }

    pub(super) fn lower_trap(&mut self, span: Span, args: Vec<Expr>) -> Expr {
        let Ok([mut message]) = <[Expr; 1]>::try_from(args) else {
            self.diag.errors.push(GoatError::new(
                span,
                "`trap` takes one message, like `trap(\"what went wrong\")`",
            ));
            return self.node(span, ExprKind::Unit);
        };
        let kind = match &mut message.kind {
            ExprKind::Str(text) => ExprKind::Trap(std::mem::take(text)),
            _ => ExprKind::TrapText(Box::new(message)),
        };
        self.node(span, kind)
    }

    /// A literal with a `.` or an exponent is a `Float`; bare digits are an
    /// `Int`, which must fit in an `i64`.
    pub(super) fn lower_number(&mut self, span: Span, text: &str, negative: bool) -> Expr {
        let is_float = text.contains(['.', 'e', 'E']);
        let signed = if negative {
            format!("-{text}")
        } else {
            text.to_string()
        };
        let kind = if is_float {
            signed
                .trim_end_matches('.')
                .parse::<f64>()
                .map(|f| ExprKind::Float(f + 0.0))
                .ok()
        } else {
            signed.parse().map(ExprKind::Int).ok()
        };
        let kind = kind.unwrap_or_else(|| {
            let message = if is_float {
                format!("invalid number `{text}`")
            } else {
                format!(
                    "`{signed}` is too big a whole number (the most is {})",
                    i64::MAX
                )
            };
            self.diag.errors.push(GoatError::new(span, message));
            ExprKind::Int(0)
        });
        self.node(span, kind)
    }

    /// `-3` is one negative literal, as in the calculus; any other `-x` is
    /// `0 - x`, as the HIR has no negation node. Adding `0.0` turns `-0.0` into
    /// `0.0`, which is what `0 - 0.0` computes.
    pub(super) fn lower_negation(&mut self, pair: Node) -> Expr {
        let span = self.span_of(&pair);
        let mut inner = pair.children().peekable();
        let minus = required(inner.next(), "negation begins with `-`");
        let mut ahead = inner.clone();
        let bare_number = ahead.next().is_some_and(|n| n.is_rule(Rule::Number))
            && ahead.peek().is_none_or(|p| {
                !matches!(
                    p.rule(),
                    Some(Rule::Access | Rule::Take | Rule::Call | Rule::TryOp)
                )
            });
        if bare_number {
            let number = required(inner.next(), "a bare number follows the `-`");
            return self.lower_number(span, number.text(), true);
        }
        let operand = self.lower_operand(&mut inner);
        let zero = self.node(self.span_of(&minus), ExprKind::Int(0));
        self.node(
            span,
            ExprKind::Bin {
                op: BinOp::Sub,
                lhs: Box::new(zero),
                rhs: Box::new(operand),
            },
        )
    }

    /// Fold the top operator and its operands into one node.
    pub(super) fn reduce(&mut self, operands: &mut Vec<Expr>, ops: &mut Vec<(Op, Span)>) {
        let (op, op_span) = required(ops.pop(), "reduce called with an operator");
        let rhs = required(operands.pop(), "operator has an operand");
        let node = if op == Op::Not {
            self.not(op_span.to(rhs.span), rhs)
        } else {
            let lhs = required(operands.pop(), "binary operator has a left operand");
            self.binary(op, lhs, rhs)
        };
        operands.push(node);
    }

    #[inline(never)]
    pub(super) fn binary(&mut self, op: Op, lhs: Expr, rhs: Expr) -> Expr {
        let span = lhs.span.to(rhs.span);
        match op {
            Op::Bin(op) => self.node(
                span,
                ExprKind::Bin {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
            ),
            Op::And => self.node(
                span,
                ExprKind::And {
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
            ),
            Op::Or => self.node(
                span,
                ExprKind::Or {
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
            ),
            Op::Not => unreachable!("`not` takes one operand"),
        }
    }

    pub(super) fn not(&mut self, span: Span, operand: Expr) -> Expr {
        self.node(span, ExprKind::Not(Box::new(operand)))
    }

    pub(super) fn branch(
        &mut self,
        span: Span,
        cond: Expr,
        then_branch: Expr,
        else_branch: Expr,
    ) -> Expr {
        self.node(
            span,
            ExprKind::If {
                cond: Box::new(cond),
                then_branch: Box::new(then_branch),
                else_branch: Some(Box::new(else_branch)),
            },
        )
    }

    /// Lower a single term (anything that can appear as an operand).
    pub(super) fn lower_primary(&mut self, pair: Node) -> Expr {
        let span = self.span_of(&pair);
        match pair.rule() {
            Some(Rule::Expr) => self.lower_expr(pair),
            Some(Rule::Number) => self.lower_number(span, pair.text(), false),
            Some(Rule::String) => {
                let raw = pair.text();
                let decoded = self.decode_string(span, &raw[1..raw.len() - 1]);
                self.node(span, ExprKind::Str(decoded))
            }
            Some(Rule::Boolean) => {
                let is_true = pair.text() == "true";
                self.node(span, ExprKind::Bool(is_true))
            }
            Some(Rule::Name) => {
                let name = pair.text().to_string();
                self.var(span, name)
            }
            Some(Rule::Record) => self.lower_record(pair),
            Some(Rule::List) => self.lower_list(pair),
            Some(Rule::Local) => self.lower_local(pair),
            Some(Rule::Destructure) => self.lower_destructure(pair),
            Some(Rule::Function) => self.lower_function(pair),
            Some(Rule::Conditional) => self.lower_conditional(pair),
            Some(Rule::MatchExpr) => self.lower_match(pair),
            Some(Rule::RepeatLoop | Rule::CountLoop | Rule::EachLoop) => self.lower_loop(pair),
            other => unreachable!("unexpected term rule {other:?}"),
        }
    }

    pub(super) fn decode_string(&mut self, span: Span, inner: &str) -> String {
        let mut out = String::with_capacity(inner.len());
        let mut chars = inner.chars();
        while let Some(c) = chars.next() {
            if c != '\\' {
                out.push(c);
                continue;
            }
            match chars.next() {
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some(other) => self.diag.errors.push(GoatError::new(
                    span,
                    format!("unknown escape `\\{other}` in string"),
                )),
                None => unreachable!("grammar pairs every backslash with a character"),
            }
        }
        out
    }

    /// A stand-in, bound to nothing, for a value already reported.
    fn unknown_value(&mut self, span: Span, name: &str) -> Expr {
        let symbol = self.fresh_symbol();
        let name = name.to_string();
        self.node(span, ExprKind::Var { symbol, name })
    }

    pub(super) fn var(&mut self, span: Span, name: String) -> Expr {
        if self.is_tag(&name) {
            return self.tag_node(span, name, Vec::new());
        }
        if self.resolve(&name).is_none()
            && let Some(builtin) = Builtin::named(&name)
        {
            return self.node(span, ExprKind::Builtin(builtin));
        }
        if let Some(symbol) = self.resolve(&name)
            && self.names.foreign_types.contains_key(&symbol)
        {
            self.diag.errors.push(GoatError::new(
                span,
                format!(
                    "`{name}` is a type the host owns, not a value; use it in a `foreign` signature"
                ),
            ));
        }
        let symbol = match self.resolve(&name) {
            Some(symbol) => symbol,
            None => self.report_unknown(span, &name),
        };
        self.names.used.insert(symbol);
        self.node(span, ExprKind::Var { symbol, name })
    }

    /// Says `name` is unknown, and binds it to nothing so that lowering goes on.
    fn report_unknown(&mut self, span: Span, name: &str) -> Symbol {
        let message = if name == SELF_NAME {
            "`self` only works in a function written right inside a record, like `{moved: program(self) do … done}`.".to_string()
        } else {
            format!("unknown name `{name}`{}", self.did_you_mean(name))
        };
        self.diag.errors.push(GoatError::new(span, message));
        self.fresh_symbol()
    }

    pub(super) fn lower_conditional(&mut self, pair: Node) -> Expr {
        let span = self.span_of(&pair);
        let mut inner = pair.children();
        let cond = self.lower_expr(required(inner.next(), "if has a condition"));
        let then_branch = self.lower_expr(required(inner.next(), "if has a then branch"));
        let else_branch = inner.next().map(|p| Box::new(self.lower_expr(p)));
        self.node(
            span,
            ExprKind::If {
                cond: Box::new(cond),
                then_branch: Box::new(then_branch),
                else_branch,
            },
        )
    }
}
