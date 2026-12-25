//! Loops: `repeat`, `for`, and the recursive functions they desugar to.

use super::tries;
use super::*;
use crate::invariant::required;

impl Lower {
    /// A loop is a local function that runs the body and calls itself for the
    /// next step, so it needs no loop node: the tail call is the jump.
    ///
    /// ```text
    /// repeat n times do B done          for i from a to b do B done
    ///   start = 0  stop = n               start = a  stop = b
    ///   go = program(i) do                go = program(i) do
    ///     if i < stop then                  if i <= stop then
    ///       _ = B  go(i + 1)                  _ = B  go(i + 1)
    ///     else () done done                 else () done done
    ///   go(start)                         go(start)
    /// ```
    ///
    /// A counter's literals take whichever of `Int` and `Float` the loop's use of it needs.
    #[inline(never)]
    pub(super) fn lower_loop(&mut self, pair: Node) -> Expr {
        let span = self.span_of(&pair);
        let rule = pair.rule();
        let mut inner = pair.children().filter(|p| {
            !matches!(
                p.rule(),
                Some(Rule::ForKw | Rule::FromKw | Rule::ToKw | Rule::InKw)
            )
        });
        if rule == Some(Rule::EachLoop) {
            let name_pair = required(inner.next(), "a `for` names its item");
            let list = self.lower_expr(required(inner.next(), "`in` is followed by a list"));
            return self.each_loop(span, &name_pair, list, inner.next());
        }
        let counter = (rule == Some(Rule::CountLoop))
            .then(|| required(inner.next(), "a `for` names its counter"));
        let (start, stop, compare) = if counter.is_some() {
            let start = self.lower_expr(required(inner.next(), "`from` is followed by a start"));
            let stop = self.lower_expr(required(inner.next(), "`to` is followed by an end"));
            (start, stop, BinOp::Lte)
        } else {
            let count = self.lower_expr(required(inner.next(), "`repeat` is followed by a count"));
            (self.node(span, ExprKind::Int(0)), count, BinOp::Lt)
        };
        self.counted_loop(span, counter.as_ref(), (start, stop, compare), inner.next())
    }

    pub(super) fn counted_loop(
        &mut self,
        span: Span,
        counter: Option<&Node>,
        (start, stop, compare): (Expr, Expr, BinOp),
        body: Option<Node>,
    ) -> Expr {
        self.known.loop_bounds.extend([start.id, stop.id]);
        let start_symbol = self.fresh_symbol();
        let stop_symbol = self.fresh_symbol();
        let go = self.fresh_symbol();
        self.names.scopes.push();
        let (i, i_name) = match counter {
            Some(name_pair) => (self.bind(name_pair.text()), name_pair.text()),
            None => (self.fresh_symbol(), LOOP_COUNTER_NAME),
        };
        let body = self.lower_loop_body(span, body);
        self.names.scopes.pop();

        let i_now = self.var_node(span, i, i_name);
        let stop_now = self.var_node(span, stop_symbol, LOOP_STOP_NAME);
        let in_range = self.node(
            span,
            ExprKind::Bin {
                op: compare,
                lhs: Box::new(i_now),
                rhs: Box::new(stop_now),
            },
        );
        let i_now = self.var_node(span, i, i_name);
        let one = self.node(span, ExprKind::Int(1));
        let next_i = self.node(
            span,
            ExprKind::Bin {
                op: BinOp::Add,
                lhs: Box::new(i_now),
                rhs: Box::new(one),
            },
        );
        let again = self.call_loop(span, go, next_i);
        let step = self.discard(span, body, again);
        let done = self.node(span, ExprKind::Unit);
        let looping = self.branch(span, in_range, step, done);

        let param = Param {
            symbol: i,
            name: i_name.into(),
            span,
        };
        let first = self.var_node(span, start_symbol, LOOP_START_NAME);
        let entry = self.call_loop(span, go, first);
        let run = self.bind_loop(span, (go, vec![param], looping), entry);
        let with_stop = self.let_node(span, (stop_symbol, LOOP_STOP_NAME), stop, run);
        self.let_node(span, (start_symbol, LOOP_START_NAME), start, with_stop)
    }

    pub(super) fn each_loop(
        &mut self,
        span: Span,
        name_pair: &Node,
        list: Expr,
        body: Option<Node>,
    ) -> Expr {
        let go = self.fresh_symbol();
        let remaining = self.fresh_symbol();
        let tail = self.fresh_symbol();
        self.names.scopes.push();
        let item = self.bind(name_pair.text());
        let body = self.lower_loop_body(span, body);
        self.names.scopes.pop();

        let tail_now = self.var_node(span, tail, LIST_NAME);
        let again = self.call_loop(span, go, tail_now);
        let step = self.discard(span, body, again);
        let param = |symbol, name: &str| Param {
            symbol,
            name: name.into(),
            span,
        };
        let link = MatchArm {
            pattern: Pattern {
                tag: "Link".into(),
                group: self.tags.list_group("Link"),
                span,
                payload: PatternPayload::Fields(vec![
                    ("0".into(), param(item, name_pair.text())),
                    ("1".into(), param(tail, LIST_NAME)),
                ]),
            },
            body: step,
        };
        let empty = MatchArm {
            pattern: Pattern {
                tag: "Empty".into(),
                group: self.tags.list_group("Empty"),
                span,
                payload: PatternPayload::None,
            },
            body: self.node(span, ExprKind::Unit),
        };
        let scrutinee = self.var_node(span, remaining, LIST_NAME);
        let walk = self.node(
            span,
            ExprKind::Match {
                scrutinee: Box::new(scrutinee),
                arms: vec![empty, link],
                else_branch: None,
            },
        );

        let entry = self.call_loop(span, go, list);
        self.bind_loop(span, (go, vec![param(remaining, LIST_NAME)], walk), entry)
    }

    pub(super) fn lower_loop_body(&mut self, span: Span, body: Option<Node>) -> Expr {
        let outer = std::mem::replace(&mut self.returns, tries::Returns::Loop);
        let lowered = match body {
            Some(body) => self.lower_expr(body),
            None => self.node(span, ExprKind::Unit),
        };
        self.returns = outer;
        lowered
    }

    pub(super) fn var_node(&mut self, span: Span, symbol: Symbol, name: &str) -> Expr {
        let name = name.into();
        self.node(span, ExprKind::Var { symbol, name })
    }

    pub(super) fn call_loop(&mut self, span: Span, go: Symbol, arg: Expr) -> Expr {
        let callee = self.var_node(span, go, LOOP_NAME);
        self.node(
            span,
            ExprKind::App {
                callee: Box::new(callee),
                args: vec![arg],
            },
        )
    }

    /// `go = program(params) do body done  rest`
    pub(super) fn bind_loop(
        &mut self,
        span: Span,
        (go, params, body): (Symbol, Vec<Param>, Expr),
        rest: Expr,
    ) -> Expr {
        if let ExprKind::App { callee, .. } = &rest.kind {
            self.known.loops.push((go, callee.id));
        }
        let func = self.node(
            span,
            ExprKind::Func {
                params,
                body: Box::new(body),
            },
        );
        self.let_node(span, (go, LOOP_NAME), func, rest)
    }

    pub(super) fn let_node(
        &mut self,
        span: Span,
        (symbol, name): (Symbol, &str),
        value: Expr,
        rest: Expr,
    ) -> Expr {
        self.node(
            span,
            ExprKind::Let {
                symbol,
                name: name.into(),
                value: Box::new(value),
                rest: Some(Box::new(rest)),
            },
        )
    }
}
