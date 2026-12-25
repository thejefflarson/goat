//! Rewrite each `e?` to a `match` (ADR 0050, ADR 0051), once inference has said which of
//! `Option` and `Result` it takes, so that no later phase meets one.
//!
//! `e?; rest` becomes `match e do None then None, Some(v) then rest done`. Under a branch,
//! `rest` is wanted on more than one path, so it becomes a local function each path calls.

use crate::groups::components;
use crate::hir::walk::{for_each_child_mut, for_each_node};
use crate::hir::{Expr, ExprId, ExprKind, MatchArm, Param, Pattern, PatternPayload, Span, Symbol};
use crate::infer::Typed;
use crate::invariant::required;
use crate::lower::Known;
use crate::ty::{Scheme, Ty, Wrapper, field_of};
use std::collections::{HashMap, HashSet, VecDeque};

/// The name of a binding the rewrite introduces, which no source can spell.
const HIDDEN: &str = "@try";

type Continuation<'n> = dyn FnOnce(&mut Rewrite<'_>, Expr) -> Expr + 'n;

/// What to do with a value once it has been computed, inside a `program`.
enum Next<'n> {
    /// It is what the program answers.
    Answer,
    /// Hand it to the local function that holds the rest of the program.
    Join(Symbol, &'n Ty),
    Then(Box<Continuation<'n>>),
}

/// A `let` of a block, taken off its chain.
struct Link {
    id: ExprId,
    span: Span,
    symbol: Symbol,
    name: String,
    value: Expr,
}

pub(crate) fn rewrite(root: &mut Expr, typed: &mut Typed, known: &Known) {
    let mut any = false;
    let (mut id, mut symbol) = (0, 0);
    for_each_node(root, &mut |e| {
        any |= matches!(e.kind, ExprKind::Try(_));
        id = id.max(e.id);
        match &e.kind {
            ExprKind::Let { symbol: s, .. } | ExprKind::Var { symbol: s, .. } => {
                symbol = symbol.max(*s);
            }
            ExprKind::Func { params, .. } => {
                symbol = params.iter().fold(symbol, |most, p| most.max(p.symbol));
            }
            ExprKind::Match { arms, .. } => {
                for binder in arms.iter().flat_map(|a| a.pattern.payload.binders()) {
                    symbol = symbol.max(binder.symbol);
                }
            }
            _ => {}
        }
    });
    if !any {
        return;
    }
    let mut pass = Rewrite {
        typed,
        known,
        marked: HashSet::new(),
        next_id: id + 1,
        next_symbol: symbol + 1,
        answer: Ty::Unit,
    };
    pass.visit(root);
}

struct Rewrite<'a> {
    typed: &'a mut Typed,
    known: &'a Known,
    /// The nodes that hold a `?` of the program they are in.
    marked: HashSet<ExprId>,
    next_id: ExprId,
    next_symbol: Symbol,
    /// What the program being rewritten answers.
    answer: Ty,
}

impl Rewrite<'_> {
    /// Rewrite every program under `expr`, innermost first; whether `expr` holds a `?` for
    /// the program around it.
    fn visit(&mut self, expr: &mut Expr) -> bool {
        let mut chain = Vec::new();
        let mut holds = false;
        let mut cursor = expr;
        // A block is walked in a loop, so a long one costs no stack.
        while matches!(cursor.kind, ExprKind::Let { .. }) {
            let id = cursor.id;
            let ExprKind::Let { value, rest, .. } = &mut cursor.kind else {
                unreachable!("the loop matched a `let`");
            };
            chain.push((id, self.visit(value)));
            match rest {
                Some(rest) => cursor = rest,
                None => return self.mark_chain(chain, false),
            }
        }
        if let ExprKind::Func { body, .. } = &mut cursor.kind {
            if self.visit(body) {
                self.program(body);
            }
        } else {
            holds = matches!(cursor.kind, ExprKind::Try(_));
            for_each_child_mut(cursor, &mut |child| holds |= self.visit(child));
            if holds {
                self.marked.insert(cursor.id);
            }
        }
        self.mark_chain(chain, holds)
    }

    /// Mark each `let` that holds a `?` in its value or after it.
    fn mark_chain(&mut self, chain: Vec<(ExprId, bool)>, mut holds: bool) -> bool {
        for (id, value) in chain.into_iter().rev() {
            holds |= value;
            if holds {
                self.marked.insert(id);
            }
        }
        holds
    }

    fn program(&mut self, body: &mut Expr) {
        self.answer = self.ty_of(body.id);
        let unit = Expr {
            id: body.id,
            span: body.span,
            kind: ExprKind::Unit,
        };
        let taken = std::mem::replace(body, unit);
        *body = self.go(taken, Next::Answer);
    }

    fn ty_of(&self, id: ExprId) -> Ty {
        required(self.typed.node_types.get(&id), "inference types every node").clone()
    }

    fn holds(&self, expr: &Expr) -> bool {
        self.marked.contains(&expr.id)
    }

    fn node(&mut self, span: Span, ty: Ty, kind: ExprKind) -> Expr {
        let id = self.next_id;
        self.next_id += 1;
        self.typed.node_types.insert(id, ty);
        Expr { id, span, kind }
    }

    /// A node whose value is the program's answer.
    fn answering(&mut self, span: Span, kind: ExprKind) -> Expr {
        let answer = self.answer.clone();
        self.node(span, answer, kind)
    }

    fn symbol(&mut self) -> Symbol {
        let symbol = self.next_symbol;
        self.next_symbol += 1;
        symbol
    }

    fn var(&mut self, span: Span, symbol: Symbol, ty: Ty) -> Expr {
        let name = HIDDEN.to_string();
        self.node(span, ty, ExprKind::Var { symbol, name })
    }

    /// `symbol = value rest`
    fn bind(&mut self, span: Span, symbol: Symbol, value: Expr, rest: Expr) -> Expr {
        let scheme = Scheme::mono(self.ty_of(value.id));
        self.typed.schemes.entry(symbol).or_insert(scheme);
        self.answering(
            span,
            ExprKind::Let {
                symbol,
                name: HIDDEN.to_string(),
                value: Box::new(value),
                rest: Some(Box::new(rest)),
            },
        )
    }

    fn then(&mut self, next: Next<'_>, value: Expr) -> Expr {
        match next {
            Next::Answer => value,
            Next::Join(join, ty) => {
                let span = value.span;
                let callee = self.var(span, join, ty.clone());
                self.answering(
                    span,
                    ExprKind::App {
                        callee: Box::new(callee),
                        args: vec![value],
                    },
                )
            }
            Next::Then(then) => then(self, value),
        }
    }

    /// `expr` followed by `next`.
    fn go(&mut self, mut expr: Expr, next: Next<'_>) -> Expr {
        if !self.holds(&expr) {
            return self.then(next, expr);
        }
        let (id, span) = (expr.id, expr.span);
        match std::mem::replace(&mut expr.kind, ExprKind::Unit) {
            ExprKind::Try(operand) => {
                let taken = self.ty_of(operand.id);
                let value = self.ty_of(id);
                self.go(
                    *operand,
                    Next::Then(Box::new(move |pass, operand| {
                        pass.take(span, operand, (&taken, value), next)
                    })),
                )
            }
            kind @ ExprKind::Let { .. } => {
                expr.kind = kind;
                self.block(expr, next)
            }
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let value = self.ty_of(id);
                self.go(
                    *cond,
                    Next::Then(Box::new(move |pass, cond| {
                        let branches = pass.holds(&then_branch)
                            || else_branch.as_ref().is_some_and(|e| pass.holds(e));
                        if !branches {
                            expr.kind = ExprKind::If {
                                cond: Box::new(cond),
                                then_branch,
                                else_branch,
                            };
                            return pass.then(next, expr);
                        }
                        pass.branching(span, value, next, |pass, first, second| {
                            let then_branch = pass.go(*then_branch, first);
                            let otherwise = match else_branch {
                                Some(otherwise) => *otherwise,
                                None => pass.node(span, Ty::Unit, ExprKind::Unit),
                            };
                            let otherwise = pass.go(otherwise, second);
                            pass.answering(
                                span,
                                ExprKind::If {
                                    cond: Box::new(cond),
                                    then_branch: Box::new(then_branch),
                                    else_branch: Some(Box::new(otherwise)),
                                },
                            )
                        })
                    })),
                )
            }
            ExprKind::And { lhs, rhs } => self.logic(expr, span, (*lhs, *rhs), true, next),
            ExprKind::Or { lhs, rhs } => self.logic(expr, span, (*lhs, *rhs), false, next),
            ExprKind::Match {
                scrutinee,
                mut arms,
                else_branch,
            } => {
                let value = self.ty_of(id);
                self.go(
                    *scrutinee,
                    Next::Then(Box::new(move |pass, scrutinee| {
                        let branches = arms.iter().any(|arm| pass.holds(&arm.body))
                            || else_branch.as_ref().is_some_and(|e| pass.holds(e));
                        if !branches {
                            expr.kind = ExprKind::Match {
                                scrutinee: Box::new(scrutinee),
                                arms,
                                else_branch,
                            };
                            return pass.then(next, expr);
                        }
                        pass.branching_each(span, value, next, |pass, paths| {
                            for arm in &mut arms {
                                let unit = pass.node(span, Ty::Unit, ExprKind::Unit);
                                let body = std::mem::replace(&mut arm.body, unit);
                                arm.body = pass.go(body, paths.next());
                            }
                            let else_branch =
                                else_branch.map(|e| Box::new(pass.go(*e, paths.next())));
                            pass.answering(
                                span,
                                ExprKind::Match {
                                    scrutinee: Box::new(scrutinee),
                                    arms,
                                    else_branch,
                                },
                            )
                        })
                    })),
                )
            }
            kind => {
                expr.kind = kind;
                self.strict(expr, next)
            }
        }
    }

    /// `match operand do None then None, Some(v) then next(v) done`, or the same for a
    /// result, whose `Err` is handed back with what it holds.
    fn take(
        &mut self,
        span: Span,
        operand: Expr,
        (taken, value): (&Ty, Ty),
        next: Next<'_>,
    ) -> Expr {
        let Ty::Variant(row) = taken.unfold_head() else {
            unreachable!("inference made a `?` operand an option or a result");
        };
        let kind = required(Wrapper::of(&row), "a `?` operand is one of goat's two");
        let (group, success, failure) = match kind {
            Wrapper::Option => (&self.known.option, "Some", "None"),
            Wrapper::Result => (&self.known.result, "Ok", "Err"),
        };
        let group = required(
            group.clone(),
            "a `?` was inferred against the prelude's groups",
        );
        let answer = self.answer.clone();

        let held = self.symbol();
        self.typed.binder_types.insert(held, value.clone());
        let got = self.var(span, held, value);
        let rest = self.then(next, got);

        let (pattern, payload) = match kind {
            Wrapper::Option => (PatternPayload::None, None),
            Wrapper::Result => {
                let why = self.symbol();
                let ty = required(field_of(&row, "Err"), "a result has an `Err`").clone();
                self.typed.binder_types.insert(why, ty.clone());
                let binder = Param {
                    symbol: why,
                    name: HIDDEN.to_string(),
                    span,
                };
                (
                    PatternPayload::Whole(binder),
                    Some(Box::new(self.var(span, why, ty))),
                )
            }
        };
        let handed_back = self.node(
            span,
            answer,
            ExprKind::Tag {
                name: failure.to_string(),
                payload,
                group: Some(group.clone()),
            },
        );
        let arm = |tag: &str, payload, body| MatchArm {
            pattern: Pattern {
                tag: tag.to_string(),
                group: Some(group.clone()),
                span,
                payload,
            },
            body,
        };
        let held = Param {
            symbol: held,
            name: HIDDEN.to_string(),
            span,
        };
        let arms = vec![
            arm(failure, pattern, handed_back),
            arm(success, PatternPayload::Whole(held), rest),
        ];
        self.answering(
            span,
            ExprKind::Match {
                scrutinee: Box::new(operand),
                arms,
                else_branch: None,
            },
        )
    }

    /// `lhs and rhs`, or `lhs or rhs`; `expr` is the node emptied of them.
    fn logic(
        &mut self,
        mut expr: Expr,
        span: Span,
        (lhs, rhs): (Expr, Expr),
        and: bool,
        next: Next<'_>,
    ) -> Expr {
        self.go(
            lhs,
            Next::Then(Box::new(move |pass, lhs| {
                if !pass.holds(&rhs) {
                    let (lhs, rhs) = (Box::new(lhs), Box::new(rhs));
                    expr.kind = match and {
                        true => ExprKind::And { lhs, rhs },
                        false => ExprKind::Or { lhs, rhs },
                    };
                    return pass.then(next, expr);
                }
                pass.branching(span, Ty::Bool, next, |pass, evaluated, skipped| {
                    let rhs = pass.go(rhs, evaluated);
                    let settled = pass.node(span, Ty::Bool, ExprKind::Bool(!and));
                    let settled = pass.then(skipped, settled);
                    let (then_branch, else_branch) = match and {
                        true => (rhs, settled),
                        false => (settled, rhs),
                    };
                    pass.answering(
                        span,
                        ExprKind::If {
                            cond: Box::new(lhs),
                            then_branch: Box::new(then_branch),
                            else_branch: Some(Box::new(else_branch)),
                        },
                    )
                })
            })),
        )
    }

    fn branching(
        &mut self,
        span: Span,
        value: Ty,
        next: Next<'_>,
        build: impl FnOnce(&mut Self, Next<'_>, Next<'_>) -> Expr,
    ) -> Expr {
        self.branching_each(span, value, next, |pass, paths| {
            build(pass, paths.next(), paths.next())
        })
    }

    /// Build a choice whose branches each go on to `next`, which is put in a local function
    /// of the choice's `value` unless it is nothing or already one.
    fn branching_each(
        &mut self,
        span: Span,
        value: Ty,
        next: Next<'_>,
        build: impl FnOnce(&mut Self, &Paths<'_>) -> Expr,
    ) -> Expr {
        match next {
            Next::Answer => build(self, &Paths(None)),
            Next::Join(join, ty) => build(self, &Paths(Some((join, ty)))),
            Next::Then(then) => {
                let taken = self.symbol();
                let got = self.var(span, taken, value.clone());
                let body = then(self, got);
                let ty = Ty::func(vec![value], self.answer.clone());
                let param = Param {
                    symbol: taken,
                    name: HIDDEN.to_string(),
                    span,
                };
                let function = self.node(
                    span,
                    ty.clone(),
                    ExprKind::Func {
                        params: vec![param],
                        body: Box::new(body),
                    },
                );
                let join = self.symbol();
                let chosen = build(self, &Paths(Some((join, &ty))));
                self.bind(span, join, function, chosen)
            }
        }
    }

    /// An expression that evaluates all its parts, left to right.
    fn strict(&mut self, mut expr: Expr, next: Next<'_>) -> Expr {
        let mut parts = VecDeque::new();
        for_each_child_mut(&mut expr, &mut |child| {
            let hole = Expr {
                id: child.id,
                span: child.span,
                kind: ExprKind::Unit,
            };
            parts.push_back(std::mem::replace(child, hole));
        });
        self.parts(expr, parts, Vec::new(), next)
    }

    /// Evaluate `parts`, then put the values back into `expr`. A part that runs before a `?`
    /// is named first, so it still runs when the `?` hands a failure back.
    fn parts(
        &mut self,
        mut expr: Expr,
        mut parts: VecDeque<Expr>,
        mut done: Vec<Expr>,
        next: Next<'_>,
    ) -> Expr {
        let Some(part) = parts.pop_front() else {
            let mut done = done.into_iter();
            for_each_child_mut(&mut expr, &mut |child| {
                *child = required(done.next(), "one value for each part");
            });
            return self.then(next, expr);
        };
        let later = parts.iter().any(|p| self.holds(p));
        self.go(
            part,
            Next::Then(Box::new(move |pass, value| {
                if !later || is_inert(&value) {
                    done.push(value);
                    return pass.parts(expr, parts, done, next);
                }
                let (span, ty) = (value.span, pass.ty_of(value.id));
                let symbol = pass.symbol();
                done.push(pass.var(span, symbol, ty));
                let rest = pass.parts(expr, parts, done, next);
                pass.bind(span, symbol, value, rest)
            })),
        )
    }

    /// A chain of `let`s that holds a `?`.
    fn block(&mut self, first: Expr, next: Next<'_>) -> Expr {
        let ty = self.ty_of(first.id);
        let mut links = Vec::new();
        let mut cursor = Some(first);
        let mut tail = None;
        while let Some(mut expr) = cursor.take() {
            match std::mem::replace(&mut expr.kind, ExprKind::Unit) {
                ExprKind::Let {
                    symbol,
                    name,
                    value,
                    rest,
                } => {
                    cursor = rest.map(|rest| *rest);
                    links.push(Link {
                        id: expr.id,
                        span: expr.span,
                        symbol,
                        name,
                        value: *value,
                    });
                }
                kind => {
                    expr.kind = kind;
                    tail = Some(expr);
                }
            }
        }
        let tail = tail.unwrap_or_else(|| {
            let last = required(links.last(), "a chain has a link");
            let (span, symbol, name) = (last.span, last.symbol, last.name.clone());
            self.node(span, ty, ExprKind::Var { symbol, name })
        });
        let links = functions_first(links);
        self.links(links, tail, next)
    }

    fn links(&mut self, mut links: VecDeque<Link>, tail: Expr, next: Next<'_>) -> Expr {
        let mut before = Vec::new();
        while let Some(link) = links.pop_front() {
            if !self.holds(&link.value) {
                before.push(link);
                continue;
            }
            let Link {
                id,
                span,
                symbol,
                name,
                value,
            } = link;
            let inner = self.go(
                value,
                Next::Then(Box::new(move |pass, value| {
                    let rest = pass.links(links, tail, next);
                    pass.relink(
                        Link {
                            id,
                            span,
                            symbol,
                            name,
                            value,
                        },
                        rest,
                    )
                })),
            );
            return self.wrap(before, inner);
        }
        let tail = self.go(tail, next);
        self.wrap(before, tail)
    }

    fn wrap(&mut self, links: Vec<Link>, inner: Expr) -> Expr {
        links
            .into_iter()
            .rev()
            .fold(inner, |rest, link| self.relink(link, rest))
    }

    fn relink(&mut self, link: Link, rest: Expr) -> Expr {
        let answer = self.answer.clone();
        self.typed.node_types.insert(link.id, answer);
        Expr {
            id: link.id,
            span: link.span,
            kind: ExprKind::Let {
                symbol: link.symbol,
                name: link.name,
                value: Box::new(link.value),
                rest: Some(Box::new(rest)),
            },
        }
    }
}

/// The local function the branches of one choice go on to, if any.
struct Paths<'t>(Option<(Symbol, &'t Ty)>);

impl Paths<'_> {
    fn next(&self) -> Next<'_> {
        match self.0 {
            Some((join, ty)) => Next::Join(join, ty),
            None => Next::Answer,
        }
    }
}

/// Whether evaluating `expr` does nothing and cannot stop the program.
fn is_inert(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Unit
        | ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Str(_)
        | ExprKind::Bool(_)
        | ExprKind::Var { .. }
        | ExprKind::Builtin(_)
        | ExprKind::Func { .. } => true,
        ExprKind::Field { record, .. } => is_inert(record),
        _ => false,
    }
}

/// `links` with each function as early as what it mentions allows. A function may be used
/// by a binding written above it, and the rest of a block can move into a `match` arm, so
/// each must stand where every use is still inside its scope.
fn functions_first(links: Vec<Link>) -> VecDeque<Link> {
    let is_function = |link: &Link| {
        matches!(
            link.value.kind,
            ExprKind::Func { .. } | ExprKind::Foreign { .. }
        )
    };
    let index: HashMap<Symbol, usize> = links
        .iter()
        .enumerate()
        .map(|(at, link)| (link.symbol, at))
        .collect();
    let mentions: Vec<Vec<usize>> = links
        .iter()
        .map(|link| {
            let mut found = Vec::new();
            if is_function(link) {
                for_each_node(&link.value, &mut |e| {
                    if let ExprKind::Var { symbol, .. } = &e.kind
                        && let Some(&at) = index.get(symbol)
                    {
                        found.push(at);
                    }
                });
            }
            found
        })
        .collect();
    // Where each link goes: just after the value at this position, `None` for the front.
    let mut after: Vec<Option<usize>> = (0..links.len())
        .map(|at| (!is_function(&links[at])).then_some(at))
        .collect();
    for group in components(&mentions) {
        if !is_function(&links[group[0]]) {
            continue;
        }
        let latest = group
            .iter()
            .flat_map(|&member| &mentions[member])
            .filter_map(|&used| after[used])
            .max();
        for member in group {
            after[member] = latest;
        }
    }
    let mut placed: Vec<((Option<usize>, bool), Link)> = links
        .into_iter()
        .zip(after)
        .map(|(link, after)| ((after, is_function(&link)), link))
        .collect();
    placed.sort_by_key(|(key, _)| *key);
    placed.into_iter().map(|(_, link)| link).collect()
}
