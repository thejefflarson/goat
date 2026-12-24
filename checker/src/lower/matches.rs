//! `match` expressions and the patterns of their arms.

use super::*;
use crate::invariant::required;

pub(super) fn is_list_arm(child: &Node) -> bool {
    child.is_rule(Rule::Arm)
        && child
            .clone()
            .children()
            .next()
            .is_some_and(|p| p.is_rule(Rule::ListPattern))
}

pub(super) fn is_literal_arm(child: &Node) -> bool {
    child.is_rule(Rule::Arm)
        && child
            .clone()
            .children()
            .next()
            .is_some_and(|p| p.is_rule(Rule::LiteralPattern))
}

/// `Int` and `Float` literals are both numbers, so they may share a `match`.
pub(super) fn scalar_kind(literal: &Expr) -> std::mem::Discriminant<ExprKind> {
    match literal.kind {
        ExprKind::Float(_) => std::mem::discriminant(&ExprKind::Int(0)),
        _ => std::mem::discriminant(&literal.kind),
    }
}

pub(crate) fn is_program_literal(expr: &Node) -> bool {
    let mut kids = expr.clone().children();
    matches!((kids.next(), kids.next()), (Some(p), None) if p.is_rule(Rule::Function))
}

impl Lower {
    pub(super) fn lower_match(&mut self, pair: Node) -> Expr {
        let span = self.span_of(&pair);
        let mut inner = pair.children();
        let scrutinee = self.lower_expr(required(inner.next(), "match has a scrutinee"));
        let children: Vec<Node> = inner.collect();
        if children.iter().any(is_list_arm) {
            return self.lower_list_match(span, scrutinee, children);
        }
        if children.iter().any(is_literal_arm) {
            return self.lower_literal_match(span, scrutinee, children);
        }
        if !children.iter().any(|child| child.is_rule(Rule::Arm)) {
            let message = if children.is_empty() {
                "a `match` needs at least one case"
            } else {
                "a `match` needs at least one case; the `else` alone gives the same value, so write it without the `match`"
            };
            self.diag.errors.push(GoatError::new(span, message));
        }
        let mut arms: Vec<MatchArm> = Vec::new();
        let mut else_branch = None;
        let mut first: Option<(String, Option<Arc<Group>>)> = None;
        for child in children {
            match child.rule() {
                Some(Rule::Arm) => {
                    let arm = self.lower_arm(child);
                    self.check_arm_group(&arm.pattern, &mut first);
                    arms.push(arm);
                }
                Some(Rule::Expr) => else_branch = Some(Box::new(self.lower_expr(child))),
                other => unreachable!("unexpected match child {other:?}"),
            }
        }
        if let (Some(else_expr), Some((_, Some(group)))) = (&else_branch, &first)
            && group
                .tags
                .iter()
                .all(|(tag, _)| arms.iter().any(|arm| arm.pattern.tag == *tag))
        {
            let message = match group.tags.as_slice() {
                [(only, _)] => format!("`else` can't happen here; `{only}` is the only tag"),
                _ => "`else` can't happen here; the arms already handle every tag".to_string(),
            };
            self.diag
                .warnings
                .push(GoatError::new(else_expr.span, message));
        }
        self.node(
            span,
            ExprKind::Match {
                scrutinee: Box::new(scrutinee),
                arms,
                else_branch,
            },
        )
    }

    /// A `match` whose arms are scalar literals becomes a chain of equality
    /// tests on the scrutinee, evaluated once:
    ///
    /// ```text
    /// match e do 0 then a  1 then b  else c done
    ///   v = e  if v == 0 then a else if v == 1 then b else c done done
    /// ```
    ///
    /// Number and string domains are infinite, so they need an `else`; a bool
    /// match naming both `true` and `false` doesn't, and its last arm is the
    /// fall-through.
    pub(super) fn lower_literal_match<'i>(
        &mut self,
        span: Span,
        scrutinee: Expr,
        children: Vec<Node<'i>>,
    ) -> Expr {
        if self.budget.depth + children.len() > MAX_DEPTH {
            self.diag.errors.push(GoatError::new(
                span,
                "`match` has too many arms to write out",
            ));
            return self.node(span, ExprKind::Unit);
        }
        let charged = children.len();
        self.budget.depth += charged;
        let mut rows: Vec<(Expr, Expr)> = Vec::new();
        let mut otherwise = None;
        for child in children {
            if child.is_rule(Rule::Expr) {
                otherwise = Some(self.lower_expr(child));
                continue;
            }
            let mut inner = child.children();
            let pattern = required(inner.next(), "an arm begins with a pattern");
            let body = required(inner.next(), "an arm has a body");
            let body = self.lower_expr(body);
            if !pattern.is_rule(Rule::LiteralPattern) {
                self.diag.errors.push(GoatError::new(
                    self.span_of(&pattern),
                    "a `match` can't mix literal patterns with tag or list patterns",
                ));
                continue;
            }
            let literal = required(pattern.first_child(), "a literal pattern");
            let literal = self.lower_primary(literal);
            if rows
                .first()
                .is_some_and(|(first, _)| scalar_kind(first) != scalar_kind(&literal))
            {
                self.diag.errors.push(GoatError::new(
                    literal.span,
                    "a `match` can't mix patterns of different types; every arm must match the same type",
                ));
                continue;
            }
            rows.push((literal, body));
        }
        self.budget.depth -= charged;

        let covers_bool = rows
            .iter()
            .any(|(l, _)| matches!(l.kind, ExprKind::Bool(true)))
            && rows
                .iter()
                .any(|(l, _)| matches!(l.kind, ExprKind::Bool(false)));
        let mut tail = match otherwise {
            Some(expr) => expr,
            None if covers_bool => required(rows.pop(), "both bool arms are present").1,
            None => {
                if !rows.is_empty() {
                    self.diag.errors.push(GoatError::new(
                        scrutinee.span,
                        "a `match` on values needs an `else` to cover every other value",
                    ));
                }
                return self.node(span, ExprKind::Unit);
            }
        };
        if rows.is_empty() {
            return tail;
        }

        let (source, bind) = match scrutinee.kind {
            ExprKind::Var { symbol, .. } => (symbol, None),
            _ => (self.fresh_symbol(), Some(scrutinee)),
        };
        let name: String = "match".into();
        let written = bind.as_ref().map(|value| value.span);
        for (literal, body) in rows.into_iter().rev() {
            let subject = self.node(
                literal.span,
                ExprKind::Var {
                    symbol: source,
                    name: name.clone(),
                },
            );
            if let Some(written) = written {
                self.known.stands_for.insert(subject.id, written);
            }
            let test = self.node(
                literal.span,
                ExprKind::Bin {
                    op: BinOp::Eq,
                    lhs: Box::new(subject),
                    rhs: Box::new(literal),
                },
            );
            tail = self.branch(span, test, body, tail);
        }
        match bind {
            Some(value) => self.node(
                span,
                ExprKind::Let {
                    symbol: source,
                    name,
                    value: Box::new(value),
                    rest: Some(Box::new(tail)),
                },
            ),
            None => tail,
        }
    }

    /// Every arm of a `match` names a tag of one group, the first arm's.
    pub(super) fn check_arm_group(
        &mut self,
        pattern: &Pattern,
        first: &mut Option<(String, Option<Arc<Group>>)>,
    ) {
        if !self.tags.by_name.contains_key(surface_name(&pattern.tag)) {
            return;
        }
        let Some((first_tag, first_group)) = first else {
            *first = Some((pattern.tag.clone(), pattern.group.clone()));
            return;
        };
        let same = match (&*first_group, &pattern.group) {
            (Some(a), Some(b)) => Arc::ptr_eq(a, b),
            (None, None) => true,
            _ => false,
        };
        // A program's tag beside the goat tags it replaced is the checker's to
        // explain, once it knows what the scrutinee is.
        let replaces = |tag: &str, other: &Option<Arc<Group>>| {
            let goats = surface_name(tag);
            goats != tag
                && other
                    .as_ref()
                    .is_some_and(|g| g.tags.iter().any(|(t, _)| t == goats))
        };
        let clash = replaces(&pattern.tag, first_group) || replaces(first_tag, &pattern.group);
        if !same && !clash {
            let written = surface_name(&pattern.tag).len();
            let tag_span = Span::new(pattern.span.start, pattern.span.start + written);
            self.diag.errors.push(GoatError::new(
                tag_span,
                format!(
                    "`{}` isn't in the same group as `{first_tag}`; a `match` takes the tags of one group",
                    pattern.tag
                ),
            ));
        }
    }

    pub(super) fn lower_arm(&mut self, pair: Node) -> MatchArm {
        let mut inner = pair.children();
        let pattern_pair = required(inner.next(), "an arm begins with a pattern");
        let body_pair = required(inner.next(), "an arm has a body");

        self.names.scopes.push();
        let pattern = self.lower_pattern(pattern_pair);
        let body = self.lower_expr(body_pair);
        self.names.scopes.pop();
        MatchArm { pattern, body }
    }

    pub(super) fn lower_pattern(&mut self, pair: Node) -> Pattern {
        let span = self.span_of(&pair);
        let mut inner = pair.children();
        let head = required(inner.next(), "a pattern begins with a tag name");
        let mut tag = head.text().to_string();
        let mut renamed = false;
        if let Some(now) = self.old_tag_name(&tag, self.span_of(&head)) {
            tag = now.to_string();
            renamed = true;
        } else if !self.tags.by_name.contains_key(&tag) {
            let hint = self
                .tags
                .similar(&tag)
                .map_or_else(String::new, |t| format!(", did you mean `{t}`?"));
            self.diag.errors.push(GoatError::new(
                self.span_of(&head),
                format!("unknown tag `{tag}`{hint}"),
            ));
        }
        let mut binders: Vec<Param> = Vec::new();
        for label in inner.flat_map(|labels| labels.children()) {
            let pspan = self.span_of(&label);
            let name = label.text().to_string();
            if binders.iter().any(|b| b.name == name) {
                self.diag.errors.push(GoatError::new(
                    pspan,
                    format!("duplicate binding `{name}` in pattern"),
                ));
            }
            let symbol = self.bind(&name);
            binders.push(Param {
                symbol,
                name,
                span: pspan,
            });
        }
        let payload = match binders.len() {
            0 if renamed => PatternPayload::None,
            1 if renamed => PatternPayload::Whole(binders.remove(0)),
            0 => {
                let head_span = self.span_of(&head);
                tags::check_not_bare(&self.tags, &mut self.diag, &tag, head_span);
                PatternPayload::None
            }
            1 => {
                tags::check_no_payload(&self.tags, &mut self.diag, &tag, span);
                PatternPayload::Whole(binders.remove(0))
            }
            _ => {
                tags::check_no_payload(&self.tags, &mut self.diag, &tag, span);
                PatternPayload::Fields(payload::positional(binders))
            }
        };
        let group = self.tags.by_name.get(&tag).cloned().flatten();
        Pattern {
            tag: self.tags.label(&tag),
            group,
            span,
            payload,
        }
    }
}
