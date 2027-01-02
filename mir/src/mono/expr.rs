use super::specialize::variable_value;
use super::{FnCx, Mono, field_index, payload_fields, positional_fields, widen};
use crate::canon::{canonical, ground_fields};
use crate::mir::{
    Callee, CmpOp, Const, Expr, FloatOp, HeapKind, INT_OVERFLOW, Local, MTy, WAITING_FOR_A_MESSAGE,
};
use goat_checker::Target;
use goat_checker::hir::{self, BinOp, Builtin, ExprId, ExprKind, Param, PatternPayload, Span};
use goat_checker::lower::payload;
use goat_checker::ty::Ty;

impl Mono<'_> {
    #[inline(never)]
    fn if_(
        &mut self,
        cx: &mut FnCx,
        id: ExprId,
        (cond, then_branch, else_branch): (&hir::Expr, &hir::Expr, Option<&hir::Expr>),
        tail: bool,
    ) -> Expr {
        let result = self.src.node_ty(cx, id);
        Expr::If(
            Box::new(self.expr(cx, cond, false)),
            Box::new(self.branch(cx, then_branch, &result, tail)),
            Box::new(match else_branch {
                Some(e) => self.branch(cx, e, &result, tail),
                None => Expr::Const(Const::Unit),
            }),
        )
    }

    /// A branch of an `if` or `match`, or a tag argument, whose result is `result`, widened when
    /// the branch is an `Int` and the result a `Float`. A converted branch is
    /// not a tail call, since the conversion runs after it.
    #[inline(never)]
    fn branch(&mut self, cx: &mut FnCx, branch: &hir::Expr, result: &Ty, tail: bool) -> Expr {
        if *result != Ty::Float {
            return self.expr(cx, branch, tail);
        }
        let ty = self.src.node_ty(cx, branch.id);
        let widens = ty == Ty::Int;
        let value = self.expr(cx, branch, tail && !widens);
        if widens { widen(value, &ty) } else { value }
    }

    /// `arg` lowered, widened when the parameter it is passed to is a `Float`.
    #[inline(never)]
    pub(super) fn argument(&mut self, cx: &mut FnCx, arg: &hir::Expr, float_param: bool) -> Expr {
        let value = self.expr(cx, arg, false);
        if !float_param {
            return value;
        }
        let ty = self.src.node_ty(cx, arg.id);
        widen(value, &ty)
    }

    /// The chain of `Let`s from `first`, lowered in a loop so a long block
    /// costs no stack.
    fn let_chain(&mut self, cx: &mut FnCx, first: &hir::Expr, tail: bool) -> Expr {
        let mut bound = Vec::new();
        let mut cursor = first;
        let body = loop {
            let ExprKind::Let {
                symbol,
                value,
                rest,
                ..
            } = &cursor.kind
            else {
                break self.expr(cx, cursor, tail);
            };
            let is_func = matches!(value.kind, ExprKind::Func { .. });
            if is_func || matches!(value.kind, ExprKind::Foreign { .. }) {
                match rest {
                    Some(rest) => cursor = rest,
                    None if is_func => {
                        break self.closure_value(cx, Target::Named(*symbol), value);
                    }
                    None => break self.foreign_value(cx, *symbol, value.id),
                }
                continue;
            }
            if self.src.values.contains_key(symbol) {
                match rest {
                    Some(rest) => cursor = rest,
                    None => break self.expr(cx, value, tail),
                }
                continue;
            }
            let ty = self.node_mty(cx, value.id);
            let value = self.expr(cx, value, false);
            let local = cx.fresh(ty);
            cx.locals.insert(*symbol, local);
            bound.push((local, value));
            match rest {
                Some(rest) => cursor = rest,
                None => break Expr::Local(local),
            }
        };
        Expr::lets(bound, body)
    }

    pub(super) fn expr(&mut self, cx: &mut FnCx, e: &hir::Expr, tail: bool) -> Expr {
        match &e.kind {
            ExprKind::Unit => Expr::Const(Const::Unit),
            ExprKind::Int(n) => {
                let ty = self.src.node_ty(cx, e.id);
                if ty == Ty::Float {
                    Expr::Const(Const::Float(*n as f64))
                } else if self.src.profile.fits_int(*n) {
                    Expr::Const(Const::Int(*n))
                } else {
                    Expr::Trap(INT_OVERFLOW.into())
                }
            }
            ExprKind::Float(x) => Expr::Const(Const::Float(*x)),
            ExprKind::Bool(b) => Expr::Const(Const::Bool(*b)),
            ExprKind::Var { symbol, .. } if self.src.foreign.contains_key(symbol) => {
                self.foreign_value(cx, *symbol, e.id)
            }
            ExprKind::Var { symbol, .. } => {
                let function = Target::Named(*symbol);
                match cx.self_env {
                    Some((me, env)) if me == *symbol => Expr::Local(env),
                    _ if self.src.lambdas.contains_key(&function) => {
                        self.closure_value(cx, function, e)
                    }
                    _ if self.src.values.contains_key(symbol) => self.rematerialize(cx, *symbol, e),
                    _ => variable_value(cx, *symbol),
                }
            }
            ExprKind::App { callee, args } => self.app(cx, e.span, callee, args, tail),
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => self.if_(cx, e.id, (cond, then_branch, else_branch.as_deref()), tail),
            ExprKind::And { lhs, rhs } => Expr::If(
                Box::new(self.expr(cx, lhs, false)),
                Box::new(self.expr(cx, rhs, tail)),
                Box::new(Expr::Const(Const::Bool(false))),
            ),
            ExprKind::Or { lhs, rhs } => Expr::If(
                Box::new(self.expr(cx, lhs, false)),
                Box::new(Expr::Const(Const::Bool(true))),
                Box::new(self.expr(cx, rhs, tail)),
            ),
            ExprKind::Not(operand) => Self::not(self.expr(cx, operand, false)),
            ExprKind::Try(_) => unreachable!("the checker rewrites `?` to a `match`"),
            ExprKind::Let { .. } => self.let_chain(cx, e, tail),
            ExprKind::Bin { op, lhs, rhs } => {
                let a = Box::new(self.expr(cx, lhs, false));
                let b = Box::new(self.expr(cx, rhs, false));
                self.bin(cx, (*op, e.span, e.id), (lhs, rhs), (a, b), tail)
            }
            ExprKind::Foreign { .. } => {
                unreachable!("a foreign function is only a declaration's value")
            }
            ExprKind::Builtin(Builtin::Trap) => unreachable!("the checker rejects a bare `trap`"),
            ExprKind::Builtin(builtin) => self.builtin_value(cx, *builtin, e),
            ExprKind::Trap(message) => {
                let message = if message == WAITING_FOR_A_MESSAGE {
                    self.src.waiting
                } else {
                    message
                };
                let trap = Expr::Trap(message.to_string());
                if e.span.in_prelude() {
                    trap
                } else {
                    at_site(cx, e.span, trap)
                }
            }
            ExprKind::TrapText(message) => {
                let message = self.expr(cx, message, false);
                let text = cx.fresh(MTy::Ptr(HeapKind::Str));
                let trap = Expr::TrapText(text);
                let trap = if e.span.in_prelude() {
                    trap
                } else {
                    at_site(cx, e.span, trap)
                };
                Expr::Let(text, Box::new(message), Box::new(trap))
            }
            ExprKind::Func { .. } => self.closure_value(cx, Target::Anon(e.id), e),
            ExprKind::Str(s) => Expr::StrLit(self.layouts.intern(s)),
            ExprKind::Record { fields } => {
                let ty = self.src.node_ty(cx, e.id);
                let layout = self.record_layout(&ty);
                let mut order: Vec<_> = fields.iter().collect();
                order.sort_by(|a, b| a.0.cmp(&b.0));
                let values = order
                    .into_iter()
                    .map(|(_, v)| self.expr(cx, v, false))
                    .collect();
                Expr::AllocRecord(layout, values)
            }
            ExprKind::Tag { name, payload, .. } => self.tag(cx, e, name, payload.as_deref()),
            ExprKind::Match {
                scrutinee,
                arms,
                else_branch,
            } => self.match_(cx, e.id, (scrutinee, arms, else_branch.as_deref()), tail),
            ExprKind::Field { record, label } => {
                let ty = self.src.node_ty(cx, record.id);
                let Ty::Record(row) = ty.unfold_head() else {
                    unreachable!("field access on a non-record");
                };
                let index = field_index(&row, label);
                self.with_record(cx, record, |_, _, local| Expr::Field(local, index))
            }
            ExprKind::Spread { base, fields } => self.spread(cx, e, base, fields),
            ExprKind::Restrict { record, .. } => {
                let source_ty = self.src.node_ty(cx, record.id);
                let ty = self.src.node_ty(cx, e.id);
                let (Ty::Record(source_row), Ty::Record(row)) =
                    (source_ty.unfold_head(), ty.unfold_head())
                else {
                    unreachable!("restriction of a non-record");
                };
                let layout = self.record_layout(&ty);
                self.with_record(cx, record, |_, _, local| {
                    let values = ground_fields(&row)
                        .map(|(label, _)| Expr::Field(local, field_index(&source_row, label)))
                        .collect();
                    Expr::AllocRecord(layout, values)
                })
            }
        }
    }

    /// `{...base, label: value, ...}`. A result of the base's own layout moves
    /// the base into `ReuseRecord`; one that adds or retypes a field allocates.
    #[inline(never)]
    fn spread(
        &mut self,
        cx: &mut FnCx,
        e: &hir::Expr,
        base: &hir::Expr,
        fields: &[(String, hir::Expr)],
    ) -> Expr {
        let base_ty = self.src.node_ty(cx, base.id);
        let ty = self.src.node_ty(cx, e.id);
        let (Ty::Record(base_row), Ty::Record(row)) = (base_ty.unfold_head(), ty.unfold_head())
        else {
            unreachable!("spread of a non-record");
        };
        let layout = self.record_layout(&ty);
        let reuses = self.lower_ty(&base_ty) == MTy::Ptr(HeapKind::Record(layout));
        self.with_record(cx, base, |m, cx, local| {
            let values = ground_fields(&row)
                .map(|(label, _)| match fields.iter().find(|(l, _)| l == label) {
                    Some((_, value)) => m.expr(cx, value, false),
                    None => Expr::Field(local, field_index(&base_row, label)),
                })
                .collect();
            if reuses {
                Expr::ReuseRecord(local, layout, values)
            } else {
                Expr::AllocRecord(layout, values)
            }
        })
    }

    /// `lhs op rhs` given the lowered operands, over the types the checker gave
    /// them. An `Int` beside a `Float` is widened first, and `/` reads both as
    /// `Float`. Called after the operands are lowered, not around them, so it
    /// adds nothing to the stack depth of a long chain of operators.
    #[inline(never)]
    fn bin(
        &mut self,
        cx: &mut FnCx,
        (op, span, id): (BinOp, Span, ExprId),
        (lhs, rhs): (&hir::Expr, &hir::Expr),
        (a, b): (Box<Expr>, Box<Expr>),
        tail: bool,
    ) -> Expr {
        let lhs_ty = self.src.node_ty(cx, lhs.id);
        let rhs_ty = self.src.node_ty(cx, rhs.id);
        let scalars = [&lhs_ty, &rhs_ty]
            .iter()
            .all(|ty| matches!(ty, Ty::Int | Ty::Float));
        // An arithmetic result the checker made a `Float` (a later use joined
        // it with one) is computed on `Float` operands, whatever they were.
        let result_widens = scalars
            && lhs_ty == Ty::Int
            && rhs_ty == Ty::Int
            && matches!(
                op,
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::FloorDiv | BinOp::Mod
            )
            && self.src.node_ty(cx, id) == Ty::Float;
        let (operand_ty, a, b) =
            if scalars && (lhs_ty != rhs_ty || op == BinOp::Div || result_widens) {
                (Ty::Float, widen(*a, &lhs_ty), widen(*b, &rhs_ty))
            } else {
                (lhs_ty, *a, *b)
            };
        match op {
            BinOp::Add => self
                .deriver()
                .arith(cx, Some(span), FloatOp::Add, &operand_ty, (a, b)),
            BinOp::Sub => self
                .deriver()
                .arith(cx, Some(span), FloatOp::Sub, &operand_ty, (a, b)),
            BinOp::Mul => self
                .deriver()
                .arith(cx, Some(span), FloatOp::Mul, &operand_ty, (a, b)),
            BinOp::Div => self
                .deriver()
                .arith(cx, Some(span), FloatOp::Div, &operand_ty, (a, b)),
            BinOp::FloorDiv => {
                self.deriver()
                    .arith(cx, Some(span), FloatOp::FloorDiv, &operand_ty, (a, b))
            }
            BinOp::Mod => self
                .deriver()
                .arith(cx, Some(span), FloatOp::Mod, &operand_ty, (a, b)),
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte => {
                self.comparison(cx, (op, span), &operand_ty, (a, b), tail)
            }
        }
    }

    /// A comparison of two values. One of records or variants recurses, so it
    /// can run out of stack on a deeply nested value; the site is set after
    /// both operands run so the stop is blamed on this comparison.
    fn comparison(
        &mut self,
        cx: &mut FnCx,
        (op, span): (BinOp, Span),
        ty: &Ty,
        (a, b): (Expr, Expr),
        tail: bool,
    ) -> Expr {
        let nested = matches!(ty.unfold_head(), Ty::Record(_) | Ty::Variant(_));
        if !nested || span.in_prelude() {
            return self.compare_with(cx, op, ty, (a, b), tail);
        }
        let mty = self.lower_ty(&canonical(ty));
        let (x, y) = (cx.fresh(mty), cx.fresh(mty));
        let test = self.compare_with(cx, op, ty, (Expr::Local(x), Expr::Local(y)), tail);
        let blamed = at_site(cx, span, test);
        Expr::Let(
            x,
            Box::new(a),
            Box::new(Expr::Let(y, Box::new(b), Box::new(blamed))),
        )
    }

    fn compare_with(
        &mut self,
        cx: &mut FnCx,
        op: BinOp,
        ty: &Ty,
        (a, b): (Expr, Expr),
        tail: bool,
    ) -> Expr {
        match op {
            BinOp::Eq => self.deriver().equal(cx, ty, a, b, tail),
            BinOp::Ne => Self::not(self.deriver().equal(cx, ty, a, b, false)),
            BinOp::Lt => self.deriver().order(cx, CmpOp::Lt, ty, a, b),
            BinOp::Lte => self.deriver().order(cx, CmpOp::Le, ty, a, b),
            BinOp::Gt => self.deriver().order(cx, CmpOp::Gt, ty, a, b),
            BinOp::Gte => self.deriver().order(cx, CmpOp::Ge, ty, a, b),
            _ => unreachable!("only comparisons reach compare_with"),
        }
    }

    /// A builtin used as a value: a closure over the function that does what
    /// a call does.
    #[inline(never)]
    fn builtin_value(&mut self, cx: &FnCx, builtin: Builtin, e: &hir::Expr) -> Expr {
        let ty = self.src.node_ty(cx, e.id);
        let Ty::Func(args, ret) = &ty else {
            unreachable!("a builtin has a function type");
        };
        let target = match builtin {
            Builtin::Describe => {
                self.value_ty.get_or_insert_with(|| (**ret).clone());
                self.deriver().describe_fn(&args[0])
            }
            Builtin::Channel | Builtin::BoundedChannel | Builtin::Spawn => {
                self.task_fn(builtin, &ty, e.span)
            }
            _ => self.deriver().write_fn(builtin),
        };
        self.closure_of(target, &ty)
    }

    /// A call of a builtin other than `trap`, which lowering made its own node.
    fn builtin_call(
        &mut self,
        cx: &mut FnCx,
        (builtin, callee): (Builtin, &hir::Expr),
        args: &[hir::Expr],
        tail: bool,
    ) -> Expr {
        let mut values: Vec<Expr> = args.iter().map(|a| self.expr(cx, a, false)).collect();
        if matches!(
            builtin,
            Builtin::Channel | Builtin::BoundedChannel | Builtin::Spawn
        ) {
            let ty = self.src.node_ty(cx, callee.id);
            let make = self.task_fn(builtin, &ty, callee.span);
            return if tail {
                Expr::TailCall(Callee::Direct(make), values)
            } else {
                Expr::CallDirect(make, values)
            };
        }
        if builtin != Builtin::Describe {
            return self.deriver().write_builtin(cx, builtin, values);
        }
        if let Ty::Func(_, ret) = self.src.node_ty(cx, callee.id) {
            self.value_ty.get_or_insert_with(|| (*ret).clone());
        }
        let ty = self.src.node_ty(cx, args[0].id);
        let value = values.pop().expect("describe takes one argument");
        let describe = self.deriver().describe_fn(&ty);
        if tail {
            Expr::TailCall(Callee::Direct(describe), vec![value])
        } else {
            Expr::CallDirect(describe, vec![value])
        }
    }

    /// `write_value(describe(x), nested, [])` with a literal `nested`, written
    /// by the derived writer of `x`'s type instead: the same text, without
    /// building the `Value` tree. The prelude's definition is the meaning; this
    /// is only how it runs.
    fn fused_write(
        &mut self,
        cx: &mut FnCx,
        callee: &hir::Expr,
        args: &[hir::Expr],
    ) -> Option<Expr> {
        let ExprKind::Var { symbol, .. } = &callee.kind else {
            return None;
        };
        if !self.src.fuse || self.src.write_value != Some(*symbol) {
            return None;
        }
        let [value, nested, closers] = args else {
            return None;
        };
        let (
            ExprKind::Bool(nested),
            ExprKind::Tag {
                name,
                payload: None,
                ..
            },
        ) = (&nested.kind, &closers.kind)
        else {
            return None;
        };
        let ExprKind::App {
            callee: describe,
            args: described,
        } = &value.kind
        else {
            return None;
        };
        let (ExprKind::Builtin(Builtin::Describe), [shown]) = (&describe.kind, &described[..])
        else {
            return None;
        };
        if name != "Empty" {
            return None;
        }
        let ty = self.src.node_ty(cx, shown.id);
        let shown = self.expr(cx, shown, false);
        Some(self.deriver().show(cx, &ty, shown, *nested))
    }

    /// The local `e` names when it is a variable bound in this function.
    fn variable_local(cx: &FnCx, e: &hir::Expr) -> Option<Local> {
        match &e.kind {
            ExprKind::Var { symbol, .. } => cx.locals.get(symbol).copied(),
            _ => None,
        }
    }

    /// Build `build(local)` where `local` holds `record`: a variable's own
    /// local, or else a fresh one the record is evaluated into first.
    fn with_record(
        &mut self,
        cx: &mut FnCx,
        record: &hir::Expr,
        build: impl FnOnce(&mut Self, &mut FnCx, Local) -> Expr,
    ) -> Expr {
        match Self::variable_local(cx, record) {
            Some(local) => build(self, cx, local),
            None => {
                let ty = self.node_mty(cx, record.id);
                let rec = cx.fresh(ty);
                let source = self.expr(cx, record, false);
                let body = build(self, cx, rec);
                Expr::Let(rec, Box::new(source), Box::new(body))
            }
        }
    }

    /// `Name`, `Name(arg)` or `Name(a, b, ...)`: allocate the variant cell with
    /// the payload stored flat in its slots.
    fn tag(
        &mut self,
        cx: &mut FnCx,
        e: &hir::Expr,
        name: &str,
        payload: Option<&hir::Expr>,
    ) -> Expr {
        let ty = self.src.node_ty(cx, e.id);
        let MTy::Ptr(HeapKind::Variant(layout)) = self.lower_ty(&ty) else {
            unreachable!("variant type lowers to a variant pointer");
        };
        let tag = self.layouts.tags[name];
        let Some(payload) = payload else {
            return Expr::AllocVariant(layout, tag, Vec::new());
        };
        let payload_ty = self.src.node_ty(cx, payload.id);
        let declared = match ty.unfold_head() {
            Ty::Variant(row) => ground_fields(&row)
                .find(|(label, _)| *label == name)
                .map(|(_, declared)| declared.clone()),
            _ => None,
        }
        .unwrap_or(Ty::Unit);
        let Some(positional) = positional_fields(&payload_ty) else {
            let value = self.branch(cx, payload, &declared, false);
            return if payload_ty == Ty::Unit {
                Expr::Let(
                    cx.fresh(MTy::Unit),
                    Box::new(value),
                    Box::new(Expr::AllocVariant(layout, tag, Vec::new())),
                )
            } else {
                Expr::AllocVariant(layout, tag, vec![value])
            };
        };
        match &payload.kind {
            // A multi-argument tag: its record literal is labelled in
            // argument order, so evaluating it in order fills the slots in
            // order.
            ExprKind::Record { fields } => {
                let slots = payload_fields(&declared);
                let values = fields.iter().enumerate().map(|(i, (_, v))| {
                    let slot = slots.get(i).unwrap_or(&Ty::Unit);
                    self.branch(cx, v, slot, false)
                });
                Expr::AllocVariant(layout, tag, values.collect())
            }
            // A record of the same shape built elsewhere: take it apart.
            _ => {
                let Ty::Record(row) = payload_ty.unfold_head() else {
                    unreachable!("positional payloads are records");
                };
                let record = cx.fresh(self.lower_ty(&payload_ty));
                let value = self.expr(cx, payload, false);
                let slots = (0..positional.len())
                    .map(|n| Expr::Field(record, field_index(&row, &payload::label(n))))
                    .collect();
                Expr::Let(
                    record,
                    Box::new(value),
                    Box::new(Expr::AllocVariant(layout, tag, slots)),
                )
            }
        }
    }

    /// `match scrutinee do arms else … done` as a `Switch` on the cell's tag.
    /// Each arm borrows its binders out of the cell with `Payload`; without an
    /// `else`, the checker has made the arms exhaustive, so the last one is the
    /// default.
    fn match_(
        &mut self,
        cx: &mut FnCx,
        id: ExprId,
        (scrutinee, arms, else_branch): (&hir::Expr, &[hir::MatchArm], Option<&hir::Expr>),
        tail: bool,
    ) -> Expr {
        let result = self.src.node_ty(cx, id);
        let scrutinee_ty = self.src.node_ty(cx, scrutinee.id);
        let Ty::Variant(row) = scrutinee_ty.unfold_head() else {
            unreachable!("match on a non-variant");
        };
        let (local, bound) = match Self::variable_local(cx, scrutinee) {
            Some(local) => (local, None),
            None => {
                let ty = self.lower_ty(&scrutinee_ty);
                (cx.fresh(ty), Some(self.expr(cx, scrutinee, false)))
            }
        };

        let mut lowered: Vec<(u32, Expr)> = Vec::new();
        for arm in arms {
            let pattern = &arm.pattern;
            let tag = self.layouts.tags[&pattern.tag];
            let payload_ty = ground_fields(&row)
                .find(|(label, _)| **label == pattern.tag)
                .map(|(_, ty)| ty.clone())
                .expect("checked match arm names a tag of the scrutinee");
            let bindings = self.bind_payload(cx, local, tag, &pattern.payload, &payload_ty);
            let body = self.branch(cx, &arm.body, &result, tail);
            lowered.push((tag, Expr::lets(bindings, body)));
        }
        let default = match else_branch {
            Some(e) => self.branch(cx, e, &result, tail),
            None => lowered
                .pop()
                .map_or_else(|| Expr::Trap("no arm matches".into()), |(_, arm)| arm),
        };
        let switch = Expr::Switch(local, lowered, Box::new(default));
        match bound {
            Some(value) => Expr::Let(local, Box::new(value), Box::new(switch)),
            None => switch,
        }
    }

    /// The `Let` bindings that give an arm's binders their values from the
    /// payload of tag `tag` in the cell `cell`.
    fn bind_payload(
        &mut self,
        cx: &mut FnCx,
        cell: Local,
        tag: u32,
        pattern: &PatternPayload,
        payload_ty: &Ty,
    ) -> Vec<(Local, Expr)> {
        let mut bindings = Vec::new();
        let mut bind = |cx: &mut FnCx, param: &Param, ty: MTy, value: Expr| {
            let local = cx.fresh(ty);
            cx.locals.insert(param.symbol, local);
            bindings.push((local, value));
        };
        match pattern {
            PatternPayload::None => {}
            PatternPayload::Fields(fields) => {
                let Ty::Record(row) = payload_ty.unfold_head() else {
                    unreachable!("a multi-argument payload is a record");
                };
                for (label, param) in fields {
                    let slot = payload::index_of(label).expect("pattern labels are positional");
                    let field_ty = ground_fields(&row)
                        .find(|(l, _)| *l == label)
                        .map(|(_, ty)| ty.clone())
                        .expect("a pattern label names a payload field");
                    let ty = self.lower_ty(&field_ty);
                    bind(cx, param, ty, Expr::Payload(cell, tag, slot));
                }
            }
            PatternPayload::Whole(param) => {
                let head = payload_ty.unfold_head();
                let value = match (&head, positional_fields(payload_ty)) {
                    (Ty::Unit, _) => Expr::Const(Const::Unit),
                    // The whole payload of a multi-argument tag is a record;
                    // the cell stores it flat, so build it from the slots.
                    (Ty::Record(row), Some(_)) => {
                        let layout = self.record_layout(payload_ty);
                        let slots = ground_fields(row)
                            .map(|(label, _)| {
                                let slot = payload::index_of(label).expect("labels are positional");
                                Expr::Payload(cell, tag, slot)
                            })
                            .collect();
                        Expr::AllocRecord(layout, slots)
                    }
                    _ => Expr::Payload(cell, tag, 0),
                };
                let ty = self.lower_ty(payload_ty);
                bind(cx, param, ty, value);
            }
        }
        bindings
    }

    fn not(e: Expr) -> Expr {
        Expr::If(
            Box::new(e),
            Box::new(Expr::Const(Const::Bool(false))),
            Box::new(Expr::Const(Const::Bool(true))),
        )
    }

    #[inline(never)]
    fn app(
        &mut self,
        cx: &mut FnCx,
        span: Span,
        callee: &hir::Expr,
        args: &[hir::Expr],
        tail: bool,
    ) -> Expr {
        if let ExprKind::Builtin(builtin) = &callee.kind {
            return self.builtin_call(cx, (*builtin, callee), args, tail);
        }
        if let ExprKind::Var { symbol, .. } = &callee.kind
            && self.src.foreign.contains_key(symbol)
        {
            return self.foreign_call(cx, span, *symbol, args);
        }
        if let Some(fused) = self.fused_write(cx, callee, args) {
            return fused;
        }
        let direct = match &callee.kind {
            ExprKind::Var { symbol, .. }
                if self
                    .src
                    .lambdas
                    .get(&Target::Named(*symbol))
                    .is_some_and(|f| f.captures.is_empty()) =>
            {
                Some(self.specialize(cx, Target::Named(*symbol), callee).0)
            }
            _ => None,
        };
        let enters_prelude = !span.in_prelude()
            && match &callee.kind {
                ExprKind::Var { symbol, .. } => self
                    .src
                    .lambdas
                    .get(&Target::Named(*symbol))
                    .is_some_and(|f| f.body.span.in_prelude()),
                ExprKind::Field { label, .. } => is_handle_method(label),
                _ => false,
            };
        let target = match direct {
            Some(id) => Callee::Direct(id),
            None => Callee::Closure(Box::new(self.expr(cx, callee, false))),
        };
        let hir_args = args;
        let callee_ty = self.src.node_ty(cx, callee.id);
        let float_params: Vec<bool> = match callee_ty.unfold_head() {
            Ty::Func(params, _) => params.iter().map(|p| *p == Ty::Float).collect(),
            _ => Vec::new(),
        };
        let float_param = |i: usize| float_params.get(i).copied().unwrap_or(false);
        let mut args: Vec<Expr> = args
            .iter()
            .enumerate()
            .map(|(i, a)| self.argument(cx, a, float_param(i)))
            .collect();
        // The site is set after the arguments run, so a call nested in an
        // argument cannot overwrite it.
        let mut bound = Vec::new();
        if enters_prelude {
            for (i, (arg, hir_arg)) in args.iter_mut().zip(hir_args).enumerate() {
                let ty = if float_param(i) {
                    MTy::Float
                } else {
                    self.node_mty(cx, hir_arg.id)
                };
                let local = cx.fresh(ty);
                bound.push((local, std::mem::replace(arg, Expr::Local(local))));
            }
        }
        let call = match (tail, target) {
            (false, Callee::Direct(id)) => Expr::CallDirect(id, args),
            (false, Callee::Closure(c)) => Expr::CallClosure(c, args),
            (true, target) => Expr::TailCall(target, args),
        };
        if !enters_prelude {
            return call;
        }
        let call = at_site(cx, span, call);
        Expr::lets(bound, call)
    }
}

/// Whether `label` names a method of a channel or task handle, which can trap in the runtime's
/// own code: a call of one is blamed on its source like a call into the prelude.
fn is_handle_method(label: &str) -> bool {
    matches!(label, "send" | "receive" | "try_receive")
}

/// `e` run after naming `span` as the user code a trap should be blamed on.
pub(super) fn at_site(cx: &mut FnCx, span: Span, e: Expr) -> Expr {
    let site = Expr::Site(span.start, span.end);
    Expr::Let(cx.fresh(MTy::Unit), Box::new(site), Box::new(e))
}
