//! Functions mono derives from a ground type instead of from source: structural
//! equality (`==`) and ordering (`<`), `describe`, the printer behind a
//! program's final value, and field-wise arithmetic on records. Each is a plain MIR function memoized on the canonical form of its
//! type, so a recursive type reuses the function it is already building and the
//! derivation terminates, and the interpreter and every backend run it without
//! knowing it exists.
//!
//! A recursive call sits in tail position wherever the shape allows it (the
//! last field of a variant payload, the tail of a list), so comparing or
//! printing a long list uses constant stack.

use super::{FnCx, Funcs, Imports, Layouts, Subst, payload_fields, positional_fields};
use crate::canon::{canonical, ground_fields};
use crate::mir::*;
use goat_checker::hir::{Builtin, Span};
use goat_checker::ty::{Row, Ty, foreign_short, surface_name};
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Derived {
    Eq,
    /// Three-way order of two values of one type: -1, 0 or 1.
    Cmp,
    /// Three-way order of two strings from a 0-based byte position on.
    StrCmp,
    Arith(FloatOp),
    /// Writes a value without ending the line.
    Show,
    /// What follows the first element of a list: `, x, y]`.
    ShowRest,
    /// A value of the prelude's `Value` group that describes a value.
    Describe,
    /// A list described into `Value`s, reversed onto an accumulator.
    DescribeRev,
    /// A list of `Value`s reversed onto an accumulator.
    ReverseValues,
    /// The function a write builtin used as a value runs.
    Write(Builtin),
}

struct ListShape {
    element: Ty,
    rest: Ty,
    empty: Option<u32>,
    link: Option<u32>,
}

/// What deriving a function reads and writes: the layouts and import drops its
/// types lower through, the functions it adds, and the two facts it consults
/// (`<` follows declaration order; `describe` builds the prelude's `Value`).
pub(super) struct Deriver<'a> {
    pub(super) layouts: &'a mut Layouts,
    pub(super) imports: &'a Imports,
    pub(super) funcs: &'a mut Funcs,
    pub(super) tag_ranks: &'a HashMap<String, u32>,
    pub(super) value_ty: Option<&'a Ty>,
}

impl Derived {
    /// The parameter types of the derived function over a value of type `mty`.
    fn params(self, mty: MTy) -> Vec<MTy> {
        match self {
            Derived::Eq | Derived::Cmp | Derived::Arith(_) => vec![mty, mty],
            Derived::StrCmp => vec![mty, mty, MTy::Int],
            Derived::Show | Derived::ShowRest | Derived::Describe => vec![mty],
            Derived::DescribeRev | Derived::ReverseValues => vec![mty, mty],
            Derived::Write(Builtin::EndLine) => Vec::new(),
            Derived::Write(_) => vec![mty],
        }
    }
}

fn call(f: FuncId, args: Vec<Expr>, tail: bool) -> Expr {
    if tail {
        Expr::TailCall(Callee::Direct(f), args)
    } else {
        Expr::CallDirect(f, args)
    }
}

fn int_counterpart(op: FloatOp) -> IntOp {
    match op {
        FloatOp::Add => IntOp::Add,
        FloatOp::Sub => IntOp::Sub,
        FloatOp::Mul => IntOp::Mul,
        FloatOp::Div => IntOp::Div,
        FloatOp::FloorDiv => IntOp::FloorDiv,
        FloatOp::Mod => IntOp::Mod,
    }
}

fn int(n: i64) -> Expr {
    Expr::Const(Const::Int(n))
}

fn boolean(b: bool) -> Expr {
    Expr::Const(Const::Bool(b))
}

/// The labels of a variant row, each once, with its payload type: a row can
/// repeat a label, and only the first can be matched.
fn tags(row: &Row) -> Vec<(&String, &Ty)> {
    let mut seen: Vec<&String> = Vec::new();
    ground_fields(row)
        .filter(|(label, _)| {
            let first = !seen.contains(label);
            seen.push(label);
            first
        })
        .collect()
}

impl Deriver<'_> {
    fn lower_ty(&mut self, ty: &Ty) -> MTy {
        self.layouts.lower_ty(self.imports, ty)
    }

    /// The function of `kind` for `ty`, building it the first time. It is
    /// registered before its body is built, so a body that needs it again
    /// (a recursive type) finds the id.
    fn derive(
        &mut self,
        kind: Derived,
        ty: &Ty,
        ret: MTy,
        build: impl FnOnce(&mut Self, &mut FnCx, &[Local]) -> Expr,
    ) -> FuncId {
        let mty = self.lower_ty(&canonical(ty));
        self.derive_with(kind, ty, kind.params(mty), ret, build)
    }

    /// [`Self::derive`] for a function whose parameters are not all of `ty`.
    fn derive_with(
        &mut self,
        kind: Derived,
        ty: &Ty,
        tys: Vec<MTy>,
        ret: MTy,
        build: impl FnOnce(&mut Self, &mut FnCx, &[Local]) -> Expr,
    ) -> FuncId {
        let ty = canonical(ty);
        if let Some(&id) = self.funcs.derived.get(&(kind, ty.clone())) {
            return id;
        }
        let id = self.funcs.reserve();
        self.funcs.derived.insert((kind, ty.clone()), id);

        let mut cx = FnCx::new(Subst::new());
        let locals: Vec<Local> = tys.iter().map(|&t| cx.fresh(t)).collect();
        let body = build(self, &mut cx, &locals);
        let params = locals.iter().copied().zip(tys).collect();
        self.funcs.define(id, cx.into_func(params, None, ret, body));
        id
    }

    /// `parts` run in order; the value is the last one's.
    fn sequence(&self, cx: &mut FnCx, mut parts: Vec<Expr>) -> Expr {
        let last = parts.pop().unwrap_or(Expr::Const(Const::Unit));
        parts.into_iter().rev().fold(last, |rest, part| {
            Expr::Let(cx.fresh(MTy::Unit), Box::new(part), Box::new(rest))
        })
    }

    fn text(&mut self, text: &str) -> Expr {
        Expr::Write(Write::Lit(self.layouts.intern(text)))
    }

    /// `Switch` on `local`, whose last arm doubles as the default as in a
    /// checked `match`.
    fn switch_on(local: Local, mut arms: Vec<(u32, Expr)>) -> Expr {
        let default = arms
            .pop()
            .map_or_else(|| Expr::Trap("no arm matches".into()), |(_, arm)| arm);
        Expr::Switch(local, arms, Box::new(default))
    }

    /// `a op b` on two values of type `ty`. An `Int` operation that overflows
    /// traps, blamed on `span` when the operation is the user's own.
    pub(super) fn arith(
        &mut self,
        cx: &mut FnCx,
        span: Option<Span>,
        op: FloatOp,
        ty: &Ty,
        (a, b): (Expr, Expr),
    ) -> Expr {
        match ty.unfold_head() {
            Ty::Float => Expr::BinFloat(op, Box::new(a), Box::new(b)),
            Ty::Int => Self::int_arith(cx, span, int_counterpart(op), a, b),
            Ty::Record(_) => {
                let f = self.arith_fn(op, ty);
                Expr::CallDirect(f, vec![a, b])
            }
            _ => Expr::Trap("arithmetic on a type that is not a number".into()),
        }
    }

    /// The site is set after both operands run, so an operand's own call cannot
    /// overwrite it before the overflow check.
    pub(super) fn int_arith(
        cx: &mut FnCx,
        span: Option<Span>,
        op: IntOp,
        a: Expr,
        b: Expr,
    ) -> Expr {
        let Some(span) = span.filter(|span| !span.in_prelude()) else {
            return Expr::BinInt(op, Box::new(a), Box::new(b));
        };
        let (x, y) = (cx.fresh(MTy::Int), cx.fresh(MTy::Int));
        let operation = Expr::BinInt(op, Box::new(Expr::Local(x)), Box::new(Expr::Local(y)));
        let blamed = super::expr::at_site(cx, span, operation);
        Expr::Let(
            x,
            Box::new(a),
            Box::new(Expr::Let(y, Box::new(b), Box::new(blamed))),
        )
    }

    fn arith_fn(&mut self, op: FloatOp, ty: &Ty) -> FuncId {
        let ret = self.lower_ty(&canonical(ty));
        self.derive(Derived::Arith(op), ty, ret, |m, cx, params| {
            let (a, b) = (params[0], params[1]);
            let Ty::Record(row) = ty.unfold_head() else {
                return Expr::Trap("arithmetic on a type that is not a record".into());
            };
            let MTy::Ptr(HeapKind::Record(layout)) = ret else {
                unreachable!("a record type lowers to a record pointer");
            };
            let fields = ground_fields(&row)
                .enumerate()
                .map(|(i, (_, field))| {
                    m.arith(cx, None, op, field, (Expr::Field(a, i), Expr::Field(b, i)))
                })
                .collect();
            Expr::ReuseRecord(a, layout, fields)
        })
    }

    /// Whether `a` and `b`, both of type `ty`, are equal. A function inside the
    /// type is a checker error, so it cannot reach here.
    pub(super) fn equal(&mut self, cx: &mut FnCx, ty: &Ty, a: Expr, b: Expr, tail: bool) -> Expr {
        match ty.unfold_head() {
            Ty::Foreign(_) => {
                let handle = self.lower_ty(ty);
                let (l, r) = (cx.fresh(handle), cx.fresh(handle));
                Expr::Let(
                    l,
                    Box::new(a),
                    Box::new(Expr::Let(r, Box::new(b), Box::new(Expr::HandleEq(l, r)))),
                )
            }
            Ty::Int | Ty::Float => Expr::Cmp(CmpOp::Eq, Box::new(a), Box::new(b)),
            Ty::Bool => {
                let (l, r) = (cx.fresh(MTy::Bool), cx.fresh(MTy::Bool));
                let differs = Expr::If(
                    Box::new(Expr::Local(r)),
                    Box::new(boolean(false)),
                    Box::new(boolean(true)),
                );
                let test = Expr::If(
                    Box::new(Expr::Local(l)),
                    Box::new(Expr::Local(r)),
                    Box::new(differs),
                );
                Expr::Let(
                    l,
                    Box::new(a),
                    Box::new(Expr::Let(r, Box::new(b), Box::new(test))),
                )
            }
            Ty::Str => {
                let (l, r) = (
                    cx.fresh(MTy::Ptr(HeapKind::Str)),
                    cx.fresh(MTy::Ptr(HeapKind::Str)),
                );
                Expr::Let(
                    l,
                    Box::new(a),
                    Box::new(Expr::Let(r, Box::new(b), Box::new(Expr::StrEq(l, r)))),
                )
            }
            Ty::Unit => self.sequence(cx, vec![a, b, boolean(true)]),
            Ty::Record(_) | Ty::Variant(_) => {
                let f = self.equal_fn(ty);
                call(f, vec![a, b], tail)
            }
            Ty::Func(..) | Ty::Rec(..) | Ty::Var(_) => {
                Expr::Trap("equality on a type that cannot be compared".into())
            }
        }
    }

    /// The conjunction of the tests, in order, as nested `If`s; the last may
    /// be a tail call.
    fn all_equal(&mut self, cx: &mut FnCx, pairs: Vec<(Ty, Expr, Expr)>, tail: bool) -> Expr {
        let pairs: Vec<_> = pairs
            .into_iter()
            .filter(|(ty, ..)| ty.unfold_head() != Ty::Unit)
            .collect();
        let count = pairs.len();
        let mut chain = None;
        for (i, (ty, a, b)) in pairs.into_iter().enumerate().rev() {
            let test = self.equal(cx, &ty, a, b, tail && i + 1 == count);
            chain = Some(match chain {
                None => test,
                Some(rest) => Expr::If(Box::new(test), Box::new(rest), Box::new(boolean(false))),
            });
        }
        chain.unwrap_or_else(|| boolean(true))
    }

    fn equal_fn(&mut self, ty: &Ty) -> FuncId {
        self.derive(Derived::Eq, ty, MTy::Bool, |m, cx, params| {
            let (a, b) = (params[0], params[1]);
            match ty.unfold_head() {
                Ty::Record(row) => {
                    let pairs = ground_fields(&row)
                        .enumerate()
                        .map(|(i, (_, field))| {
                            (field.clone(), Expr::Field(a, i), Expr::Field(b, i))
                        })
                        .collect();
                    m.all_equal(cx, pairs, true)
                }
                Ty::Variant(row) => {
                    let mut arms = Vec::new();
                    for (label, payload) in tags(&row) {
                        let tag = m.layouts.tags[label];
                        let pairs = payload_fields(payload)
                            .into_iter()
                            .enumerate()
                            .map(|(i, field)| {
                                (field, Expr::Payload(a, tag, i), Expr::Payload(b, tag, i))
                            })
                            .collect();
                        let same = m.all_equal(cx, pairs, true);
                        let other = Expr::Switch(b, vec![(tag, same)], Box::new(boolean(false)));
                        arms.push((tag, other));
                    }
                    let Some((_, last)) = arms.pop() else {
                        return boolean(false);
                    };
                    Expr::Switch(a, arms, Box::new(last))
                }
                _ => Expr::Trap("equality on a type that cannot be compared".into()),
            }
        })
    }

    /// `a op b` on two values of type `ty`. Numbers compare directly; anything
    /// else goes through a derived three-way comparison tested against 0. A
    /// function inside the type is a checker error, so it cannot reach here.
    pub(super) fn order(&mut self, cx: &mut FnCx, op: CmpOp, ty: &Ty, a: Expr, b: Expr) -> Expr {
        if matches!(ty.unfold_head(), Ty::Int | Ty::Float) {
            return Expr::Cmp(op, Box::new(a), Box::new(b));
        }
        let order = self.compare(cx, ty, a, b, false);
        Expr::Cmp(op, Box::new(order), Box::new(int(0)))
    }

    /// -1, 0 or 1 as `a` is before, equal to or after `b`. A `Float` NaN equals
    /// itself here and is after every other `Float`, so the order is total.
    fn compare(&mut self, cx: &mut FnCx, ty: &Ty, a: Expr, b: Expr, tail: bool) -> Expr {
        match ty.unfold_head() {
            Ty::Foreign(_) => {
                Expr::Trap("handles can be compared for identity, not ordered".into())
            }
            scalar @ (Ty::Int | Ty::Float) => {
                let mty = if scalar == Ty::Int {
                    MTy::Int
                } else {
                    MTy::Float
                };
                let (l, r) = (cx.fresh(mty), cx.fresh(mty));
                let test = |op| {
                    Box::new(Expr::Cmp(
                        op,
                        Box::new(Expr::Local(l)),
                        Box::new(Expr::Local(r)),
                    ))
                };
                let order = if scalar == Ty::Int {
                    Expr::If(
                        test(CmpOp::Eq),
                        Box::new(int(0)),
                        Box::new(Expr::If(
                            test(CmpOp::Lt),
                            Box::new(int(-1)),
                            Box::new(int(1)),
                        )),
                    )
                } else {
                    // Only a NaN fails all three tests, and `l != l` spots it.
                    let l_is_nan = Box::new(Expr::Cmp(
                        CmpOp::Ne,
                        Box::new(Expr::Local(l)),
                        Box::new(Expr::Local(l)),
                    ));
                    let r_is_nan = Box::new(Expr::Cmp(
                        CmpOp::Ne,
                        Box::new(Expr::Local(r)),
                        Box::new(Expr::Local(r)),
                    ));
                    let unordered = Expr::If(
                        l_is_nan,
                        Box::new(Expr::If(r_is_nan, Box::new(int(0)), Box::new(int(1)))),
                        Box::new(int(-1)),
                    );
                    Expr::If(
                        test(CmpOp::Lt),
                        Box::new(int(-1)),
                        Box::new(Expr::If(
                            test(CmpOp::Gt),
                            Box::new(int(1)),
                            Box::new(Expr::If(
                                test(CmpOp::Eq),
                                Box::new(int(0)),
                                Box::new(unordered),
                            )),
                        )),
                    )
                };
                Self::bind_pair(l, r, a, b, order)
            }
            Ty::Bool => {
                let (l, r) = (cx.fresh(MTy::Bool), cx.fresh(MTy::Bool));
                let pick = |yes, no| {
                    Expr::If(
                        Box::new(Expr::Local(r)),
                        Box::new(int(yes)),
                        Box::new(int(no)),
                    )
                };
                let order = Expr::If(
                    Box::new(Expr::Local(l)),
                    Box::new(pick(0, 1)),
                    Box::new(pick(-1, 0)),
                );
                Self::bind_pair(l, r, a, b, order)
            }
            Ty::Str => {
                let f = self.str_compare_fn();
                call(f, vec![a, b, int(0)], tail)
            }
            Ty::Unit => self.sequence(cx, vec![a, b, int(0)]),
            Ty::Record(_) | Ty::Variant(_) => {
                let f = self.compare_fn(ty);
                call(f, vec![a, b], tail)
            }
            Ty::Func(..) | Ty::Rec(..) | Ty::Var(_) => {
                Expr::Trap("ordering on a type that cannot be compared".into())
            }
        }
    }

    fn bind_pair(l: Local, r: Local, a: Expr, b: Expr, body: Expr) -> Expr {
        Expr::Let(
            l,
            Box::new(a),
            Box::new(Expr::Let(r, Box::new(b), Box::new(body))),
        )
    }

    /// The first nonzero order of the pairs, in order; the last may be a tail
    /// call.
    fn compare_all(&mut self, cx: &mut FnCx, pairs: Vec<(Ty, Expr, Expr)>, tail: bool) -> Expr {
        let mut pairs: Vec<_> = pairs
            .into_iter()
            .filter(|(ty, ..)| ty.unfold_head() != Ty::Unit)
            .collect();
        let Some((ty, a, b)) = pairs.pop() else {
            return int(0);
        };
        let last = self.compare(cx, &ty, a, b, tail);
        pairs.into_iter().rev().fold(last, |rest, (ty, a, b)| {
            let order = cx.fresh(MTy::Int);
            let same = Expr::Cmp(CmpOp::Eq, Box::new(Expr::Local(order)), Box::new(int(0)));
            let first = self.compare(cx, &ty, a, b, false);
            let next = Expr::If(Box::new(same), Box::new(rest), Box::new(Expr::Local(order)));
            Expr::Let(order, Box::new(first), Box::new(next))
        })
    }

    /// Records compare field by field in label order. Tags compare by
    /// declaration order, then by payload, which orders a list's `Empty`
    /// before its `Link`.
    fn compare_fn(&mut self, ty: &Ty) -> FuncId {
        self.derive(Derived::Cmp, ty, MTy::Int, |m, cx, params| {
            let (a, b) = (params[0], params[1]);
            match ty.unfold_head() {
                Ty::Record(row) => {
                    let pairs = ground_fields(&row)
                        .enumerate()
                        .map(|(i, (_, field))| {
                            (field.clone(), Expr::Field(a, i), Expr::Field(b, i))
                        })
                        .collect();
                    m.compare_all(cx, pairs, true)
                }
                Ty::Variant(row) => {
                    let rank = |label: &String| m.tag_ranks.get(label).copied().unwrap_or(u32::MAX);
                    let mut ordered: Vec<(u32, u32, &Ty)> = tags(&row)
                        .into_iter()
                        .map(|(label, payload)| (rank(label), m.layouts.tags[label], payload))
                        .collect();
                    ordered.sort_by_key(|&(rank, tag, _)| (rank, tag));
                    let ordered: Vec<(u32, &Ty)> = ordered
                        .into_iter()
                        .map(|(_, tag, payload)| (tag, payload))
                        .collect();
                    let mut arms = Vec::new();
                    for (i, &(tag, payload)) in ordered.iter().enumerate() {
                        let pairs = payload_fields(payload)
                            .into_iter()
                            .enumerate()
                            .map(|(n, field)| {
                                (field, Expr::Payload(a, tag, n), Expr::Payload(b, tag, n))
                            })
                            .collect();
                        let same = m.compare_all(cx, pairs, true);
                        let mut same = Some(same);
                        let against = ordered
                            .iter()
                            .enumerate()
                            .map(|(j, &(other, _))| match j.cmp(&i) {
                                std::cmp::Ordering::Equal => {
                                    (other, same.take().unwrap_or_else(|| int(0)))
                                }
                                std::cmp::Ordering::Less => (other, int(1)),
                                std::cmp::Ordering::Greater => (other, int(-1)),
                            })
                            .collect();
                        arms.push((tag, Self::switch_on(b, against)));
                    }
                    if arms.is_empty() {
                        return int(0);
                    }
                    Self::switch_on(a, arms)
                }
                _ => Expr::Trap("ordering on a type that cannot be compared".into()),
            }
        })
    }

    /// Strings compare byte by byte, which is code point order in UTF-8; a
    /// string that is a prefix of the other comes first.
    fn str_compare_fn(&mut self) -> FuncId {
        self.derive(Derived::StrCmp, &Ty::Str, MTy::Int, |m, cx, params| {
            let me = m.funcs.derived[&(Derived::StrCmp, canonical(&Ty::Str))];
            let (a, b, i) = (params[0], params[1], params[2]);
            let (len_a, len_b) = (cx.fresh(MTy::Int), cx.fresh(MTy::Int));
            let (x, y, next) = (cx.fresh(MTy::Int), cx.fresh(MTy::Int), cx.fresh(MTy::Int));
            let local = |l| Box::new(Expr::Local(l));
            let test = |op, l, r| Box::new(Expr::Cmp(op, local(l), local(r)));
            let differ = Expr::If(test(CmpOp::Lt, x, y), Box::new(int(-1)), Box::new(int(1)));
            let advance = Expr::Let(
                next,
                Box::new(Expr::BinInt(IntOp::Add, local(i), Box::new(int(1)))),
                Box::new(call(
                    me,
                    vec![Expr::Local(a), Expr::Local(b), Expr::Local(next)],
                    true,
                )),
            );
            let bytes = Expr::Let(
                x,
                Box::new(Expr::StrByte(a, i)),
                Box::new(Expr::Let(
                    y,
                    Box::new(Expr::StrByte(b, i)),
                    Box::new(Expr::If(
                        test(CmpOp::Eq, x, y),
                        Box::new(advance),
                        Box::new(differ),
                    )),
                )),
            );
            let a_is_done = Expr::If(
                test(CmpOp::Ge, i, len_b),
                Box::new(int(0)),
                Box::new(int(-1)),
            );
            let body = Expr::If(
                test(CmpOp::Ge, i, len_a),
                Box::new(a_is_done),
                Box::new(Expr::If(
                    test(CmpOp::Ge, i, len_b),
                    Box::new(int(1)),
                    Box::new(bytes),
                )),
            );
            Expr::Let(
                len_a,
                Box::new(Expr::StrLen(a)),
                Box::new(Expr::Let(len_b, Box::new(Expr::StrLen(b)), Box::new(body))),
            )
        })
    }

    /// Write `value`, of type `ty`. A string inside a larger value is quoted;
    /// one printed by itself is not.
    pub(super) fn show(&mut self, cx: &mut FnCx, ty: &Ty, value: Expr, nested: bool) -> Expr {
        match ty.unfold_head() {
            Ty::Foreign(name) => {
                let handle = self.lower_ty(ty);
                let name = self.text(&format!("<{}>", foreign_short(&name)));
                Expr::Let(cx.fresh(handle), Box::new(value), Box::new(name))
            }
            Ty::Int | Ty::Float => Expr::Write(Write::Number(Box::new(value))),
            Ty::Bool => {
                let b = cx.fresh(MTy::Bool);
                let (yes, no) = (self.text("true"), self.text("false"));
                let pick = Expr::If(Box::new(Expr::Local(b)), Box::new(yes), Box::new(no));
                Expr::Let(b, Box::new(value), Box::new(pick))
            }
            Ty::Str => {
                let s = cx.fresh(MTy::Ptr(HeapKind::Str));
                let written = if nested {
                    let quote = self.text("\"");
                    let closing = self.text("\"");
                    let body = Expr::Write(Write::Str(s));
                    self.sequence(cx, vec![quote, body, closing])
                } else {
                    Expr::Write(Write::Str(s))
                };
                Expr::Let(s, Box::new(value), Box::new(written))
            }
            Ty::Unit => {
                let name = self.text("Unit");
                self.sequence(cx, vec![value, name])
            }
            Ty::Record(_) | Ty::Variant(_) => {
                let f = self.show_fn(ty);
                Expr::CallDirect(f, vec![value])
            }
            Ty::Func(..) | Ty::Rec(..) | Ty::Var(_) => {
                let name = self.text("<function>");
                let ty = match ty {
                    Ty::Var(_) => MTy::Unit,
                    _ => self.lower_ty(ty),
                };
                Expr::Let(cx.fresh(ty), Box::new(value), Box::new(name))
            }
        }
    }

    fn show_fn(&mut self, ty: &Ty) -> FuncId {
        self.derive(Derived::Show, ty, MTy::Unit, |m, cx, params| {
            let v = params[0];
            match ty.unfold_head() {
                Ty::Record(row) => m.show_record(cx, ty, &row, v),
                Ty::Variant(row) => match m.list_shape(ty) {
                    Some(shape) => m.show_list(cx, &shape, v),
                    None => m.show_variant(cx, &row, v),
                },
                _ => Expr::Trap("printing a type with no printer".into()),
            }
        })
    }

    fn show_record(&mut self, cx: &mut FnCx, ty: &Ty, row: &Row, v: Local) -> Expr {
        let positional = positional_fields(ty).is_some();
        let (open, close) = if positional { ("(", ")") } else { ("{", "}") };
        let mut parts = vec![self.text(open)];
        for (i, (label, field)) in ground_fields(row).enumerate() {
            if i > 0 {
                parts.push(self.text(", "));
            }
            if !positional {
                parts.push(self.text(&format!("{label}: ")));
            }
            parts.push(self.show(cx, field, Expr::Field(v, i), true));
        }
        parts.push(self.text(close));
        self.sequence(cx, parts)
    }

    fn show_variant(&mut self, cx: &mut FnCx, row: &Row, v: Local) -> Expr {
        let mut arms = Vec::new();
        for (label, payload) in tags(row) {
            let tag = self.layouts.tags[label];
            let mut parts = vec![self.text(surface_name(label))];
            let slots = payload_fields(payload);
            if !slots.is_empty() {
                parts.push(self.text("("));
                for (i, slot) in slots.iter().enumerate() {
                    if i > 0 {
                        parts.push(self.text(", "));
                    }
                    parts.push(self.show(cx, slot, Expr::Payload(v, tag, i), true));
                }
                parts.push(self.text(")"));
            }
            arms.push((tag, self.sequence(cx, parts)));
        }
        Self::switch_on(v, arms)
    }

    /// What a list `ty` is made of: a variant of `Empty` and `Link(first,
    /// rest)`, where `rest` is again a list. A list literal is a finite chain
    /// of such types, and one built by a function is a recursive type whose
    /// `rest` is itself. A value of only `Empty` is the empty list of no
    /// particular element type.
    fn list_shape(&self, ty: &Ty) -> Option<ListShape> {
        self.list_shape_in(ty, &mut Vec::new())
    }

    /// `seen` holds the lists above `ty` in the chain, so a recursive type
    /// ends the walk where it returns to one.
    fn list_shape_in(&self, ty: &Ty, seen: &mut Vec<Ty>) -> Option<ListShape> {
        let Ty::Variant(row) = ty.unfold_head() else {
            return None;
        };
        seen.push(canonical(ty));
        let mut shape = ListShape {
            element: Ty::Unit,
            rest: Ty::Unit,
            empty: None,
            link: None,
        };
        for (label, payload) in tags(&row) {
            match label.as_str() {
                "Empty" if *payload == Ty::Unit => shape.empty = Some(self.layouts.tags[label]),
                "Link" => {
                    let slots = positional_fields(payload)?;
                    let [first, rest] = slots.as_slice() else {
                        return None;
                    };
                    if !seen.contains(&canonical(rest)) {
                        self.list_shape_in(rest, seen)?;
                    }
                    shape.element = first.clone();
                    shape.rest = rest.clone();
                    shape.link = Some(self.layouts.tags[label]);
                }
                _ => return None,
            }
        }
        Some(shape)
    }

    /// `[1, 2, 3]`, written with one call per element in constant stack.
    fn show_list(&mut self, cx: &mut FnCx, shape: &ListShape, v: Local) -> Expr {
        let mut arms = Vec::new();
        if let Some(tag) = shape.empty {
            arms.push((tag, self.text("[]")));
        }
        if let Some(tag) = shape.link {
            let rest = self.show_rest_fn(&shape.rest);
            let open = self.text("[");
            let first = self.show(cx, &shape.element, Expr::Payload(v, tag, 0), true);
            let more = call(rest, vec![Expr::Payload(v, tag, 1)], true);
            arms.push((tag, self.sequence(cx, vec![open, first, more])));
        }
        Self::switch_on(v, arms)
    }

    /// The list `ty` after its first element has been written.
    fn show_rest_fn(&mut self, ty: &Ty) -> FuncId {
        self.derive(Derived::ShowRest, ty, MTy::Unit, |m, cx, params| {
            let Some(shape) = m.list_shape(ty) else {
                return Expr::Trap("printing a type with no printer".into());
            };
            let v = params[0];
            let mut arms = Vec::new();
            if let Some(tag) = shape.empty {
                arms.push((tag, m.text("]")));
            }
            if let Some(tag) = shape.link {
                let rest = m.show_rest_fn(&shape.rest);
                let comma = m.text(", ");
                let first = m.show(cx, &shape.element, Expr::Payload(v, tag, 0), true);
                let more = call(rest, vec![Expr::Payload(v, tag, 1)], true);
                arms.push((tag, m.sequence(cx, vec![comma, first, more])));
            }
            Self::switch_on(v, arms)
        })
    }
}

/// `describe`, and the write builtins `print` is written with.
impl Deriver<'_> {
    /// What a call of a write builtin does with its argument values.
    pub(super) fn write_builtin(
        &mut self,
        cx: &mut FnCx,
        builtin: Builtin,
        mut args: Vec<Expr>,
    ) -> Expr {
        match builtin {
            Builtin::WriteText => {
                let s = cx.fresh(MTy::Ptr(HeapKind::Str));
                Expr::Let(
                    s,
                    Box::new(args.remove(0)),
                    Box::new(Expr::Write(Write::Str(s))),
                )
            }
            Builtin::WriteNumber | Builtin::WriteWhole => {
                Expr::Write(Write::Number(Box::new(args.remove(0))))
            }
            Builtin::EndLine => Expr::Write(Write::End),
            Builtin::Describe
            | Builtin::Trap
            | Builtin::Channel
            | Builtin::BoundedChannel
            | Builtin::Spawn => unreachable!("not a write builtin"),
        }
    }

    /// The function a write builtin used as a value wraps in a closure.
    pub(super) fn write_fn(&mut self, builtin: Builtin) -> FuncId {
        let ty = match builtin {
            Builtin::WriteText => Ty::Str,
            Builtin::WriteNumber => Ty::Float,
            Builtin::WriteWhole => Ty::Int,
            _ => Ty::Unit,
        };
        let mty = self.lower_ty(&ty);
        let params = Derived::Write(builtin).params(mty);
        self.derive_with(
            Derived::Write(builtin),
            &ty,
            params,
            MTy::Unit,
            |m, cx, locals| {
                let args = locals.iter().map(|&l| Expr::Local(l)).collect();
                m.write_builtin(cx, builtin, args)
            },
        )
    }

    fn value_type(&self) -> Ty {
        self.value_ty
            .cloned()
            .expect("a use of describe fixes the Value type")
    }

    /// The payload type of the tag `label` of `Value`.
    fn value_payload(&self, label: &str) -> Ty {
        let Ty::Variant(row) = self.value_type().unfold_head() else {
            unreachable!("Value is a group of tags");
        };
        tags(&row)
            .into_iter()
            .find(|(tag, _)| *tag == label)
            .map(|(_, payload)| payload.clone())
            .expect("the prelude's Value has every tag describe builds")
    }

    /// A `Value` built with the tag `label` from its payload slots.
    fn value_of(&mut self, label: &str, slots: Vec<Expr>) -> Expr {
        let MTy::Ptr(HeapKind::Variant(layout)) = self.lower_ty(&self.value_type()) else {
            unreachable!("Value lowers to a variant pointer");
        };
        Expr::AllocVariant(layout, self.layouts.tags[label], slots)
    }

    fn text_value(&mut self, text: &str) -> Expr {
        Expr::StrLit(self.layouts.intern(text))
    }

    /// The list type `list_ty`, with its layout and the numbers of its tags.
    fn list_parts(&mut self, list_ty: &Ty) -> (LayoutId, u32, u32) {
        let MTy::Ptr(HeapKind::Variant(layout)) = self.lower_ty(list_ty) else {
            unreachable!("a list lowers to a variant pointer");
        };
        (
            layout,
            self.layouts.tags["Empty"],
            self.layouts.tags["Link"],
        )
    }

    /// A list of type `list_ty` holding `items` in order.
    fn list_of(&mut self, list_ty: &Ty, items: Vec<Expr>) -> Expr {
        let (layout, empty, link) = self.list_parts(list_ty);
        items.into_iter().rev().fold(
            Expr::AllocVariant(layout, empty, Vec::new()),
            |rest, item| Expr::AllocVariant(layout, link, vec![item, rest]),
        )
    }

    pub(super) fn describe_fn(&mut self, ty: &Ty) -> FuncId {
        let ret = self.lower_ty(&self.value_type());
        self.derive(Derived::Describe, ty, ret, |m, cx, params| {
            let v = params[0];
            match ty.unfold_head() {
                Ty::Record(row) => m.describe_record(cx, ty, &row, v),
                Ty::Variant(row) => match m.list_shape(ty) {
                    Some(_) => m.describe_list(ty, v),
                    None => m.describe_variant(cx, &row, v),
                },
                _ => m.describe(cx, ty, Expr::Local(v)),
            }
        })
    }

    /// `value`, of type `ty`, as a `Value`.
    fn describe(&mut self, cx: &mut FnCx, ty: &Ty, value: Expr) -> Expr {
        match ty.unfold_head() {
            Ty::Foreign(name) => {
                let handle = self.lower_ty(ty);
                let tag = self.described_tag(&format!("<{}>", foreign_short(&name)), Vec::new());
                Expr::Let(cx.fresh(handle), Box::new(value), Box::new(tag))
            }
            Ty::Int => self.value_of("ValWhole", vec![value]),
            Ty::Float => self.value_of("ValNumber", vec![value]),
            Ty::Bool => self.value_of("ValBool", vec![value]),
            Ty::Str => self.value_of("ValText", vec![value]),
            Ty::Unit => {
                let unit = self.value_of("ValUnit", Vec::new());
                Expr::Let(cx.fresh(MTy::Unit), Box::new(value), Box::new(unit))
            }
            Ty::Record(_) | Ty::Variant(_) => {
                let f = self.describe_fn(ty);
                Expr::CallDirect(f, vec![value])
            }
            Ty::Func(..) | Ty::Rec(..) | Ty::Var(_) => {
                let function = self.value_of("ValFunction", Vec::new());
                let ty = match ty {
                    Ty::Var(_) => MTy::Unit,
                    _ => self.lower_ty(ty),
                };
                Expr::Let(cx.fresh(ty), Box::new(value), Box::new(function))
            }
        }
    }

    /// `ValTag(name, args)`, with `args` described in order.
    fn described_tag(&mut self, name: &str, args: Vec<Expr>) -> Expr {
        let positional = positional_fields(&self.value_payload("ValTag"))
            .expect("ValTag holds a name and a list");
        let list = self.list_of(&positional[1], args);
        let name = self.text_value(name);
        self.value_of("ValTag", vec![name, list])
    }

    fn describe_record(&mut self, cx: &mut FnCx, ty: &Ty, row: &Row, v: Local) -> Expr {
        let fields: Vec<(&String, &Ty)> = ground_fields(row).collect();
        if positional_fields(ty).is_some() {
            let args = fields
                .iter()
                .enumerate()
                .map(|(i, (_, field))| self.describe(cx, field, Expr::Field(v, i)))
                .collect();
            return self.described_tag("", args);
        }
        let fields_ty = self.value_payload("ValFields");
        let entry_ty = self
            .list_shape(&fields_ty)
            .expect("ValFields holds a list")
            .element;
        let (Ty::Record(entry_row), MTy::Ptr(HeapKind::Record(layout))) =
            (entry_ty.unfold_head(), self.lower_ty(&entry_ty))
        else {
            unreachable!("a field entry is a record");
        };
        let label_first = ground_fields(&entry_row)
            .next()
            .is_some_and(|(slot, _)| slot == "label");
        let entries = fields
            .iter()
            .enumerate()
            .map(|(i, (label, field))| {
                let label = self.text_value(label);
                let value = self.describe(cx, field, Expr::Field(v, i));
                let values = if label_first {
                    vec![label, value]
                } else {
                    vec![value, label]
                };
                Expr::AllocRecord(layout, values)
            })
            .collect();
        let list = self.list_of(&fields_ty, entries);
        self.value_of("ValFields", vec![list])
    }

    fn describe_variant(&mut self, cx: &mut FnCx, row: &Row, v: Local) -> Expr {
        let mut arms = Vec::new();
        for (label, payload) in tags(row) {
            let tag = self.layouts.tags[label];
            let args = payload_fields(payload)
                .iter()
                .enumerate()
                .map(|(i, slot)| self.describe(cx, slot, Expr::Payload(v, tag, i)))
                .collect();
            arms.push((tag, self.described_tag(surface_name(label), args)));
        }
        Self::switch_on(v, arms)
    }

    /// A list as `ValItems`. The elements are described onto a reversed list
    /// by a loop, then reversed by another, so a long list uses constant
    /// stack.
    fn describe_list(&mut self, ty: &Ty, v: Local) -> Expr {
        let items_ty = self.value_payload("ValItems");
        let describe_rev = self.describe_rev_fn(ty);
        let reverse = self.reverse_values_fn(&items_ty);
        let none = self.list_of(&items_ty, Vec::new());
        let reversed = Expr::CallDirect(describe_rev, vec![Expr::Local(v), none]);
        let none = self.list_of(&items_ty, Vec::new());
        let items = Expr::CallDirect(reverse, vec![reversed, none]);
        self.value_of("ValItems", vec![items])
    }

    /// The elements of the list `ty` described and consed onto an
    /// accumulator, which is returned when the list ends.
    fn describe_rev_fn(&mut self, ty: &Ty) -> FuncId {
        let items_ty = self.value_payload("ValItems");
        let mty = self.lower_ty(&canonical(ty));
        let items = self.lower_ty(&items_ty);
        self.derive_with(
            Derived::DescribeRev,
            ty,
            vec![mty, items],
            items,
            |m, cx, params| {
                let Some(shape) = m.list_shape(ty) else {
                    return Expr::Trap("describing a type with no description".into());
                };
                let (list, acc) = (params[0], params[1]);
                let (layout, _, link) = m.list_parts(&items_ty);
                let mut arms = Vec::new();
                if let Some(tag) = shape.empty {
                    arms.push((tag, Expr::Local(acc)));
                }
                if let Some(tag) = shape.link {
                    let first = m.describe(cx, &shape.element, Expr::Payload(list, tag, 0));
                    let consed = Expr::AllocVariant(layout, link, vec![first, Expr::Local(acc)]);
                    let rest = m.describe_rev_fn(&shape.rest);
                    let more = call(rest, vec![Expr::Payload(list, tag, 1), consed], true);
                    arms.push((tag, more));
                }
                Self::switch_on(list, arms)
            },
        )
    }

    fn reverse_values_fn(&mut self, items_ty: &Ty) -> FuncId {
        let mty = self.lower_ty(&canonical(items_ty));
        self.derive_with(
            Derived::ReverseValues,
            items_ty,
            vec![mty, mty],
            mty,
            |m, _, params| {
                let (list, acc) = (params[0], params[1]);
                let (layout, empty, link) = m.list_parts(items_ty);
                let me = m.reverse_values_fn(items_ty);
                let consed = Expr::AllocVariant(
                    layout,
                    link,
                    vec![Expr::Payload(list, link, 0), Expr::Local(acc)],
                );
                let more = call(me, vec![Expr::Payload(list, link, 1), consed], true);
                Self::switch_on(list, vec![(empty, Expr::Local(acc)), (link, more)])
            },
        )
    }
}
