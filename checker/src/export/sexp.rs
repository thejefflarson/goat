//! The core term and its s-expression printer, the form the Coq differential reads.

use crate::hir::{BinOp, Boundary, ExprId, Symbol};
use std::fmt::Write;

/// A term of the locally nameless core: a variable is the number of binders
/// between its use and its binder.
pub enum Core {
    Var(usize),
    /// A foreign function, by its place in the program's context of host
    /// names; its type is the entry there.
    Host(usize),
    Num(i64),
    Float,
    Str(Vec<u8>),
    Unit,
    Bool(bool),
    If(Box<Core>, Box<Core>, Box<Core>),
    Bin(BinOp, Box<Core>, Box<Core>),
    ToFloat(Box<Core>),
    Abs(Box<Core>),
    /// A record field the checker reads as a method.
    Meth(Box<Core>),
    App(Box<Core>, Box<Core>),
    Let(Box<Core>, Box<Core>),
    /// A group of functions under one binder naming the record of them, and
    /// the body that binder scopes over.
    Letrec(Vec<(usize, Core)>, Box<Core>),
    Rec(Vec<(usize, Core)>),
    Proj(Box<Core>, usize),
    /// `{...base, label: value}`: one field, so a spread of several is a nest.
    Spread(Box<Core>, usize, Box<Core>),
    /// `record` with its first `label` taken out.
    Restrict(Box<Core>, usize),
    /// `Tag(args)`: the tag's group, the tag's position, and the values of its
    /// slots (none for a bare tag).
    Con(GroupDecl, usize, Vec<Core>),
    /// The `i`th slot of a tag's payload, which an arm reads off its payload.
    Slot(Box<Core>, usize),
    /// `match`: the group, the scrutinee, each arm by its tag's position (its
    /// body binds the payload as index 0), and the `else`.
    Match(GroupDecl, Box<Core>, Vec<(usize, Core)>, Option<Box<Core>>),
    /// What the reader read a term from, which the certificate exporter needs and the
    /// differential's s-expression does not show.
    Node(Meta, Box<Core>),
    /// An `e?` not yet rewritten, and whether its operand is a result. Only a reader that
    /// [marks](super::read::Reader::marking) them builds it, for the differential.
    Try(bool, Box<Core>),
}

/// The origin of a term: the HIR node it was read from, the binding it introduces, and whether
/// it stands for a trap.
#[derive(Clone, Copy, Debug, Default)]
pub struct Meta {
    pub id: Option<ExprId>,
    pub symbol: Option<Symbol>,
    pub diverge: bool,
}

/// A tag group as the calculus declares it: the number that names it, and the
/// slot codes of each of its tags. Two groups are one type only when both agree.
pub type GroupDecl = (usize, Vec<Vec<usize>>);

fn group_sexp((name, tags): &GroupDecl, out: &mut String) {
    let _ = write!(out, "(grp {name}");
    for tag in tags {
        out.push_str(" (");
        let codes: Vec<String> = tag.iter().map(usize::to_string).collect();
        out.push_str(&codes.join(" "));
        out.push(')');
    }
    out.push(')');
}

/// The values of `fields`, their labels renamed.
fn relabeled<'a>(
    fields: &'a mut [(usize, Core)],
    rank: &'a [usize],
) -> impl Iterator<Item = &'a mut Core> {
    fields.iter_mut().map(|(label, value)| {
        *label = rank[*label];
        value
    })
}

fn fields_sexp(fields: &[(usize, Core)], out: &mut String) {
    out.push_str("(rec");
    for (label, value) in fields {
        let _ = write!(out, " ({label} ");
        value.sexp(out);
        out.push(')');
    }
    out.push(')');
}

impl Core {
    /// Renames every label by `rank`, which maps a label's first-use number to
    /// its number in sorted-name order.
    pub fn relabel(&mut self, rank: &[usize]) {
        let mut left = vec![self];
        while let Some(core) = left.pop() {
            match core {
                Core::Var(_)
                | Core::Host(_)
                | Core::Num(_)
                | Core::Float
                | Core::Str(_)
                | Core::Unit
                | Core::Bool(_) => {}
                Core::If(a, b, c) => left.extend([&mut **a, b, c]),
                Core::Bin(_, a, b) | Core::App(a, b) | Core::Let(a, b) => {
                    left.extend([&mut **a, b])
                }
                Core::ToFloat(e) | Core::Abs(e) | Core::Meth(e) | Core::Try(_, e) => left.push(e),
                Core::Rec(fields) => left.extend(relabeled(fields, rank)),
                Core::Letrec(fields, body) => {
                    left.extend(relabeled(fields, rank));
                    left.push(body);
                }
                Core::Proj(e, label) | Core::Restrict(e, label) => {
                    *label = rank[*label];
                    left.push(e);
                }
                Core::Spread(base, label, value) => {
                    *label = rank[*label];
                    left.extend([&mut **base, value]);
                }
                Core::Con(_, _, slots) => left.extend(slots),
                Core::Slot(e, _) | Core::Node(_, e) => left.push(e),
                Core::Match(_, scrutinee, arms, otherwise) => {
                    left.push(scrutinee);
                    left.extend(arms.iter_mut().map(|(_, body)| body));
                    left.extend(otherwise.as_deref_mut());
                }
            }
        }
    }

    /// Frees the term. A long block is a term as deep as it is long, which the drop the
    /// compiler writes would free with a call for each level.
    pub(super) fn dismantle(self) {
        let mut left = vec![self];
        while let Some(core) = left.pop() {
            match core {
                Core::Var(_)
                | Core::Host(_)
                | Core::Num(_)
                | Core::Float
                | Core::Str(_)
                | Core::Unit
                | Core::Bool(_) => {}
                Core::If(a, b, c) => left.extend([*a, *b, *c]),
                Core::Bin(_, a, b) | Core::App(a, b) | Core::Let(a, b) => left.extend([*a, *b]),
                Core::Spread(a, _, b) => left.extend([*a, *b]),
                Core::ToFloat(e)
                | Core::Abs(e)
                | Core::Meth(e)
                | Core::Try(_, e)
                | Core::Proj(e, _)
                | Core::Restrict(e, _)
                | Core::Slot(e, _)
                | Core::Node(_, e) => left.push(*e),
                Core::Rec(fields) => left.extend(fields.into_iter().map(|(_, value)| value)),
                Core::Letrec(fields, body) => {
                    left.extend(fields.into_iter().map(|(_, value)| value));
                    left.push(*body);
                }
                Core::Con(_, _, slots) => left.extend(slots),
                Core::Match(_, scrutinee, arms, otherwise) => {
                    left.push(*scrutinee);
                    left.extend(arms.into_iter().map(|(_, body)| body));
                    left.extend(otherwise.map(|e| *e));
                }
            }
        }
    }

    pub fn sexp(&self, out: &mut String) {
        match self {
            Core::Var(i) => {
                let _ = write!(out, "(b {i})");
            }
            Core::Host(k) => {
                let _ = write!(out, "(h {k})");
            }
            Core::Num(n) => {
                let _ = write!(out, "(n {n})");
            }
            Core::Float => out.push_str("(d 0)"),
            Core::Unit => out.push('u'),
            Core::Str(bytes) => {
                out.push_str("(str");
                for byte in bytes {
                    let _ = write!(out, " {byte}");
                }
                out.push(')');
            }
            Core::If(c, a, b) => {
                out.push_str("(if ");
                c.sexp(out);
                out.push(' ');
                a.sexp(out);
                out.push(' ');
                b.sexp(out);
                out.push(')');
            }
            Core::Bin(op, a, b) => {
                let _ = write!(out, "(bin {} ", bop_atom(*op));
                a.sexp(out);
                out.push(' ');
                b.sexp(out);
                out.push(')');
            }
            Core::ToFloat(e) => {
                out.push_str("(float ");
                e.sexp(out);
                out.push(')');
            }
            Core::Bool(true) => out.push('t'),
            Core::Bool(false) => out.push('f'),
            Core::Abs(body) => {
                out.push_str("(abs ");
                body.sexp(out);
                out.push(')');
            }
            Core::Meth(body) => {
                out.push_str("(meth ");
                body.sexp(out);
                out.push(')');
            }
            Core::App(f, a) => {
                out.push_str("(app ");
                f.sexp(out);
                out.push(' ');
                a.sexp(out);
                out.push(')');
            }
            Core::Let(v, b) => {
                out.push_str("(let ");
                v.sexp(out);
                out.push(' ');
                b.sexp(out);
                out.push(')');
            }
            Core::Rec(fields) => fields_sexp(fields, out),
            Core::Letrec(fields, body) => {
                out.push_str("(letrec ");
                fields_sexp(fields, out);
                out.push(' ');
                body.sexp(out);
                out.push(')');
            }
            Core::Proj(e, label) => {
                out.push_str("(proj ");
                e.sexp(out);
                let _ = write!(out, " {label})");
            }
            Core::Spread(base, label, value) => {
                out.push_str("(spread ");
                base.sexp(out);
                let _ = write!(out, " {label} ");
                value.sexp(out);
                out.push(')');
            }
            Core::Restrict(record, label) => {
                out.push_str("(restrict ");
                record.sexp(out);
                let _ = write!(out, " {label})");
            }
            Core::Con(group, tag, slots) => {
                out.push_str("(con ");
                group_sexp(group, out);
                let _ = write!(out, " {tag} ");
                if slots.is_empty() {
                    out.push('u');
                } else {
                    out.push_str("(rec");
                    for (i, slot) in slots.iter().enumerate() {
                        let _ = write!(out, " ({i} ");
                        slot.sexp(out);
                        out.push(')');
                    }
                    out.push(')');
                }
                out.push(')');
            }
            Core::Node(_, e) => e.sexp(out),
            Core::Try(result, e) => {
                out.push_str(if *result {
                    "(try-result "
                } else {
                    "(try-option "
                });
                e.sexp(out);
                out.push(')');
            }
            Core::Slot(e, i) => {
                out.push_str("(proj ");
                e.sexp(out);
                let _ = write!(out, " {i})");
            }
            Core::Match(group, scrutinee, arms, otherwise) => {
                out.push_str("(match ");
                group_sexp(group, out);
                out.push(' ');
                scrutinee.sexp(out);
                for (tag, body) in arms {
                    let _ = write!(out, " ({tag} ");
                    body.sexp(out);
                    out.push(')');
                }
                if let Some(body) = otherwise {
                    out.push_str(" (else ");
                    body.sexp(out);
                    out.push(')');
                }
                out.push(')');
            }
        }
    }
}

/// A foreign type has no name in the corpus's core, so a program that uses one
/// is left out.
pub(super) fn boundary_sexp(boundary: &Boundary) -> Option<&'static str> {
    Some(match boundary {
        Boundary::Number => "float",
        Boundary::Int => "int",
        Boundary::Bool => "bool",
        Boundary::Unit => "unit",
        Boundary::Str => "str",
        Boundary::Foreign(_) => return None,
    })
}

fn bop_atom(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "add",
        BinOp::Sub => "sub",
        BinOp::Mul => "mul",
        BinOp::Div => "div",
        BinOp::FloorDiv => "fdiv",
        BinOp::Mod => "rem",
        BinOp::Lt => "lt",
        BinOp::Lte => "lte",
        BinOp::Gt => "gt",
        BinOp::Gte => "gte",
        BinOp::Eq => "eq",
        BinOp::Ne => "ne",
    }
}
