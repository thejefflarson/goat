//! The certificate of ADR 0045: the core term typed in the calculus and checked by `goat_cert`.

use super::dismantle::dismantle;
use super::names::Names;
use super::quotients::Quotients;
use super::read::{HostSig, Reader, label_number};
use super::receiver::{field_of, receiver_tail};
use super::sexp::{Core, GroupDecl};
use super::slots::{group_slots, read_params, tags_before_tail, uncoded_slots};
use super::spelling::Spellings;
use super::types::{BOOL, EMPTY, FLOAT, INT, RowMap, STRING, TypeMap, Types, UNIT};
use crate::Checked;
use crate::hir::walk::for_each_node;
use crate::hir::{BinOp, Boundary, Builtin, ExprId, ExprKind, Symbol};
use crate::infer::Typed;
use crate::kinds::{Kind, Kinds};
use crate::ty::{Group, Row, Ty, TypeVar};
use goat_cert::env::{CRKind, CSort, Denv, RKind, Scheme as CScheme, Sort, gen_env};
use goat_cert::syntax::{self as cx, Atom, Bop, Exp, Field, Label};
use goat_cert::table::{Id, Node};
use goat_cert::{ArmDeriv, Cert, CertError, Deriv};
use goat_cert::{Mix, MixMap};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::BuildHasherDefault;
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};

/// Why a program has no verified certificate.
#[derive(Debug)]
pub enum Failure {
    /// A construct `typing` has no rule for, or a host tag or open variant the calculus cannot
    /// type (`docs/design/certified-acceptance-inventory.md`).
    Gap(&'static str),
    /// The certificate holds a recursive type and the verifier rejected it.
    Recursive(String),
    /// The exporter could not build a certificate from the checker's output.
    Internal(String),
    /// The verifier rejected the certificate.
    Verify(CertError),
}

impl std::fmt::Display for Failure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Failure::Gap(what) => write!(f, "no rule: {what}"),
            Failure::Recursive(why) => write!(f, "recursive type: {why}"),
            Failure::Internal(why) => write!(f, "exporter: {why}"),
            Failure::Verify(e) => write!(f, "verifier: {e}"),
        }
    }
}

type R<T> = Result<T, Failure>;
type Out = (Exp, Deriv, Id);

/// A type scheme over the exporter's table: the calculus's, with its body a number.
struct Scheme {
    tq: BTreeSet<Atom>,
    rq: BTreeSet<Atom>,
    body: Id,
    sk: CSort,
}

impl Scheme {
    fn mono(body: Id) -> Scheme {
        Scheme {
            tq: BTreeSet::new(),
            rq: BTreeSet::new(),
            body,
            sk: Vec::new(),
        }
    }
}

fn internal<T>(why: impl Into<String>) -> R<T> {
    Err(Failure::Internal(why.into()))
}

fn bx<T>(t: T) -> Box<T> {
    Box::new(t)
}

struct Generalized {
    scheme: Scheme,
    /// The type that names what the `let` keeps monomorphic.
    tm: Id,
    ks: CSort,
    rks: CRKind,
}

struct Bound {
    exp: Exp,
    deriv: Deriv,
    ty: Id,
    generalized: Option<Generalized>,
}

impl Bound {
    fn take_scheme(&mut self) -> Scheme {
        match &mut self.generalized {
            Some(Generalized { scheme, .. }) => std::mem::replace(scheme, Scheme::mono(self.ty)),
            None => Scheme::mono(self.ty),
        }
    }

    /// The `let` of this value around `body`.
    fn around(self: Box<Self>, x: Atom, (be, bd, bt): Out) -> Out {
        let deriv = match self.generalized {
            Some(Generalized { tm, ks, rks, .. }) => Deriv::Let {
                t1: self.ty,
                tm,
                ks,
                rks,
                x,
                value: bx(self.deriv),
                body: bx(bd),
            },
            None => Deriv::LetMono {
                x,
                value: bx(self.deriv),
                body: bx(bd),
            },
        };
        (Exp::Let(bx(self.exp), bx(be)), deriv, bt)
    }
}

/// What is left to do with a term once the part of it the walk goes on into is typed. A block's
/// statements and a function's parameters nest the term as deep as the program is long, so this
/// is kept on the heap: the call stack of a browser holds a few thousand frames.
enum Frame<'c> {
    /// Converts the result to the type its context gives it.
    Fit(Id),
    Let {
        x: Atom,
        bound: Box<Bound>,
    },
    Letrec(Box<TypedGroup>),
    Abs {
        x: Atom,
        t1: Id,
        whole: Id,
    },
    /// The callee of this argument.
    App(&'c Core),
    /// The `then` of an `if` with this condition and `else`.
    If {
        cond: Box<(Exp, Deriv)>,
        otherwise: &'c Core,
    },
}

/// A typed group of functions, waiting for the body it scopes over.
struct TypedGroup {
    row: Id,
    ks: CSort,
    rks: CRKind,
    p: Atom,
    q: Atom,
    functions: Vec<Field>,
    derivs: Vec<Deriv>,
}

impl TypedGroup {
    fn around(self, (be, bd, bt): Out) -> Out {
        (
            Exp::Letrec(self.functions, bx(be)),
            Deriv::Letrec {
                row: self.row,
                ks: self.ks,
                rks: self.rks,
                p: self.p,
                q: self.q,
                fields: self.derivs,
                body: bx(bd),
            },
            bt,
        )
    }
}

/// A set of variables asked only what it holds.
type VarSet = HashSet<Atom, BuildHasherDefault<Mix>>;

/// The first of the foreign type groups' names; declared groups are numbered from 0.
const FOREIGN_GROUP: u32 = 1 << 31;

/// The first of the type variables that stand for the tags an open variant does not name, past
/// every variable of the checker's.
const FIRST_TAIL_VAR: Atom = 1 << 31;

/// A recursive body in the calculus's types.
struct Translated {
    id: Id,
    /// `Names::changes` when it was translated: its variables are named as they were then.
    naming: usize,
    /// Kept so that no other body can take its address.
    _body: Arc<Ty>,
}

struct Exporter<'a> {
    typed: &'a Typed,
    types: &'a mut Types,
    /// The declaration of each group of `groups` that has been written.
    decls: Vec<Option<cx::Group>>,
    label_ids: HashMap<String, usize>,
    groups: Vec<Arc<Group>>,
    /// Whether `groups[0]` is the group of the host's tags.
    has_host_group: bool,
    foreign: Vec<String>,
    hosts: Vec<(Atom, Rc<Scheme>)>,
    next: Atom,
    /// The scheme of each variable in scope.
    scope: Vec<Rc<Scheme>>,
    /// How many schemes of `scope` each type and row variable is free in.
    scope_free_t: MixMap<Atom, usize>,
    scope_free_r: MixMap<Atom, usize>,
    binders: Vec<TypeVar>,
    /// The recursive bodies translated so far, each by its address, its binder and the binders
    /// around it.
    bodies: HashMap<(*const Ty, TypeVar, Vec<TypeVar>), Translated>,
    /// The labels of each literal with methods.
    objects: Vec<Vec<Label>>,
    spellings: &'a mut Spellings,
    names: Names,
    quot: Quot<'a>,
    /// The row variable behind each type variable made by `unnamed_tag`.
    tail_vars: HashMap<Atom, TypeVar>,
    /// The variables some `let` or `letrec` generalizes, as the first pass found them.
    quantified: VarSet,
    /// On the second pass, the variables the first pass found; every other variable is free
    /// in the program, and a free variable gets a type that satisfies its sort.
    ground: Option<VarSet>,
    saw_mu: bool,
    /// The variables the first pass wrote as variables, which the second writes as a type unless
    /// some `let` generalizes them.
    left_open: VarSet,
    /// Whether the first pass spread onto a row that only it may treat as lacking the label.
    assumed_lacks: bool,
    /// The frames of every `go` under way, each one's above its caller's.
    frames: Vec<Frame<'a>>,
}

/// How a variable only `/` constrains is written.
#[derive(Clone, Copy)]
enum Quot<'a> {
    /// As the variable, each of them: to read what every use instantiates it at.
    Var,
    /// As `Float`, which a numeral beside it needs, unless it is one of these, which some use
    /// gives a type that is not a number, as when a record is divided through it.
    FloatExcept(&'a BTreeSet<TypeVar>),
}

fn sort_of(kinds: Option<&Kinds>) -> Sort {
    let mut best = (0, Sort::Any);
    for kind in kinds.into_iter().flat_map(|k| k.iter()) {
        let rank = match kind {
            Kind::Quot => (4, Sort::Quot),
            Kind::Literal => (3, Sort::Literal),
            Kind::Numeric => (2, Sort::Numeric),
            Kind::Eq => (1, Sort::Eq),
            _ => (0, Sort::Any),
        };
        if rank.0 > best.0 {
            best = rank;
        }
    }
    best.1
}

/// What a group is applied to at one of its parameters.
enum Param<'t> {
    Of(&'t Ty),
    /// A host tag an open variant does not name: see `unnamed_tag`.
    Unnamed(TypeVar, usize),
}

fn tail_var(row: &Row) -> Option<TypeVar> {
    match row {
        Row::Extend { rest, .. } => tail_var(rest),
        Row::Var(v) => Some(*v),
        _ => None,
    }
}

fn bop(op: BinOp) -> Bop {
    match op {
        BinOp::Add => Bop::Add,
        BinOp::Sub => Bop::Sub,
        BinOp::Mul => Bop::Mul,
        BinOp::Div => Bop::Div,
        BinOp::FloorDiv => Bop::FDiv,
        BinOp::Mod => Bop::Rem,
        BinOp::Lt => Bop::Lt,
        BinOp::Lte => Bop::Lte,
        BinOp::Gt => Bop::Gt,
        BinOp::Gte => Bop::Gte,
        BinOp::Eq => Bop::Eq,
        BinOp::Ne => Bop::Ne,
    }
}

/// The core term a `let` may generalize (`is_gen_value` on the term it becomes).
fn is_value(core: &Core) -> bool {
    match core {
        Core::Node(_, e) | Core::ToFloat(e) | Core::Meth(e) => is_value(e),
        Core::Var(_)
        | Core::Host(_)
        | Core::Num(_)
        | Core::Float
        | Core::Str(_)
        | Core::Unit
        | Core::Bool(_)
        | Core::Abs(_) => true,
        Core::Rec(fields) => fields.iter().all(|(_, v)| is_value(v)),
        Core::Letrec(fields, body) => fields.iter().all(|(_, v)| is_value(v)) && is_value(body),
        Core::Con(_, _, slots) => slots.iter().all(is_value),
        Core::Spread(base, _, value) => is_value(base) && is_value(value),
        _ => false,
    }
}

/// A `let` of a function or a bare numeral generalizes the variables of its type whatever
/// their sort (`let_open`).
fn is_open(core: &Core) -> bool {
    match core {
        Core::Node(_, e) => is_open(e),
        _ => matches!(core, Core::Abs(_) | Core::Num(_)),
    }
}

fn node_id(core: &Core) -> Option<ExprId> {
    match core {
        Core::Node(meta, inner) => meta.id.or_else(|| node_id(inner)),
        _ => None,
    }
}

fn slot_ty(types: &mut Types, w: &cx::Group, ts: &[Id], code: u32) -> Id {
    match code {
        0 => {
            let spine = types.spine(ts);
            types.grp(w, spine)
        }
        1 => INT,
        2 => FLOAT,
        3 => BOOL,
        4 => UNIT,
        5 => STRING,
        _ => ts.get((code - 6) as usize).copied().unwrap_or(UNIT),
    }
}

/// `tag_payload`: `Unit` for a bare tag or one outside the group, otherwise the closed record of
/// its slots labelled by position.
fn tag_payload(types: &mut Types, w: &cx::Group, ts: &[Id], tag: usize) -> Id {
    let slots = w.tags.get(tag).map(Vec::as_slice).unwrap_or_default();
    if slots.is_empty() {
        return UNIT;
    }
    let mut row = EMPTY;
    for (i, code) in slots.iter().enumerate().rev() {
        let t = slot_ty(types, w, ts, *code);
        row = types.ext(i as Label, t, row);
    }
    types.record(row)
}

/// The first entry of `row` labelled `l`: the presence it carries (`None` for a plain field),
/// its type, and the row without it.
fn split_label(types: &mut Types, row: Id, l: Label) -> Option<(Option<Id>, Id, Id)> {
    let read = types.entries(row);
    let at = read.entries.iter().position(|e| e.0 == l)?;
    let (_, presence, t) = read.entries[at];
    let mut rest = row;
    for _ in 0..=at {
        rest = match types.node(rest) {
            Node::Ext(_, _, rest) | Node::Maybe(_, _, _, rest) => *rest,
            _ => return None,
        };
    }
    for (l, p, t) in read.entries[..at].iter().rev() {
        rest = types.entry(*l, *p, *t, rest);
    }
    Some((presence, t, rest))
}

/// `rm`: the field `l` of `row` and the row without it, when it is surely there.
fn rm(types: &mut Types, l: Label, row: Id) -> Option<(Id, Id)> {
    let (presence, t, rest) = split_label(types, row, l)?;
    presence.is_none_or(|p| p == UNIT).then_some((t, rest))
}

/// `rlacksD`: whether `row` lacks the label `l` in `d`.
fn rlacks_d(types: &Types, d: &Denv, l: Label, row: Id) -> bool {
    match types.node(row) {
        Node::RowVar(v) => d.rk_lacks(*v, l),
        Node::Ext(l2, _, rest) => l != *l2 && rlacks_d(types, d, l, *rest),
        Node::Maybe(l2, p, _, rest) => (l != *l2 || *p == BOOL) && rlacks_d(types, d, l, *rest),
        _ => true,
    }
}

/// A type that stands where a quantified variable of this sort may.
fn witness(s: &Scheme, a: Atom) -> Id {
    match goat_cert::env::sortfn(&s.sk, a) {
        Sort::Quot => FLOAT,
        Sort::Literal | Sort::Numeric => INT,
        Sort::Eq | Sort::Any => UNIT,
    }
}

/// A part of a pattern still to be matched.
enum Part {
    Type(Id, Id),
    Row(Id, Id),
    /// What a row variable of the pattern is given: the entries the pattern left over, before
    /// this tail.
    Rest(Atom, Vec<(Label, Option<Id>, Id)>, Id),
}

struct Matcher<'a> {
    types: &'a mut Types,
    tq: &'a BTreeSet<Atom>,
    rq: &'a BTreeSet<Atom>,
    cs: TypeMap,
    cr: RowMap,
    /// The pairs already matched, which say nothing more when they recur.
    seen: HashSet<(Id, Id)>,
}

impl<'a> Matcher<'a> {
    fn new(types: &'a mut Types, tq: &'a BTreeSet<Atom>, rq: &'a BTreeSet<Atom>) -> Self {
        Matcher {
            types,
            tq,
            rq,
            cs: TypeMap::new(),
            cr: RowMap::new(),
            seen: HashSet::new(),
        }
    }

    /// Matches `pattern` against `actual`, its parts first to last: the first type a variable
    /// meets is the one it is given. A type is as deep as its function has parameters, so the
    /// parts still to do are on the heap.
    fn typ(&mut self, pattern: Id, actual: Id) {
        let mut left = vec![Part::Type(pattern, actual)];
        while let Some(part) = left.pop() {
            let at = left.len();
            match part {
                Part::Type(pattern, actual) => self.parts(pattern, actual, &mut left),
                Part::Row(pattern, actual) => self.row(pattern, actual, &mut left),
                Part::Rest(r, entries, tail) => {
                    let rest = entries
                        .into_iter()
                        .rev()
                        .fold(tail, |rest, (l, p, t)| self.types.entry(l, p, t, rest));
                    self.cr.entry(r).or_insert(rest);
                }
            }
            left[at..].reverse();
        }
    }

    fn parts(&mut self, pattern: Id, actual: Id, left: &mut Vec<Part>) {
        if !self.types.has_vars(pattern) {
            return;
        }
        if let Node::Var(a) = *self.types.node(pattern)
            && self.tq.contains(&a)
        {
            self.cs.entry(a).or_insert(actual);
            return;
        }
        if !self.seen.insert((pattern, actual)) {
            return;
        }
        match (
            self.types.node(pattern).clone(),
            self.types.node(actual).clone(),
        ) {
            (Node::Mu(_), _) | (_, Node::Mu(_)) => {
                let pattern = self.types.unrolled(pattern);
                let actual = self.types.unrolled(actual);
                left.push(Part::Type(pattern, actual));
            }
            (Node::Arrow(p1, p2), Node::Arrow(a1, a2)) => {
                left.extend([Part::Type(p1, a1), Part::Type(p2, a2)]);
            }
            (Node::Record(p), Node::Record(a)) => left.push(Part::Row(p, a)),
            (Node::Grp(_, p), Node::Grp(_, a)) => left.push(Part::Type(p, a)),
            _ => {}
        }
    }

    fn row(&mut self, pattern: Id, actual: Id, left: &mut Vec<Part>) {
        let read = self.types.entries(actual);
        let (mut entries, tail) = (read.entries, read.tail);
        let mut at = pattern;
        loop {
            match *self.types.node(at) {
                Node::Ext(l, t, rest) => {
                    if let Some(pos) = entries.iter().position(|e| e.0 == l) {
                        let (_, _, field) = entries.remove(pos);
                        left.push(Part::Type(t, field));
                    }
                    at = rest;
                }
                Node::Maybe(l, p, t, rest) => {
                    if let Some(pos) = entries.iter().position(|e| e.0 == l) {
                        let (_, pres, field) = entries.remove(pos);
                        left.push(Part::Type(p, pres.unwrap_or(UNIT)));
                        left.push(Part::Type(t, field));
                    } else {
                        left.push(Part::Type(p, BOOL));
                    }
                    at = rest;
                }
                Node::RowVar(r) if self.rq.contains(&r) => {
                    left.push(Part::Rest(r, entries, tail));
                    return;
                }
                _ => return,
            }
        }
    }
}

impl<'a> Exporter<'a> {
    fn fresh(&mut self) -> Atom {
        self.next += 1;
        self.next - 1
    }

    fn label(&mut self, name: &str) -> Label {
        if let Some(label) = self.label_ids.get(name) {
            return *label as Label;
        }
        let label = label_number(name, self.label_ids.len());
        self.label_ids.insert(name.to_string(), label);
        label as Label
    }

    fn grounded(&mut self, v: TypeVar) -> bool {
        match &self.ground {
            Some(quantified) => !quantified.contains(&v),
            None => {
                self.left_open.insert(v);
                false
            }
        }
    }

    /// The sort of a type variable; one that stands for a row's unnamed tag has the row's.
    fn var_sort(&self, a: Atom) -> Sort {
        match self.tail_vars.get(&a) {
            Some(row) => sort_of(self.typed.row_var_kinds.get(row)),
            None => sort_of(self.typed.var_kinds.get(&self.names.variable(a))),
        }
    }

    /// The parameter of the host group's `j`th payload tag in an open variant that ends in `row`
    /// and does not name the tag. It is a type variable fixed by the two, generalized and
    /// instantiated with the row, so one value can be used at two sets of tags.
    fn unnamed_tag(&mut self, row: TypeVar, j: usize) -> R<Id> {
        let stride = self.groups[0].params as u64;
        let a = u64::from(FIRST_TAIL_VAR) + u64::from(row) * stride + j as u64;
        let a = Atom::try_from(a).map_err(|_| Failure::Gap("too many open host variants"))?;
        self.tail_vars.insert(a, row);
        Ok(if self.grounded(a) {
            UNIT
        } else {
            self.types.var(a)
        })
    }

    fn var_typ(&mut self, v: TypeVar) -> Id {
        if let Some(pos) = self.binders.iter().rposition(|b| *b == v) {
            return self.types.bvar((self.binders.len() - 1 - pos) as u32);
        }
        let sort = sort_of(self.typed.var_kinds.get(&v));
        if sort == Sort::Quot
            && let Quot::FloatExcept(kept) = self.quot
            && !kept.contains(&v)
        {
            return FLOAT;
        }
        if !self.grounded(v) {
            return self.types.var(self.names.atom(v));
        }
        match sort {
            Sort::Quot => FLOAT,
            Sort::Literal | Sort::Numeric => INT,
            Sort::Eq | Sort::Any => UNIT,
        }
    }

    fn foreign_typ(&mut self, name: &str) -> Id {
        let at = match self.foreign.iter().position(|n| n == name) {
            Some(at) => at,
            None => {
                self.foreign.push(name.to_string());
                self.foreign.len() - 1
            }
        };
        let w = Arc::new(cx::Gdecl {
            name: FOREIGN_GROUP + at as u32,
            tags: vec![Vec::new()],
        });
        self.types.grp(&w, UNIT)
    }

    fn boundary_typ(&mut self, b: &Boundary) -> Id {
        match b {
            Boundary::Number => FLOAT,
            Boundary::Int => INT,
            Boundary::Bool => BOOL,
            Boundary::Unit => UNIT,
            Boundary::Str => STRING,
            Boundary::Foreign(name) => self.foreign_typ(name),
        }
    }

    /// The checker's type `ty` as a certificate writes it. A method takes its receiver as the
    /// verifier's row says, which needs equal recursive types written alike (`spelling`).
    fn typ(&mut self, ty: &Ty) -> R<Id> {
        let translated = self.translate(ty)?;
        if self.objects.is_empty() || !self.types.has_mu(translated) {
            return Ok(translated);
        }
        self.spellings
            .of(self.types, translated, &self.objects)
            .ok_or_else(|| Failure::Internal("a recursive type is too large to write".into()))
    }

    /// `ty` in the calculus's types, each `mu` where the checker's binder is.
    fn translate(&mut self, ty: &Ty) -> R<Id> {
        Ok(match ty {
            Ty::Int => INT,
            Ty::Float => FLOAT,
            Ty::Str => STRING,
            Ty::Bool => BOOL,
            Ty::Unit => UNIT,
            Ty::Var(v) => self.var_typ(*v),
            Ty::Func(params, ret) => {
                let mut t = self.translate(ret)?;
                if params.is_empty() {
                    t = self.types.arrow(UNIT, t);
                }
                for p in params.iter().rev() {
                    let p = self.translate(p)?;
                    t = self.types.arrow(p, t);
                }
                t
            }
            Ty::Record(row) => {
                let row = self.row(row)?;
                self.types.record(row)
            }
            Ty::Variant(row) => self.variant(row, None)?,
            Ty::Rec(binder, body) => self.recursive(*binder, body)?,
            Ty::Foreign(name) => self.foreign_typ(name),
        })
    }

    /// `translate` of a recursive type, done once for the mentions that share its body: every
    /// method of a record mentions the whole record.
    fn recursive(&mut self, binder: TypeVar, body: &Arc<Ty>) -> R<Id> {
        let key = (Arc::as_ptr(body), binder, self.binders.clone());
        if let Some(known) = self.bodies.get(&key)
            && (known.naming == self.names.changes() || !self.types.has_vars(known.id))
        {
            return Ok(known.id);
        }
        self.types.bodies += 1;
        let id = match &**body {
            Ty::Variant(row) => self.variant(row, Some(binder))?,
            _ => {
                self.saw_mu = true;
                self.binders.push(binder);
                let translated = self.translate(body);
                self.binders.pop();
                self.types.mu(translated?)
            }
        };
        let translated = Translated {
            id,
            naming: self.names.changes(),
            _body: body.clone(),
        };
        self.bodies.insert(key, translated);
        Ok(id)
    }

    /// The scheme of `channel`, `bounded_channel` or `spawn`: `forall a h.` over the record of
    /// methods that each take the handle's type `h` first (ADR 0048; `host_poly` in the
    /// calculus, which `goat_cert` checks the host entry against).
    fn task_scheme(&mut self, task: Builtin) -> R<Scheme> {
        let (a, h) = (self.fresh(), self.fresh());
        let (message, handle) = (self.types.var(a), self.types.var(h));
        let option = self.prelude_group(["None", "Some"])?;
        let [send, receive, try_receive] =
            ["send", "receive", "try_receive"].map(|l| self.label(l));
        let received = match task {
            Builtin::Spawn => {
                let result = self.prelude_group(["Ok", "Err"])?;
                let spine = self.types.spine(&[message, STRING]);
                self.types.grp(&result, spine)
            }
            _ => message,
        };
        let spine = self.types.spine(&[received]);
        let found = self.types.grp(&option, spine);
        let receiving = self.types.arrow(handle, received);
        let trying = self.types.arrow(handle, found);
        let trying = self.types.ext(try_receive, trying, EMPTY);
        let receives = self.types.ext(receive, receiving, trying);
        let body = match task {
            Builtin::Spawn => {
                let running = self.types.arrow(UNIT, message);
                let handle = self.types.record(receives);
                self.types.arrow(running, handle)
            }
            _ => {
                let sending = self.types.arrow(message, UNIT);
                let sending = self.types.arrow(handle, sending);
                let row = self.types.ext(send, sending, receives);
                let channel = self.types.record(row);
                let bound = match task {
                    Builtin::BoundedChannel => INT,
                    _ => UNIT,
                };
                self.types.arrow(bound, channel)
            }
        };
        Ok(Scheme {
            tq: BTreeSet::from([a, h]),
            ..Scheme::mono(body)
        })
    }

    fn prelude_group(&mut self, tags: [&str; 2]) -> R<cx::Group> {
        let at = self
            .group_index(&tags.map(|tag| (tag, &Ty::Unit)))
            .ok_or(Failure::Gap("a handle without the prelude's groups"))?;
        self.gdecl(at)
    }

    fn row(&mut self, row: &Row) -> R<Id> {
        Ok(match row {
            Row::Empty => EMPTY,
            Row::Var(v) if self.grounded(*v) => EMPTY,
            Row::Var(v) => self.types.row_var(self.names.atom(*v)),
            Row::Extend {
                label, field, rest, ..
            } => {
                let l = self.label(label);
                let field = self.translate(field)?;
                let rest = self.row(rest)?;
                self.types.ext(l, field, rest)
            }
            Row::Maybe {
                label,
                pres,
                field,
                rest,
                ..
            } => {
                let l = self.label(label);
                let p = self.var_typ(*pres);
                let field = self.translate(field)?;
                let rest = self.row(rest)?;
                self.types.maybe(l, p, field, rest)
            }
        })
    }

    fn group_index(&mut self, tags: &[(&str, &Ty)]) -> Option<usize> {
        let fits = |g: &Arc<Group>| {
            g.tags.len() == tags.len()
                && g.tags.iter().all(|(t, _)| tags.iter().any(|(l, _)| l == t))
        };
        if let Some(at) = self.groups.iter().position(fits) {
            return Some(at);
        }
        let found = self.typed.groups.iter().find(|g| fits(g))?.clone();
        self.groups.push(found);
        Some(self.groups.len() - 1)
    }

    /// The host's tag group, when it has every tag of `tags`.
    fn host_group_of(&self, tags: &[(&str, &Ty)]) -> Option<usize> {
        let host = self.groups.first().filter(|_| self.has_host_group)?;
        let has = |t: &str| host.tags.iter().any(|(n, _)| n == t);
        tags.iter().all(|(t, _)| has(t)).then_some(0)
    }

    fn gdecl(&mut self, at: usize) -> R<cx::Group> {
        if let Some(Some(w)) = self.decls.get(at) {
            return Ok(w.clone());
        }
        let slots = group_slots(&self.groups[at], true)
            .ok_or(Failure::Gap("a tag payload with no slot"))?;
        Ok(self.declare((at, slots)))
    }

    fn declare(&mut self, decl: GroupDecl) -> cx::Group {
        let at = decl.0;
        let w = Arc::new(group_decl_of(&decl));
        if self.decls.len() <= at {
            self.decls.resize(at + 1, None);
        }
        self.decls[at] = Some(w.clone());
        w
    }

    /// A variant of a declared group, as the group applied to the types in its parameter slots.
    fn variant(&mut self, row: &Row, binder: Option<TypeVar>) -> R<Id> {
        let closed = row.closed_fields();
        let tags = closed
            .clone()
            .or_else(|| self.has_host_group.then(|| tags_before_tail(row)))
            .ok_or(Failure::Gap("an open variant type"))?;
        let declared = closed.and_then(|_| self.group_index(&tags));
        let at = declared
            .or_else(|| self.host_group_of(&tags))
            .ok_or(Failure::Gap("a variant no declared group has"))?;
        let host = self.has_host_group && at == 0;
        let group = self.groups[at].clone();
        let mut params = vec![None; group.params];
        let mut coded = Vec::new();
        for (tag, pattern) in &group.tags {
            let Some((_, actual)) = tags.iter().find(|(l, _)| l == tag) else {
                if host {
                    continue;
                }
                return internal("a group tag is missing");
            };
            read_params(pattern, actual, &mut params);
            coded.extend(uncoded_slots(&group, pattern, actual));
        }
        let unit = Ty::Unit;
        let w = self.gdecl(at)?;
        // A parameter that occurs only inside a compound slot is named by no slot code.
        let unnamed = |j: usize| !w.tags.iter().flatten().any(|code| *code as usize == 6 + j);
        let open = tail_var(row).filter(|_| host);
        let params = params
            .into_iter()
            .enumerate()
            .map(|(j, p)| match (p, open) {
                (Some(ty), _) => Ok(Param::Of(ty)),
                (None, Some(row_var)) => Ok(Param::Unnamed(row_var, j)),
                (None, None) if host || unnamed(j) => Ok(Param::Of(&unit)),
                (None, None) => internal("a group parameter has no type"),
            })
            .collect::<R<Vec<_>>>();
        let mut params = params?;
        params.extend(coded.into_iter().map(Param::Of));
        let knot = binder.filter(|b| {
            params.iter().any(|p| {
                let Param::Of(p) = p else { return false };
                let mut free = BTreeSet::new();
                p.free_vars(&mut free);
                free.contains(b)
            })
        });
        if let Some(binder) = knot {
            self.saw_mu = true;
            self.binders.push(binder);
        }
        let ts: R<Vec<Id>> = params
            .into_iter()
            .map(|p| match p {
                Param::Of(ty) => self.translate(ty),
                Param::Unnamed(row_var, j) => self.unnamed_tag(row_var, j),
            })
            .collect();
        if knot.is_some() {
            self.binders.pop();
        }
        let spine = self.types.spine(&ts?);
        let t = self.types.grp(&w, spine);
        Ok(if knot.is_some() { self.types.mu(t) } else { t })
    }

    fn node_typ(&mut self, id: ExprId) -> R<Option<Id>> {
        match self.typed.node_types.get(&id) {
            Some(ty) => Ok(Some(self.typ(ty)?)),
            None => Ok(None),
        }
    }

    fn enter(&mut self, scheme: Scheme) {
        self.count_free(&scheme, true);
        self.scope.push(Rc::new(scheme));
    }

    fn leave(&mut self) {
        if let Some(scheme) = self.scope.pop() {
            self.count_free(&scheme, false);
        }
    }

    fn count_free(&mut self, scheme: &Scheme, entering: bool) {
        let free = self.types.free(scheme.body);
        for (vars, bound, counts) in [
            (&free.types, &scheme.tq, &mut self.scope_free_t),
            (&free.rows, &scheme.rq, &mut self.scope_free_r),
        ] {
            for &a in vars.iter().filter(|a| !bound.contains(a)) {
                if entering {
                    *counts.entry(a).or_default() += 1;
                } else if let Some(n) = counts.get_mut(&a) {
                    *n -= 1;
                    if *n == 0 {
                        counts.remove(&a);
                    }
                }
            }
        }
    }

    /// The variables of `t` free in neither the context nor `pinned`.
    fn quantify(&mut self, t: Id, pinned: &BTreeSet<Atom>) -> (BTreeSet<Atom>, BTreeSet<Atom>) {
        let free = self.types.free(t);
        let open = |vars: &[Atom], scope: &MixMap<Atom, usize>| {
            vars.iter()
                .copied()
                .filter(|a| !scope.contains_key(a) && !pinned.contains(a))
                .collect()
        };
        (
            open(&free.types, &self.scope_free_t),
            open(&free.rows, &self.scope_free_r),
        )
    }

    /// The sort of each generalized type variable and the row kind of each row variable.
    fn kinds(&mut self, vt: &BTreeSet<Atom>, vr: &BTreeSet<Atom>) -> (CSort, CRKind) {
        self.note_quantified(vt, vr);
        let ks = vt
            .iter()
            .map(|a| (*a, self.var_sort(*a)))
            .filter(|(_, s)| *s != Sort::Any)
            .collect();
        let mut rks = CRKind::new();
        for r in vr {
            let kind = self.row_kind(*r);
            if kind.sort != Sort::Any || !kind.lacks.is_empty() {
                rks.push((*r, kind));
            }
        }
        (ks, rks)
    }

    fn row_kind(&mut self, r: Atom) -> RKind {
        let typed = self.typed;
        let r = self.names.variable(r);
        RKind {
            sort: sort_of(typed.row_var_kinds.get(&r)),
            lacks: typed
                .row_lacks
                .get(&r)
                .into_iter()
                .flatten()
                .map(|l| self.label(l))
                .collect(),
        }
    }

    /// Records the variables a binding quantifies, for the second pass to leave as variables.
    fn note_quantified(&mut self, vt: &BTreeSet<Atom>, vr: &BTreeSet<Atom>) {
        let names = &self.names;
        let variables = vt.iter().chain(vr).map(|a| names.variable(*a));
        self.quantified.extend(variables);
    }

    /// Names each of `vars` that a binding here may quantify: one with no name yet that no
    /// scheme in scope leaves free.
    fn introduce(&mut self, vars: impl IntoIterator<Item = TypeVar>) {
        for v in vars {
            let free = |counts: &MixMap<Atom, usize>| counts.contains_key(&v);
            if !free(&self.scope_free_t) && !free(&self.scope_free_r) {
                self.names.introduce(v);
            }
        }
    }

    /// The instantiation under which `pattern`, a type built from the scheme's body, is
    /// `actual`.
    fn instance(&mut self, s: &Scheme, pattern: Id, actual: Option<Id>) -> (TypeMap, RowMap) {
        let mut m = Matcher::new(self.types, &s.tq, &s.rq);
        if let Some(actual) = actual
            && !(s.tq.is_empty() && s.rq.is_empty())
        {
            m.typ(pattern, actual);
        }
        let (mut cs, mut cr) = (m.cs, m.cr);
        for &a in &s.tq {
            cs.entry(a).or_insert_with(|| witness(s, a));
        }
        for &r in &s.rq {
            cr.entry(r).or_insert(EMPTY);
        }
        (cs, cr)
    }

    /// `out` at the type `want`, by a conversion the verifier judges.
    fn fit(&mut self, out: Out, want: Option<Id>) -> Out {
        match want {
            Some(want) => Self::converted(out, want),
            None => out,
        }
    }

    fn converted((e, dv, t): Out, to: Id) -> Out {
        if t == to {
            return (e, dv, t);
        }
        let deriv = Deriv::Conv { to, inner: bx(dv) };
        (e, deriv, to)
    }

    /// A recursive type's value at the type its unrolling shows; any other as it is.
    fn unfolded(&mut self, out: Out) -> Out {
        let head = self.types.head(out.2);
        Self::converted(out, head)
    }

    fn var_use(&mut self, i: u32, field: Option<Label>, want: Option<Id>) -> R<Out> {
        let Some(at) = self.scope.len().checked_sub(i as usize + 1) else {
            return internal("a variable has no binder");
        };
        let scheme = Rc::clone(&self.scope[at]);
        let pattern = match field {
            None => scheme.body,
            Some(l) => match self.types.as_record(scheme.body) {
                Some(r) => match self.types.entry_type(r, l) {
                    Some(t) => t,
                    None => return internal("a group has no such member"),
                },
                None => return internal("a group is not a record"),
            },
        };
        let (cs, cr) = self.instance(&scheme, pattern, want);
        let t = self.types.ap(&cs, &cr, scheme.body);
        let dv = Deriv::Var {
            cs: cs.into_iter().collect(),
            cr: cr.into_iter().collect(),
        };
        Ok((Exp::Bvar(i), dv, t))
    }

    /// `core` typed, at the type `want` when there is one. The part of a term that carries its
    /// depth is walked into with a loop; the other parts are typed by calls.
    fn go(&mut self, d: &Denv, mut core: &'a Core, mut want: Option<Id>) -> R<Out> {
        let under = self.frames.len();
        let mut out = loop {
            match core {
                Core::Node(meta, inner) if meta.diverge => {
                    let message = match &**inner {
                        Core::App(_, message) => Some(&**message),
                        _ => None,
                    };
                    break self.diverge(d, message, want)?;
                }
                Core::Node(meta, inner) => match &**inner {
                    Core::Let(v, b) if meta.symbol.is_some() => {
                        let frame = self.let_(d, meta.symbol, v)?;
                        self.frames.push(frame);
                        core = b;
                    }
                    _ => {
                        if let Some(id) = meta.id
                            && let Some(node) = self.node_typ(id)?
                        {
                            self.frames.extend(want.map(Frame::Fit));
                            want = Some(node);
                        }
                        core = inner;
                    }
                },
                Core::Let(v, b) => {
                    let frame = self.let_(d, None, v)?;
                    self.frames.push(frame);
                    core = b;
                }
                Core::Letrec(fields, body) => {
                    let group = Box::new(self.letrec(d, fields)?);
                    self.frames.push(Frame::Letrec(group));
                    core = body;
                }
                Core::Abs(body) => {
                    let Some(mut whole) = want else {
                        return internal("a function has no function type");
                    };
                    while let Node::Mu(_) = self.types.node(whole) {
                        let unrolled = self.types.unrolled(whole);
                        if unrolled == whole {
                            break;
                        }
                        self.frames.push(Frame::Fit(whole));
                        whole = unrolled;
                    }
                    let Node::Arrow(t1, t2) = *self.types.node(whole) else {
                        return internal("a function has no function type");
                    };
                    let x = self.fresh();
                    self.enter(Scheme::mono(t1));
                    self.frames.push(Frame::Abs { x, t1, whole });
                    core = body;
                    want = Some(t2);
                }
                Core::App(f, a) => {
                    self.frames.extend(want.map(Frame::Fit));
                    self.frames.push(Frame::App(a));
                    core = f;
                    want = None;
                }
                Core::If(c, a, b) => {
                    let (ce, cd, _) = self.go(d, c, Some(BOOL))?;
                    let cond = Box::new((ce, cd));
                    self.frames.push(Frame::If { cond, otherwise: b });
                    core = a;
                }
                _ => {
                    let out = self.rule(d, core, want)?;
                    break self.fit(out, want);
                }
            }
        };
        while self.frames.len() > under
            && let Some(frame) = self.frames.pop()
        {
            out = self.close(d, frame, out)?;
        }
        Ok(out)
    }

    /// The term of `frame` around `out`.
    fn close(&mut self, d: &Denv, frame: Frame<'a>, out: Out) -> R<Out> {
        Ok(match frame {
            Frame::Fit(want) => Self::converted(out, want),
            Frame::Let { x, bound } => {
                self.leave();
                bound.around(x, out)
            }
            Frame::Letrec(group) => {
                self.leave();
                group.around(out)
            }
            Frame::Abs { x, t1, whole } => {
                self.leave();
                let (be, bd, _) = out;
                let body = bx(bd);
                (Exp::Abs(bx(be)), Deriv::Abs { x, t1, body }, whole)
            }
            Frame::App(a) => {
                let (fe, fd, ft) = self.unfolded(out);
                let Node::Arrow(t1, t2) = *self.types.node(ft) else {
                    return internal("the callee is not a function");
                };
                let (ae, ad, _) = self.go(d, a, Some(t1))?;
                (Exp::App(bx(fe), bx(ae)), Deriv::App(bx(fd), bx(ad)), t2)
            }
            Frame::If { cond, otherwise } => {
                let (ae, ad, at) = out;
                let (be, bd, _) = self.go(d, otherwise, Some(at))?;
                let (ce, cd) = *cond;
                (
                    Exp::Ite(bx(ce), bx(ae), bx(be)),
                    Deriv::If(bx(cd), bx(ad), bx(bd)),
                    at,
                )
            }
        })
    }

    /// The type of `core` at its own node when it has one, else `want`.
    fn own_type(&mut self, core: &Core, want: Option<Id>) -> R<Option<Id>> {
        Ok(match node_id(core) {
            Some(id) => self.node_typ(id)?.or(want),
            None => want,
        })
    }

    fn rule(&mut self, d: &Denv, core: &'a Core, want: Option<Id>) -> R<Out> {
        match core {
            Core::Node(..)
            | Core::Let(..)
            | Core::Letrec(..)
            | Core::Abs(_)
            | Core::App(..)
            | Core::If(..) => self.go(d, core, want),
            Core::Var(i) => self.var_use(*i as u32, None, want),
            Core::Host(k) => {
                let (atom, scheme) = self.hosts[*k].clone();
                let (cs, cr) = self.instance(&scheme, scheme.body, want);
                let t = self.types.ap(&cs, &cr, scheme.body);
                let deriv = Deriv::Var {
                    cs: cs.into_iter().collect(),
                    cr: cr.into_iter().collect(),
                };
                Ok((Exp::Fvar(atom), deriv, t))
            }
            Core::Num(n) => {
                let t = want.unwrap_or(INT);
                Ok((Exp::Num(*n), Deriv::Num(t), t))
            }
            Core::Float => Ok((Exp::Dec, Deriv::Dec, FLOAT)),
            Core::Str(bytes) => Ok((Exp::Str(bytes.clone()), Deriv::Str, STRING)),
            Core::Unit => Ok((Exp::Unit, Deriv::Unit, UNIT)),
            Core::Bool(true) => Ok((Exp::True, Deriv::True, BOOL)),
            Core::Bool(false) => Ok((Exp::False, Deriv::False, BOOL)),
            Core::Bin(op, a, b) => {
                let (ae, ad, at) = self.go(d, a, None)?;
                let (be, bd, _) = self.go(d, b, Some(at))?;
                let op = bop(*op);
                let t = match op.kind() {
                    cx::BopKind::Cmp => BOOL,
                    _ => at,
                };
                Ok((Exp::Bin(bx(ae), op, bx(be)), Deriv::Bin(bx(ad), bx(bd)), t))
            }
            Core::ToFloat(e) => {
                let (ee, ed, _) = self.go(d, e, None)?;
                Ok((Exp::ToFloat(bx(ee)), Deriv::ToFloat(bx(ed)), FLOAT))
            }
            Core::Rec(fields) => self.record(d, fields, want),
            Core::Meth(e) => self.go(d, e, want),
            Core::Proj(e, label) => self.proj(d, e, *label as Label, want),
            Core::Slot(e, i) => self.proj(d, e, *i as Label, want),
            Core::Spread(base, label, value) => self.spread(d, base, *label as Label, value),
            Core::Restrict(e, label) => {
                let base = self.go(d, e, None)?;
                let (ee, ed, et) = self.unfolded(base);
                let Some(row) = self.types.as_record(et) else {
                    return internal("a restriction of a non-record");
                };
                let Some((_, rest)) = rm(self.types, *label as Label, row) else {
                    return internal("a restriction of a missing field");
                };
                Ok((
                    Exp::Restrict(bx(ee), *label as Label),
                    Deriv::Restrict(bx(ed)),
                    self.types.record(rest),
                ))
            }
            Core::Con(decl, tag, slots) => self.con(d, decl, *tag, slots, want),
            Core::Match(decl, scrutinee, arms, otherwise) => {
                self.match_(d, (decl, scrutinee, arms, otherwise.as_deref()), want)
            }
            Core::Try(..) => internal("a `?` that was not rewritten"),
        }
    }

    fn proj(&mut self, d: &Denv, e: &'a Core, label: Label, want: Option<Id>) -> R<Out> {
        let (ee, ed, et) = match e {
            Core::Var(i) => self.var_use(*i as u32, Some(label), want)?,
            _ => self.go(d, e, None)?,
        };
        let (ee, ed, et) = self.unfolded((ee, ed, et));
        let Some(row) = self.types.as_record(et) else {
            return internal("a projection of a non-record");
        };
        let Some((field, rest)) = rm(self.types, label, row) else {
            return internal("a projection of a missing field");
        };
        let row = self.types.ext(label, field, rest);
        let target = self.types.record(row);
        let (_, ed, _) = Self::converted((Exp::Unit, ed, et), target);
        Ok((Exp::Proj(bx(ee), label), Deriv::Proj(bx(ed)), field))
    }

    fn record(&mut self, d: &Denv, fields: &'a [(usize, Core)], want: Option<Id>) -> R<Out> {
        let mut exps = Vec::new();
        let mut derivs = Vec::new();
        let mut types = Vec::new();
        let mut methods = 0;
        let mut tail = EMPTY;
        let whole = want.map(|want| self.types.head(want));
        for (label, value) in fields {
            let method = matches!(value, Core::Meth(_));
            methods += usize::from(method);
            let mut out = self.go(d, value, None)?;
            if method && let Some(row) = whole.and_then(|t| self.types.as_record(t)) {
                let field = field_of(self.types, row, *label as Label);
                out = self.fit(out, field);
            }
            let (ve, vd, vt) = out;
            if method {
                tail = receiver_tail(self.types, vt, fields).unwrap_or(tail);
            }
            exps.push(Field {
                label: *label as Label,
                value: ve,
                method,
            });
            derivs.push(vd);
            types.push(vt);
        }
        let labelled: Vec<(Label, Id)> = fields
            .iter()
            .zip(types)
            .map(|((l, _), t)| (*l as Label, t))
            .collect();
        let row = self.types.row_of(labelled, EMPTY);
        let deriv = if methods == 0 {
            Deriv::Record(derivs)
        } else {
            Deriv::Obj {
                rt: tail,
                fuel: vec![1; methods],
                fields: derivs,
            }
        };
        Ok((Exp::Rec(exps), deriv, self.types.record(row)))
    }

    fn spread(&mut self, d: &Denv, base: &'a Core, label: Label, value: &'a Core) -> R<Out> {
        let base = self.go(d, base, None)?;
        let (be, bd, bt) = self.unfolded(base);
        let Some(row) = self.types.as_record(bt) else {
            return internal("a spread of a non-record");
        };
        // The first pass grounds nothing, so a row no `let` generalizes has no lacks in `d` yet;
        // the second writes it as the empty row.
        let lacks = rlacks_d(self.types, d, label, row);
        let open = self.ground.is_none() || lacks;
        if open && self.types.entry_type(row, label).is_none() {
            self.assumed_lacks |= !lacks;
            let (ve, vd, vt) = self.go(d, value, None)?;
            let row = self.types.ext(label, vt, row);
            let t = self.types.record(row);
            return Ok((
                Exp::Spread(bx(be), label, bx(ve)),
                Deriv::SpreadL(bx(bd), bx(vd)),
                t,
            ));
        }
        let Some((pres, field, rest)) = split_label(self.types, row, label) else {
            return internal("a spread of a record that may or may not have the field");
        };
        let row = self.types.maybe(label, pres.unwrap_or(UNIT), field, rest);
        let target = self.types.record(row);
        let (_, bd, _) = self.fit((Exp::Unit, bd, bt), Some(target));
        let (ve, vd, _) = self.go(d, value, Some(field))?;
        let row = self.types.ext(label, field, rest);
        Ok((
            Exp::Spread(bx(be), label, bx(ve)),
            Deriv::Spread(bx(bd), bx(vd)),
            self.types.record(row),
        ))
    }

    /// Types the value of a `let` and brings its name into scope for the body.
    fn let_(&mut self, d: &Denv, symbol: Option<Symbol>, v: &'a Core) -> R<Frame<'a>> {
        let x = self.fresh();
        let mut bound = self.bound(d, symbol, v)?;
        self.enter(bound.take_scheme());
        Ok(Frame::Let { x, bound })
    }

    /// The value of a `let`, generalized when it may be.
    #[inline(never)]
    fn bound(&mut self, d: &Denv, symbol: Option<Symbol>, v: &'a Core) -> R<Box<Bound>> {
        let outside = self.names.mark();
        let typed = self.typed;
        let checked = symbol.and_then(|s| typed.schemes.get(&s));
        if let Some(scheme) = checked
            && is_value(v)
        {
            let open = is_open(v);
            // A numeral's variable that this value does not open stays monomorphic, so it keeps
            // the checker's number: a name would be a later definition's too.
            self.introduce(
                scheme
                    .vars
                    .iter()
                    .copied()
                    .filter(|var| open || sort_of(typed.var_kinds.get(var)) != Sort::Literal),
            );
        }
        let t1 = match symbol {
            Some(_) if is_value(v) => self.own_type(v, None)?,
            _ => None,
        };
        let (ve, vd, vt, generalized) = match (symbol, t1) {
            (Some(_), Some(t1)) => {
                let free = self.types.free(t1);
                let kept: BTreeSet<Atom> = checked
                    .map(|s| s.vars.iter().copied().collect())
                    .unwrap_or_default();
                let mut pinned: BTreeSet<Atom> = free
                    .types
                    .iter()
                    .chain(&free.rows)
                    .copied()
                    .filter(|a| {
                        let row = self.tail_vars.get(a).copied();
                        !kept.contains(&row.unwrap_or_else(|| self.names.variable(*a)))
                    })
                    .collect();
                let (mut vt, vr) = self.quantify(t1, &pinned);
                if !is_open(v) {
                    vt.retain(|a| {
                        let literal = self.var_sort(*a) == Sort::Literal;
                        if literal {
                            pinned.insert(*a);
                        }
                        !literal
                    });
                }
                if vt.is_empty() && vr.is_empty() {
                    let (ve, vd, vt) = self.go(d, v, Some(t1))?;
                    (ve, vd, vt, None)
                } else {
                    let (ve, vd, vt, generalized) =
                        self.generalized(d, v, t1, &pinned, (vt, vr))?;
                    (ve, vd, vt, Some(generalized))
                }
            }
            _ => {
                let (ve, vd, vt) = self.go(d, v, None)?;
                (ve, vd, vt, None)
            }
        };
        self.names.end(outside);
        Ok(Box::new(Bound {
            exp: ve,
            deriv: vd,
            ty: vt,
            generalized,
        }))
    }

    /// `value` under the variables of `quantified`, and the scheme its `let` gives it.
    #[inline(never)]
    fn generalized(
        &mut self,
        d: &Denv,
        value: &'a Core,
        t1: Id,
        pinned: &BTreeSet<Atom>,
        (vt, vr): (BTreeSet<Atom>, BTreeSet<Atom>),
    ) -> R<(Exp, Deriv, Id, Generalized)> {
        let tm = pin_type(self.types, t1, pinned);
        let (ks, rks) = self.kinds(&vt, &vr);
        let inner = gen_env(d, &vt, &vr, &ks, &rks);
        let (ve, vd, t1) = self.go(&inner, value, Some(t1))?;
        let scheme = Scheme {
            tq: vt,
            rq: vr,
            body: t1,
            sk: ks.clone(),
        };
        let generalized = Generalized {
            scheme,
            tm,
            ks,
            rks,
        };
        Ok((ve, vd, t1, generalized))
    }

    /// Types a group of functions and brings it into scope for the body.
    fn letrec(&mut self, d: &Denv, fields: &'a [(usize, Core)]) -> R<TypedGroup> {
        let (p, q) = (self.fresh(), self.fresh());
        let mut fields: Vec<&(usize, Core)> = fields.iter().collect();
        fields.sort_by_key(|(label, _)| *label);
        let outside = self.names.mark();
        let mut free = BTreeSet::new();
        for (_, value) in &fields {
            if let Some(ty) = node_id(value).and_then(|id| self.typed.node_types.get(&id)) {
                ty.free_vars(&mut free);
            }
        }
        self.introduce(free);
        let mut field_types = Vec::new();
        for (_, value) in &fields {
            let Some(t) = self.own_type(value, None)? else {
                return internal("a group member has no type");
            };
            field_types.push(t);
        }
        let labelled: Vec<(Label, Id)> = fields
            .iter()
            .zip(&field_types)
            .map(|((l, _), t)| (*l as Label, *t))
            .collect();
        let row = self.types.row_of(labelled, EMPTY);
        let group = self.types.record(row);
        let (vt, vr) = self.quantify(group, &BTreeSet::new());
        let (ks, rks) = self.kinds(&vt, &vr);
        let inner = gen_env(d, &vt, &vr, &ks, &rks);
        self.enter(Scheme::mono(group));
        let mut exps = Vec::new();
        let mut derivs = Vec::new();
        for ((label, value), t) in fields.iter().zip(&field_types) {
            let (e, dv, _) = self.go(&inner, value, Some(*t))?;
            exps.push(Field {
                label: *label as Label,
                value: e,
                method: false,
            });
            derivs.push(dv);
        }
        self.leave();
        self.names.end(outside);
        self.enter(Scheme {
            tq: vt,
            rq: vr,
            body: group,
            sk: ks.clone(),
        });
        Ok(TypedGroup {
            row,
            ks,
            rks,
            p,
            q,
            functions: exps,
            derivs,
        })
    }

    /// A trap, which has every type: `letrec f = program(x) do f(x) done in f()`,
    /// or `f(message)` for a computed message.
    fn diverge(&mut self, d: &Denv, message: Option<&'a Core>, want: Option<Id>) -> R<Out> {
        let Some(t) = want else {
            return internal("a trap has no type");
        };
        let (arg, arg_d, arg_t) = match message {
            Some(message) => {
                let (exp, deriv, _) = self.go(d, message, Some(STRING))?;
                (exp, deriv, STRING)
            }
            None => (Exp::Unit, Deriv::Unit, UNIT),
        };
        let (p, q, x) = (self.fresh(), self.fresh(), self.fresh());
        let label = self.label("@trap");
        let trap = self.types.arrow(arg_t, t);
        let row = self.types.ext(label, trap, EMPTY);
        let group = self.types.record(row);
        // A variable with no sort and no missing label holds as written, so it needs no second
        // pass. Any other is grounded unless an enclosing binding quantifies it: the trap's
        // type can be the program's own, which nothing generalizes.
        let (mut vt, mut vr) = self.quantify(group, &BTreeSet::new());
        vt.retain(|a| self.var_sort(*a) == Sort::Any);
        vr.retain(|r| {
            let kind = self.row_kind(*r);
            kind.sort == Sort::Any && kind.lacks.is_empty()
        });
        self.note_quantified(&vt, &vr);
        let call = |depth| Exp::Proj(bx(Exp::Bvar(depth)), label);
        let functions = vec![Field {
            label,
            value: Exp::Abs(bx(Exp::App(bx(call(1)), bx(Exp::Bvar(0))))),
            method: false,
        }];
        let var = || Deriv::Var {
            cs: vec![],
            cr: vec![],
        };
        let fields = vec![Deriv::Abs {
            x,
            t1: arg_t,
            body: bx(Deriv::App(bx(Deriv::Proj(bx(var()))), bx(var()))),
        }];
        let letrec = |body| Deriv::Letrec {
            row,
            ks: vec![],
            rks: vec![],
            p,
            q,
            fields,
            body: bx(body),
        };
        // A computed message is applied outside the group, so its variables keep their depth.
        let (exp, deriv) = match message {
            Some(_) => (
                Exp::App(bx(Exp::Letrec(functions, bx(call(0)))), bx(arg)),
                Deriv::App(bx(letrec(Deriv::Proj(bx(var())))), bx(arg_d)),
            ),
            None => (
                Exp::Letrec(functions, bx(Exp::App(bx(call(0)), bx(arg)))),
                letrec(Deriv::App(bx(Deriv::Proj(bx(var()))), bx(arg_d))),
            ),
        };
        Ok((exp, deriv, t))
    }

    /// The declaration the reader read a `Con` or a `match` against.
    fn group_of(&mut self, decl: &GroupDecl) -> cx::Group {
        match self.decls.get(decl.0) {
            Some(Some(w)) => w.clone(),
            _ => self.declare(decl.clone()),
        }
    }

    fn con(
        &mut self,
        d: &Denv,
        decl: &GroupDecl,
        tag: usize,
        slots: &'a [Core],
        want: Option<Id>,
    ) -> R<Out> {
        if let Some(mu) = want
            && let Node::Mu(_) = self.types.node(mu)
        {
            let unrolled = self.types.unrolled(mu);
            let out = self.con(d, decl, tag, slots, Some(unrolled))?;
            return Ok(Self::converted(out, mu));
        }
        let w = self.group_of(decl);
        let ts = match want.map(|t| self.types.node(t)) {
            Some(Node::Grp(w2, spine)) if *w2 == w => self.types.unspine(*spine),
            _ => return internal("a tag is not at its group's type"),
        };
        let (pe, pd) = if slots.is_empty() {
            (Exp::Unit, Deriv::Unit)
        } else {
            let mut fields = Vec::new();
            let mut derivs = Vec::new();
            for (i, slot) in slots.iter().enumerate() {
                let code = decl.1[tag][i] as u32;
                let t = slot_ty(self.types, &w, &ts, code);
                let (se, sd, _) = self.go(d, slot, Some(t))?;
                fields.push(Field {
                    label: i as Label,
                    value: se,
                    method: false,
                });
                derivs.push(sd);
            }
            (Exp::Rec(fields), Deriv::Record(derivs))
        };
        let spine = self.types.spine(&ts);
        let t = self.types.grp(&w, spine);
        Ok((
            Exp::Con(w, tag as u32, bx(pe)),
            Deriv::Con { ts, inner: bx(pd) },
            t,
        ))
    }

    fn match_(
        &mut self,
        d: &Denv,
        (decl, scrutinee, arms, otherwise): (
            &GroupDecl,
            &'a Core,
            &'a [(usize, Core)],
            Option<&'a Core>,
        ),
        want: Option<Id>,
    ) -> R<Out> {
        let w = self.group_of(decl);
        let scrutinee = self.go(d, scrutinee, None)?;
        let (se, sd, st) = self.unfolded(scrutinee);
        let ts = match self.types.node(st) {
            Node::Grp(w2, spine) if *w2 == w => self.types.unspine(*spine),
            _ => return internal("a scrutinee is not at its group's type"),
        };
        let Some(result) = want else {
            return internal("a match has no type");
        };
        let mut cases = Vec::new();
        let mut derivs = Vec::new();
        for (tag, body) in arms {
            let x = self.fresh();
            let payload = tag_payload(self.types, &w, &ts, *tag);
            self.enter(Scheme::mono(payload));
            let out = self.go(d, body, Some(result));
            self.leave();
            let (be, bd, _) = out?;
            cases.push((*tag as u32, be));
            derivs.push(ArmDeriv { x, body: bd });
        }
        let default = match otherwise {
            Some(e) => {
                let (ee, ed, _) = self.go(d, e, Some(result))?;
                Some((bx(ee), bx(ed)))
            }
            None => None,
        };
        let (default_exp, default_deriv) = match default {
            Some((e, dv)) => (Some(e), Some(dv)),
            None => (None, None),
        };
        Ok((
            Exp::Match(
                w,
                bx(se),
                cx::Arms {
                    cases,
                    default: default_exp,
                },
            ),
            Deriv::Match {
                ts,
                result,
                scrutinee: bx(sd),
                arms: derivs,
                default: default_deriv,
            },
            result,
        ))
    }
}

/// A type that mentions each of `pinned`, so a `let` that keeps those variables monomorphic can
/// name them: a record with a field of each type variable and, for a row variable, a record
/// open on it.
fn pin_type(types: &mut Types, t: Id, pinned: &BTreeSet<Atom>) -> Id {
    let free = types.free(t);
    let mut fields: Vec<Id> = Vec::new();
    for a in free.types.iter().filter(|a| pinned.contains(a)) {
        fields.push(types.var(*a));
    }
    for r in free.rows.iter().filter(|r| pinned.contains(r)) {
        let row = types.row_var(*r);
        fields.push(types.record(row));
    }
    let labelled: Vec<(Label, Id)> = fields
        .into_iter()
        .enumerate()
        .map(|(i, f)| (i as Label, f))
        .collect();
    let row = types.row_of(labelled, EMPTY);
    types.record(row)
}

fn group_decl_of((name, slots): &GroupDecl) -> cx::Gdecl {
    cx::Gdecl {
        name: *name as u32,
        tags: slots
            .iter()
            .map(|tag| tag.iter().map(|c| *c as u32).collect())
            .collect(),
    }
}

/// A certificate whose types are numbers of the exporter's table.
struct Exported {
    host: Vec<(Atom, CScheme)>,
    exp: Exp,
    ty: Id,
    deriv: Deriv,
}

impl Exported {
    /// `types` is emptied once the certificate has its table, so that a large program's types
    /// are not held twice while they are verified.
    fn verify(mut self, types: &mut Types) -> Result<(), CertError> {
        let nodes = types.certificate(&mut self.ty, &mut self.deriv);
        drop(std::mem::take(types));
        let cert = Cert {
            host: self.host,
            nodes,
            exp: self.exp,
            ty: self.ty,
            deriv: self.deriv,
        };
        let verdict = goat_cert::check(&cert);
        dismantle(cert.exp, cert.deriv);
        verdict
    }
}

/// One export of a program.
struct Attempt {
    cert: Exported,
    quantified: VarSet,
    has_mu: bool,
    /// Whether a second pass, grounding what this one did not quantify, would write it otherwise.
    regrounds: bool,
}

/// One program being certified, and what is kept from one export of it to the next.
struct Certifying<'a> {
    checked: &'a Checked,
    core: &'a Core,
    reader: &'a Reader<'a>,
    types: Types,
    spellings: Spellings,
    exports: usize,
    /// What `types` held when the certificate took its table.
    verified: Option<(usize, usize)>,
}

fn exporter<'a>(
    typed: &'a Typed,
    reader: &Reader,
    types: &'a mut Types,
    spellings: &'a mut Spellings,
    quot: Quot<'a>,
    ground: Option<VarSet>,
) -> Exporter<'a> {
    let mut ex = Exporter {
        typed,
        types,
        decls: Vec::new(),
        label_ids: reader
            .labels
            .iter()
            .enumerate()
            .map(|(at, l)| (l.clone(), label_number(l, at)))
            .collect(),
        groups: reader.groups.clone(),
        has_host_group: reader.host_group.is_some(),
        foreign: Vec::new(),
        hosts: Vec::new(),
        next: 0,
        scope: Vec::new(),
        scope_free_t: MixMap::default(),
        scope_free_r: MixMap::default(),
        binders: Vec::new(),
        bodies: HashMap::new(),
        objects: Vec::new(),
        spellings,
        names: Names::default(),
        quot,
        tail_vars: HashMap::new(),
        quantified: VarSet::default(),
        ground,
        saw_mu: false,
        left_open: VarSet::default(),
        assumed_lacks: false,
        frames: Vec::new(),
    };
    for labels in &reader.objects {
        let labels = labels.iter().map(|l| ex.label(l)).collect();
        ex.objects.push(labels);
    }
    ex
}

fn run(
    program: &mut Certifying,
    ground: Option<VarSet>,
    records: &BTreeSet<TypeVar>,
) -> R<Attempt> {
    let Certifying {
        checked,
        core,
        reader,
        types,
        spellings,
        ..
    } = program;
    let typed = &checked.typed;
    let quot = Quot::FloatExcept(records);
    let mut ex = exporter(typed, reader, types, spellings, quot, ground);
    let mut host = Vec::new();
    for sig in &reader.host_sigs {
        let scheme = match sig {
            HostSig::Foreign(params, ret) => {
                let mut t = ex.boundary_typ(ret);
                if params.is_empty() {
                    t = ex.types.arrow(UNIT, t);
                }
                for p in params.iter().rev() {
                    let p = ex.boundary_typ(p);
                    t = ex.types.arrow(p, t);
                }
                Scheme::mono(t)
            }
            HostSig::Task(task) => ex.task_scheme(*task)?,
        };
        let atom = ex.fresh();
        let written = CScheme {
            tq: scheme.tq.clone(),
            rq: scheme.rq.clone(),
            body: ex.types.written(scheme.body),
            sk: Vec::new(),
            rk: Vec::new(),
        };
        ex.hosts.push((atom, Rc::new(scheme)));
        host.push((atom, written));
    }
    let built = ex
        .typ(&typed.root_ty)
        .and_then(|root| ex.go(&Denv::default(), core, Some(root)));
    match built {
        Ok((exp, deriv, ty)) => Ok(Attempt {
            cert: Exported {
                host,
                exp,
                ty,
                deriv,
            },
            regrounds: ex.assumed_lacks || !ex.left_open.is_subset(&ex.quantified),
            quantified: ex.quantified,
            has_mu: ex.saw_mu,
        }),
        Err(Failure::Internal(why)) if ex.saw_mu => Err(Failure::Recursive(why)),
        Err(e) => Err(e),
    }
}

impl Certifying<'_> {
    /// Exports the certificate, a second time when the first pass left something to ground.
    fn export(&mut self, records: &BTreeSet<TypeVar>) -> R<Attempt> {
        self.exports += 1;
        let first = run(self, None, records)?;
        if !first.regrounds {
            return Ok(first);
        }
        self.exports += 1;
        let second = run(self, Some(first.quantified), records);
        dismantle(first.cert.exp, first.cert.deriv);
        second
    }

    /// Exports the program and verifies it.
    fn certify(&mut self) -> Result<(), Failure> {
        let records = self.record_quotients();
        let attempt = self.export(&records).map_err(|e| match e {
            Failure::Internal(_) if self.reader.has_method() => {
                Failure::Gap("a method, whose receiver's type is recursive")
            }
            e => e,
        })?;
        let has_mu = attempt.has_mu;
        self.verified = Some((self.types.len(), self.types.bodies));
        attempt.cert.verify(&mut self.types).map_err(|refused| {
            if has_mu {
                Failure::Recursive(refused.to_string())
            } else {
                Failure::Verify(refused)
            }
        })
    }

    /// The variables only `/` constrains that some use, directly or through other such
    /// variables, instantiates at a type that is not a number.
    fn record_quotients(&mut self) -> BTreeSet<TypeVar> {
        let typed = &self.checked.typed;
        let quot = |v: &TypeVar| sort_of(typed.var_kinds.get(v)) == Sort::Quot;
        if !typed.var_kinds.keys().any(quot) {
            return BTreeSet::new();
        }
        let mut quotients = Quotients::default();
        let mut uses = Vec::new();
        for_each_node(&self.checked.root, &mut |e| {
            // A block that ends in a binding uses the name it binds, at the block's type.
            if let ExprKind::Var { symbol, .. }
            | ExprKind::Let {
                symbol, rest: None, ..
            } = e.kind
                && let Some(scheme) = typed.schemes.get(&symbol)
                && let Some(used) = typed.node_types.get(&e.id)
                && scheme.vars.iter().any(&quot)
            {
                uses.push((scheme, used));
            }
        });
        let (types, spellings) = (&mut self.types, &mut self.spellings);
        let mut ex = exporter(typed, self.reader, types, spellings, Quot::Var, None);
        for (scheme, used) in uses {
            // A type the calculus cannot write is the export's to report.
            let (Ok(general), Ok(used)) = (ex.translate(&scheme.ty), ex.translate(used)) else {
                continue;
            };
            let vars = scheme.vars.iter().copied().filter(&quot).collect();
            let rows = BTreeSet::new();
            let mut matcher = Matcher::new(ex.types, &vars, &rows);
            matcher.typ(general, used);
            for (var, image) in matcher.cs {
                let image = ex.types.head(image);
                quotients.instantiated(var, ex.types.node(image));
            }
        }
        quotients.records()
    }
}

#[cfg(not(target_arch = "wasm32"))]
const STACK: usize = 1 << 29;

/// What certifying a program cost, apart from its size.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Work {
    /// Times the term was typed: once per pass of each way of writing it.
    pub exports: usize,
    /// Distinct types given their one spelling.
    pub spellings: usize,
    /// Distinct types and rows listed in the exporter's table.
    pub listed: usize,
    /// Times a recursive type's body was put into the calculus's types.
    pub bodies: usize,
}

/// Exports the certificate of `checked` and verifies it, on a thread with a stack deep enough
/// for a long chain of bindings.
pub fn certify(checked: &Checked) -> Result<(), Failure> {
    certify_counting(checked, &mut Work::default())
}

/// [`certify`] that writes what it cost to `work`.
pub fn certify_counting(checked: &Checked, work: &mut Work) -> Result<(), Failure> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(STACK)
                .spawn_scoped(scope, || certify_here(checked, work))
                .map_err(|e| Failure::Internal(e.to_string()))?
                .join()
                .unwrap_or_else(|_| internal("the exporter panicked"))
        })
    }
    #[cfg(target_arch = "wasm32")]
    certify_here(checked, work)
}

/// [`certify`] on the caller's stack, as a browser runs it, so a test can hold it to a small one.
#[doc(hidden)]
pub fn certify_on_this_stack(checked: &Checked) -> Result<(), Failure> {
    certify_here(checked, &mut Work::default())
}

fn certify_here(checked: &Checked, work: &mut Work) -> Result<(), Failure> {
    let types = &checked.typed.node_types;
    let mut reader = Reader::new(Some(types), true);
    reader.declare_host_group(&checked.root);
    let Some(mut core) = reader.read(&checked.root) else {
        return Err(Failure::Gap(
            reader
                .stuck
                .unwrap_or("a construct the exporter does not read"),
        ));
    };
    reader.number_labels_by_name(&mut core);
    let mut program = Certifying {
        checked,
        core: &core,
        reader: &reader,
        types: Types::new(),
        spellings: Spellings::default(),
        exports: 0,
        verified: None,
    };
    let outcome = program.certify();
    let (listed, bodies) = program
        .verified
        .unwrap_or((program.types.len(), program.types.bodies));
    *work = Work {
        exports: program.exports,
        spellings: program.spellings.count(),
        listed,
        bodies,
    };
    core.dismantle();
    outcome
}

/// Shadow mode (ADR 0045, decision 3): with `GOAT_CERT_SHADOW` set, every accepted program is
/// also certified and the outcome counted. Nothing a user sees changes.
static CERTIFIED: AtomicUsize = AtomicUsize::new(0);
static UNCERTIFIED: AtomicUsize = AtomicUsize::new(0);

fn shadow_enabled() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("GOAT_CERT_SHADOW").is_some())
}

pub(crate) fn shadow(checked: &Checked) {
    if !shadow_enabled() {
        return;
    }
    let counter = match certify(checked) {
        Ok(()) => &CERTIFIED,
        Err(_) => &UNCERTIFIED,
    };
    counter.fetch_add(1, Ordering::Relaxed);
}

/// How many accepted programs shadow mode certified, and how many it did not.
pub fn shadow_counts() -> (usize, usize) {
    (
        CERTIFIED.load(Ordering::Relaxed),
        UNCERTIFIED.load(Ordering::Relaxed),
    )
}
