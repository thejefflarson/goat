//! The certificate of ADR 0045: the core term typed in the calculus and checked by `goat_cert`.

use super::instances::{Fixed, Instances};
use super::read::{HostSig, Reader, label_number};
use super::receiver::{field_of, receiver_tail};
use super::sexp::{Core, GroupDecl};
use super::slots::{group_slots, read_params, tags_before_tail, uncoded_slots};
use super::spelling::Spellings;
use super::types::{BOOL, EMPTY, FLOAT, INT, RowMap, STRING, TypeMap, Types, UNIT};
use crate::Checked;
use crate::hir::{BinOp, Boundary, Builtin, ExprId, Symbol};
use crate::infer::Typed;
use crate::kinds::{Kind, Kinds};
use crate::ty::{Group, Row, Ty, TypeVar};
use goat_cert::env::{CRKind, CSort, Denv, RKind, Scheme as CScheme, Sort, gen_env};
use goat_cert::syntax::{self as cx, Atom, Bop, Exp, Field, Label};
use goat_cert::table::{Id, Node};
use goat_cert::{ArmDeriv, Cert, CertError, Deriv};
use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};

/// Why a program has no verified certificate.
#[derive(Debug)]
pub enum Failure {
    /// A construct `typing` has no rule for, or a host tag or open variant the calculus cannot
    /// type (`docs/design/certified-acceptance-inventory.md`).
    Gap(&'static str),
    /// The certificate holds a recursive type and the verifier rejected it; ADR 0045 decision 5
    /// adds the conversion that would accept it.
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

mod agrees;
mod convertible;
mod extend;
mod family;
mod tie;
mod widen;
use agrees::agrees;
use convertible::convertible;
use family::Family;
use tie::Ties;
use widen::Widenings;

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
    #[inline(never)]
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

/// The first of the foreign type groups' names; declared groups are numbered from 0.
const FOREIGN_GROUP: u32 = 1 << 31;

/// The first of the type variables that stand for the tags an open variant does not name, past
/// every variable of the checker's.
const FIRST_TAIL_VAR: Atom = 1 << 31;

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
    scope_free_t: HashMap<Atom, usize>,
    scope_free_r: HashMap<Atom, usize>,
    binders: Vec<TypeVar>,
    /// The row variable behind each type variable made by `unnamed_tag`.
    tail_vars: HashMap<Atom, TypeVar>,
    /// The variables some `let` or `letrec` generalizes, as the first pass found them.
    quantified: BTreeSet<Atom>,
    /// On the second pass, the variables the first pass found; every other variable is free
    /// in the program, and a free variable gets a type that satisfies its sort.
    ground: Option<BTreeSet<Atom>>,
    writing: Writing,
    saw_mu: bool,
    /// The labels of each literal with methods.
    objects: Vec<Vec<Label>>,
    spellings: &'a mut Spellings,
    /// The variables the first pass wrote as variables, which the second writes as a type unless
    /// some `let` generalizes them.
    left_open: BTreeSet<Atom>,
    /// Whether the first pass spread onto a row that only it may treat as lacking the label.
    assumed_lacks: bool,
    fixed: &'a Fixed,
    instances: Instances,
    /// What [`Reach::ExtendedTypes`] would record of the same export, on an export of
    /// [`Reach::Extended`].
    yielding: Option<Instances>,
    /// The method receivers being typed: each `self` type the checker gave, and what it is
    /// written as instead.
    rewrites: Vec<(Id, Id)>,
    receiver_vars: u32,
    receiver_sorts: HashMap<Atom, Sort>,
    receiver_rows: HashMap<Atom, RKind>,
    /// The method results written as their receiver's type (`tie`).
    ties: Option<&'a Ties>,
    /// The parameters that are given their arguments' methods (`widen`).
    widenings: Option<&'a Widenings>,
    /// One type for every object, when the export writes that.
    family: Option<&'a Family>,
    /// Inside a signature of the family's type: the type of the `self` it is of.
    itself: Option<Option<Ty>>,
    /// The variable that says whether an entry is there, by the row and label it stands for.
    presences: HashMap<(TypeVar, Label), Atom>,
    /// The family's entries, by label, and whether one is being written.
    table: HashMap<Label, Id>,
    writing_table: bool,
    /// The records whose fields are being checked.
    checking: Vec<*const Ty>,
    /// The objects of the family written so far.
    objects_written: u32,
    /// The methods given to each so far.
    added: HashMap<TypeVar, Vec<(Label, Id)>>,
}

/// How a variable only `/` constrains is written. A numeral beside it needs `Float`; a record
/// divided through it needs the variable. Only the verifier says which, so both are tried.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Quot {
    Float,
    Var,
}

/// How a recursive type is written.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Recursion {
    /// Equal types alike (`spelling`).
    OneSpelling,
    /// Where the checker tied the knot. A function used at two instances can need it: merging
    /// equal types can roll up one instance and not the other.
    AsInferred,
}

/// What a later attempt changes when no usual way of writing the types verifies: a row's blank
/// instances yield to its others, and the entries a spread adds to an object get a `mu`.
/// `ExtendedTypes` also lets a type variable's blank instances yield. Each of these three verifies
/// some programs the others do not.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reach {
    Usual,
    Extended,
    ExtendedTypes,
    /// The methods a spread adds take one recursive type over the whole object (`extend`).
    Receivers,
    /// [`Reach::Receivers`], where a method a spread replaces keeps the receiver it inherits,
    /// and a call on a result the program names says what that result is.
    Replaced,
}

impl Reach {
    /// Whether a spread's methods take one receiver over the whole object.
    fn receivers(self) -> bool {
        matches!(self, Reach::Receivers | Reach::Replaced)
    }
}

/// The choices only the verifier can judge.
#[derive(Clone, Copy)]
struct Writing {
    quot: Quot,
    recursion: Recursion,
    reach: Reach,
    /// Whether a method's result is written as its receiver's type (`tie`).
    tied: bool,
    /// Whether a function's parameter names its arguments' methods (`widen`).
    widened: bool,
    /// Every object takes one recursive type (`family`).
    family: bool,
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

/// Whether `t` holds no record and no function, which both sides write alike.
fn is_data(types: &Types, t: Id) -> bool {
    match types.node(t) {
        Node::Int | Node::Float | Node::Bool | Node::Unit | Node::String => true,
        Node::Grp(_, spine) => types.unspine(*spine).iter().all(|t| is_data(types, *t)),
        _ => false,
    }
}

/// `core` without the origins it was read from, a trap's aside.
fn unnoded(core: &Core) -> &Core {
    match core {
        Core::Node(meta, inner) if !meta.diverge => unnoded(inner),
        _ => core,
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

    fn typ(&mut self, pattern: Id, actual: Id) {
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
                self.typ(pattern, actual);
            }
            (Node::Arrow(p1, p2), Node::Arrow(a1, a2)) => {
                self.typ(p1, a1);
                self.typ(p2, a2);
            }
            (Node::Record(p), Node::Record(a)) => self.row(p, a),
            (Node::Grp(_, p), Node::Grp(_, a)) => self.typ(p, a),
            _ => {}
        }
    }

    fn row(&mut self, pattern: Id, actual: Id) {
        let read = self.types.entries(actual);
        let (mut entries, tail) = (read.entries, read.tail);
        let mut at = pattern;
        loop {
            match *self.types.node(at) {
                Node::Ext(l, t, rest) => {
                    if let Some(pos) = entries.iter().position(|e| e.0 == l) {
                        let (_, _, field) = entries.remove(pos);
                        self.typ(t, field);
                    }
                    at = rest;
                }
                Node::Maybe(l, p, t, rest) => {
                    if let Some(pos) = entries.iter().position(|e| e.0 == l) {
                        let (_, pres, field) = entries.remove(pos);
                        self.typ(p, pres.unwrap_or(UNIT));
                        self.typ(t, field);
                    } else {
                        self.typ(p, BOOL);
                    }
                    at = rest;
                }
                Node::RowVar(r) if self.rq.contains(&r) => {
                    let rest = entries
                        .into_iter()
                        .rev()
                        .fold(tail, |rest, (l, p, t)| self.types.entry(l, p, t, rest));
                    self.cr.entry(r).or_insert(rest);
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
        if self.fixed.contains(v) {
            return false;
        }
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
        if let Some(sort) = self.receiver_sorts.get(&a) {
            return *sort;
        }
        match self.tail_vars.get(&a) {
            Some(row) => sort_of(self.typed.row_var_kinds.get(row)),
            None => sort_of(self.typed.var_kinds.get(&a)),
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
        if sort == Sort::Quot && self.writing.quot == Quot::Float {
            return FLOAT;
        }
        if !self.grounded(v) {
            return self.types.var(v);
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

    fn typ(&mut self, ty: &Ty) -> R<Id> {
        let translated = self.translate(ty)?;
        let fixed = self.fixed.apply(self.types, translated);
        let mut spelled = self.spell(fixed)?;
        for &(from, to) in &self.rewrites {
            spelled = self.types.replace(spelled, from, to);
        }
        Ok(spelled)
    }

    fn spell(&mut self, t: Id) -> R<Id> {
        if self.writing.recursion == Recursion::AsInferred || !self.types.has_mu(t) {
            return Ok(t);
        }
        self.spellings
            .of(self.types, t, &self.objects)
            .ok_or_else(|| Failure::Internal("a recursive type is too large to write".into()))
    }

    /// `ty` in the calculus's types, each `mu` where the checker's binder is.
    fn translate(&mut self, ty: &Ty) -> R<Id> {
        if self.itself.is_some() && self.is_itself(ty)? {
            return Ok(self.types.bvar(0));
        }
        Ok(match ty {
            Ty::Int => INT,
            Ty::Float => FLOAT,
            Ty::Str => STRING,
            Ty::Bool => BOOL,
            Ty::Unit => UNIT,
            Ty::Var(v) => match self.ties.and_then(|ties| ties.get(v)) {
                Some(knot) if !self.binders.contains(&knot.binder) => self.translate(&knot.ty)?,
                Some(knot) => self.var_typ(knot.binder),
                None => self.var_typ(*v),
            },
            Ty::Func(params, ret) => {
                let mut t = self.operand(ret)?;
                if params.is_empty() {
                    t = self.types.arrow(UNIT, t);
                }
                for p in params.iter().rev() {
                    let p = self.operand(p)?;
                    t = self.types.arrow(p, t);
                }
                t
            }
            Ty::Record(row) => {
                let row = self.row(row)?;
                self.types.record(row)
            }
            Ty::Variant(row) => self.variant(row, None)?,
            Ty::Rec(..) if self.writing.family && self.is_object(ty) => self.family_type(ty)?,
            Ty::Rec(binder, body) => match &**body {
                Ty::Variant(row) => self.variant(row, Some(*binder))?,
                _ => {
                    self.saw_mu = true;
                    self.binders.push(*binder);
                    let translated = self.translate(body);
                    self.binders.pop();
                    self.types.mu(translated?)
                }
            },
            Ty::Foreign(name) => self.foreign_typ(name),
        })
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
            Row::Var(v) if self.grounded(*v) => self.widened(*v, EMPTY)?,
            Row::Var(v) => {
                let rest = self.types.row_var(*v);
                self.widened(*v, rest)?
            }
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
                Param::Of(ty) => self.operand(ty),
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
        let (mut vt, mut vr) = (BTreeSet::new(), BTreeSet::new());
        self.types.free(scheme.body, &mut vt, &mut vr);
        vt.retain(|a| !scheme.tq.contains(a));
        vr.retain(|a| !scheme.rq.contains(a));
        for (vars, counts) in [(vt, &mut self.scope_free_t), (vr, &mut self.scope_free_r)] {
            for a in vars {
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
    fn quantify(&self, t: Id, pinned: &BTreeSet<Atom>) -> (BTreeSet<Atom>, BTreeSet<Atom>) {
        let (mut vt, mut vr) = (BTreeSet::new(), BTreeSet::new());
        self.types.free(t, &mut vt, &mut vr);
        vt.retain(|a| !self.scope_free_t.contains_key(a) && !pinned.contains(a));
        vr.retain(|a| !self.scope_free_r.contains_key(a) && !pinned.contains(a));
        (vt, vr)
    }

    /// The sort of each generalized type variable and the row kind of each row variable.
    fn kinds(&mut self, vt: &BTreeSet<Atom>, vr: &BTreeSet<Atom>) -> (CSort, CRKind) {
        self.quantified.extend(vt);
        self.quantified.extend(vr);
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
            let absent = (family::FIRST_PRESENCE_VAR..extend::FIRST_RECEIVER_VAR).contains(&a);
            cs.entry(a)
                .or_insert_with(|| if absent { BOOL } else { witness(s, a) });
        }
        for &r in &s.rq {
            let row = cr.entry(r).or_insert(EMPTY);
            // A receiver's tail holds what a later spread added, which no checker's row says.
            if r >= extend::FIRST_RECEIVER_VAR
                && matches!(self.types.node(*row), Node::RowVar(v) if *v < extend::FIRST_RECEIVER_VAR)
            {
                *row = EMPTY;
            }
        }
        (cs, cr)
    }

    /// `out` at the type `want`, by an unfold, a conversion and a fold as they are needed. A type
    /// equal to `want` that these do not reach is left for its use to unfold.
    fn fit(&mut self, out: Out, want: Option<Id>) -> Out {
        let Some(want) = want else { return out };
        if out.2 == want {
            return out;
        }
        if convertible(self.types, out.2, want) {
            return Self::converted(out, want);
        }
        let (from, to) = (self.types.unrolled(out.2), self.types.unrolled(want));
        if convertible(self.types, from, to) {
            let unfolded = self.unfolded(out);
            let (e, dv, t) = Self::converted(unfolded, to);
            let Node::Mu(body) = *self.types.node(want) else {
                return (e, dv, t);
            };
            let deriv = Deriv::Fold {
                mu_body: body,
                inner: bx(dv),
            };
            return (Exp::Fold(bx(e)), deriv, want);
        }
        // A receiver's type converts to nothing the checker wrote, so it is left as it is.
        if self.writing.reach.receivers() || self.same_type(out.2, want) {
            return out;
        }
        Self::converted(out, want)
    }

    fn converted((e, dv, t): Out, to: Id) -> Out {
        if t == to {
            return (e, dv, t);
        }
        let deriv = Deriv::Conv { to, inner: bx(dv) };
        (e, deriv, to)
    }

    /// Whether `a` and `b` have equal unrollings.
    fn same_type(&mut self, a: Id, b: Id) -> bool {
        let Some(a) = self.spellings.of(self.types, a, &self.objects) else {
            return false;
        };
        let b = self.spellings.of(self.types, b, &self.objects);
        b.is_some_and(|b| convertible(self.types, a, b))
    }

    /// A recursive type's value as its one-step unfolding; any other as it is.
    fn unfolded(&mut self, (e, dv, t): Out) -> Out {
        let Node::Mu(body) = *self.types.node(t) else {
            return (e, dv, t);
        };
        let deriv = Deriv::Unfold {
            mu_body: body,
            inner: bx(dv),
        };
        (Exp::Unfold(bx(e)), deriv, self.types.unrolled(t))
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
        // A scheme that quantifies nothing has no instance to record.
        if let Some(want) = want.filter(|_| !(cs.is_empty() && cr.is_empty())) {
            let used = self.types.ap(&cs, &cr, pattern);
            let fits = self.fit((Exp::Unit, Deriv::Unit, used), Some(want)).2 == want;
            let said = |instances: &Instances| {
                let mut said = Cow::Borrowed(&cs);
                if instances.yields_types() {
                    said.to_mut().retain(|a, t| *t != witness(&scheme, *a));
                }
                said
            };
            let own = said(&self.instances);
            let other = self.yielding.as_ref().map(said);
            self.instances.record(self.types, &own, &cr, fits);
            if let (Some(yielding), Some(other)) = (&mut self.yielding, other) {
                yielding.record(self.types, &other, &cr, fits);
            }
        }
        let dv = Deriv::Var {
            cs: cs.into_iter().collect(),
            cr: cr.into_iter().collect(),
        };
        Ok((Exp::Bvar(i), dv, t))
    }

    fn go(&mut self, d: &Denv, core: &Core, want: Option<Id>) -> R<Out> {
        if let Core::Node(meta, inner) = core
            && !meta.diverge
            && meta.symbol.is_some()
            && let Core::Let(v, b) = &**inner
        {
            let out = self.let_(d, meta.symbol, v, b, want)?;
            return Ok(self.fit(out, want));
        }
        self.go_nested(d, core, want)
    }

    /// Where a receiver's types replace the checker's, a node the checker typed with no record
    /// or function is still derived at that type.
    fn same_data(&mut self, got: Id, node: Id) -> R<()> {
        if self.writing.reach.receivers()
            && is_data(self.types, node)
            && !agrees(self.types, got, node)
        {
            return internal("a node's type is not the checker's");
        }
        Ok(())
    }

    /// [`Exporter::same_data`] at each node `core` was read from, for a term typed with its
    /// origins taken off.
    fn same_data_at(&mut self, core: &Core, got: Id) -> R<()> {
        let mut at = core;
        while let Core::Node(meta, inner) = at
            && !meta.diverge
        {
            if let Some(node) = meta.id.map(|id| self.node_typ(id)).transpose()?.flatten() {
                self.same_data(got, node)?;
            }
            at = inner;
        }
        Ok(())
    }

    /// Every term but a named `let`, out of the frame that a long block repeats.
    #[inline(never)]
    fn go_nested(&mut self, d: &Denv, core: &Core, want: Option<Id>) -> R<Out> {
        if let Core::Node(meta, inner) = core {
            if meta.diverge {
                let message = match &**inner {
                    Core::App(_, message) => Some(&**message),
                    _ => None,
                };
                let out = self.diverge(d, message, want)?;
                return Ok(self.fit(out, want));
            }
            let object = match meta.id {
                Some(id) if self.family.is_some() => {
                    let typed = self.typed;
                    typed.node_types.get(&id).filter(|t| self.is_object(t))
                }
                _ => None,
            };
            if let Some(object) = object {
                let out = self.go(d, inner, want)?;
                self.check_object(out.2, object)?;
                return Ok(self.fit(out, want));
            }
            if let Some(out) = self.handed_back(d, meta.id, inner)? {
                return Ok(self.fit(out, want));
            }
            let node = match meta.id {
                Some(id) => self.node_typ(id)?,
                None => None,
            };
            let out = self.go(d, inner, node.or(want))?;
            if let Some(node) = node {
                self.same_data(out.2, node)?;
            }
            return Ok(self.fit(out, want));
        }
        if let Some(object) = self.object(core, false)? {
            let out = self.write_object(d, object)?;
            return Ok(self.fit(out, want));
        }
        let out = self.rule(d, core, want)?;
        if self.is_task_host(core) {
            return Ok(out);
        }
        Ok(self.fit(out, want))
    }

    /// Whether `core` is a use of `channel`, `bounded_channel` or `spawn`, whose instance is
    /// chosen to fit the type its node has, and whose result is that type's unrolling: a call
    /// folds it (`fit`).
    fn is_task_host(&self, core: &Core) -> bool {
        matches!(core, Core::Host(k) if !self.hosts[*k].1.tq.is_empty())
    }

    /// The type of `core` at its own node when it has one, else `want`.
    fn own_type(&mut self, core: &Core, want: Option<Id>) -> R<Option<Id>> {
        Ok(match node_id(core) {
            Some(id) => self.node_typ(id)?.or(want),
            None => want,
        })
    }

    fn rule(&mut self, d: &Denv, core: &Core, want: Option<Id>) -> R<Out> {
        match core {
            Core::Node(..) => self.go(d, core, want),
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
            Core::If(c, a, b) => {
                let (ce, cd, _) = self.go(d, c, Some(BOOL))?;
                let (ae, ad, at) = self.go(d, a, want)?;
                let (be, bd, _) = self.go(d, b, Some(at))?;
                Ok((
                    Exp::Ite(bx(ce), bx(ae), bx(be)),
                    Deriv::If(bx(cd), bx(ad), bx(bd)),
                    at,
                ))
            }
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
            Core::Abs(body) => {
                if let Some(mu) = want
                    && let Node::Mu(knot) = *self.types.node(mu)
                {
                    let unrolled = self.types.unrolled(mu);
                    let (e, dv, _) = self.rule(d, core, Some(unrolled))?;
                    let deriv = Deriv::Fold {
                        mu_body: knot,
                        inner: bx(dv),
                    };
                    return Ok((Exp::Fold(bx(e)), deriv, mu));
                }
                let Some(whole) = want else {
                    return internal("a function has no function type");
                };
                let Node::Arrow(t1, t2) = *self.types.node(whole) else {
                    return internal("a function has no function type");
                };
                let x = self.fresh();
                self.enter(Scheme::mono(t1));
                let body = self.go(d, body, Some(t2));
                self.leave();
                let (be, bd, _) = body?;
                Ok((
                    Exp::Abs(bx(be)),
                    Deriv::Abs {
                        x,
                        t1,
                        body: bx(bd),
                    },
                    whole,
                ))
            }
            Core::App(f, a) if self.writing.reach.receivers() => {
                self.call_from_arguments(d, f, a, want)
            }
            Core::App(f, a) => {
                let callee = self.go(d, f, None)?;
                let (fe, fd, ft) = self.unfolded(callee);
                let Node::Arrow(t1, t2) = *self.types.node(ft) else {
                    return internal("the callee is not a function");
                };
                let (ae, ad, _) = self.go(d, a, Some(t1))?;
                Ok((Exp::App(bx(fe), bx(ae)), Deriv::App(bx(fd), bx(ad)), t2))
            }
            Core::Let(v, b) => self.let_(d, None, v, b, want),
            Core::Letrec(fields, body) => self.letrec(d, fields, body, want),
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

    /// Whether the variable `i` is bound to a record written with the field `label`.
    fn holds(&self, i: usize, label: Label) -> bool {
        let at = self.scope.len().checked_sub(i + 1);
        at.and_then(|at| self.types.as_record(self.scope[at].body))
            .is_some_and(|row| self.types.entry_type(row, label).is_some())
    }

    fn proj(&mut self, d: &Denv, e: &Core, label: Label, want: Option<Id>) -> R<Out> {
        let base = e;
        let e = match (self.writing.reach, unnoded(e)) {
            (reach, var @ Core::Var(i)) if reach.receivers() && self.holds(*i, label) => var,
            _ => e,
        };
        let (ee, ed, et) = match e {
            Core::Var(i) => {
                let (ee, ed, et) = self.var_use(*i as u32, Some(label), want)?;
                self.same_data_at(base, et)?;
                (ee, ed, et)
            }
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

    fn record(&mut self, d: &Denv, fields: &[(usize, Core)], want: Option<Id>) -> R<Out> {
        let mut exps = Vec::new();
        let mut derivs = Vec::new();
        let mut types = Vec::new();
        let mut methods = 0;
        let mut tail = EMPTY;
        let whole = want.map(|want| self.types.unrolled(want));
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

    fn spread(&mut self, d: &Denv, base: &Core, label: Label, value: &Core) -> R<Out> {
        let base = self.go(d, base, None)?;
        self.spread_onto(d, base, label, value, None)
    }

    /// `{...base, label: value}` over the derivation of `base`; a value the base's row lacks is
    /// typed at `want`.
    fn spread_onto(
        &mut self,
        d: &Denv,
        base: Out,
        label: Label,
        value: &Core,
        want: Option<Id>,
    ) -> R<Out> {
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
            let (ve, vd, vt) = self.go(d, value, want)?;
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

    /// A long block is a `let` inside a `let` as deep as it is long, so what stays on the
    /// stack across the body is kept small: the two halves are their own frames.
    fn let_(
        &mut self,
        d: &Denv,
        symbol: Option<Symbol>,
        v: &Core,
        b: &Core,
        want: Option<Id>,
    ) -> R<Out> {
        let x = self.fresh();
        let called_on = match self.writing.reach {
            Reach::Receivers if symbol.is_none() => self.called_on(d, b)?,
            Reach::Replaced if symbol.is_none() || !is_value(v) => self.called_on(d, b)?,
            _ => None,
        };
        let mut bound = self.bound(d, symbol, v, called_on)?;
        self.enter(bound.take_scheme());
        let body = self.go(d, b, want);
        self.leave();
        Ok(bound.around(x, body?))
    }

    /// The value of a `let`, generalized when it may be.
    #[inline(never)]
    fn bound(
        &mut self,
        d: &Denv,
        symbol: Option<Symbol>,
        v: &Core,
        called_on: Option<Id>,
    ) -> R<Box<Bound>> {
        let extension = match (symbol, self.writing.reach) {
            (Some(_), reach) if reach.receivers() && is_value(v) => self.extension(v)?,
            _ => None,
        };
        let object = match (symbol, is_value(v)) {
            (Some(_), true) => self.object(v, true)?,
            _ => None,
        };
        let t1 = match (symbol, is_value(v)) {
            _ if object.is_some() => object.as_ref().map(|o| o.ty),
            _ if extension.is_some() => extension.as_ref().map(|e| e.ty),
            (Some(_), true) => self.own_type(v, None)?,
            _ => None,
        };
        let (ve, vd, vt, generalized) = match (symbol, t1) {
            (Some(symbol), Some(t1)) => {
                let mut free = BTreeSet::new();
                let mut rows = BTreeSet::new();
                self.types.free(t1, &mut free, &mut rows);
                free.extend(rows);
                let kept: BTreeSet<Atom> = self
                    .typed
                    .schemes
                    .get(&symbol)
                    .map(|s| s.vars.iter().copied().collect())
                    .unwrap_or_default();
                let mut pinned: BTreeSet<Atom> = free
                    .into_iter()
                    .filter(|a| !extend::is_receiver_var(*a) && !self.is_object_presence(*a))
                    .filter(|a| !kept.contains(self.tail_vars.get(a).unwrap_or(a)))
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
                let tm = pin_type(self.types, t1, &pinned);
                let (ks, rks) = self.kinds(&vt, &vr);
                let inner = gen_env(d, &vt, &vr, &ks, &rks);
                let (ve, vd, t1) = match extension {
                    _ if object.is_some() => {
                        let object = object.unwrap_or_else(|| unreachable!());
                        self.write_object(&inner, object)?
                    }
                    Some(extension) => {
                        let out = self.extend(&inner, extension)?;
                        self.same_data_at(v, out.2)?;
                        out
                    }
                    None => self.go(&inner, v, Some(t1))?,
                };
                let scheme = Scheme {
                    tq: vt,
                    rq: vr,
                    body: t1,
                    sk: ks.clone(),
                };
                (
                    ve,
                    vd,
                    t1,
                    Some(Generalized {
                        scheme,
                        tm,
                        ks,
                        rks,
                    }),
                )
            }
            _ => {
                let (ve, vd, vt) = match called_on {
                    Some(want) => {
                        let out = self.go(d, unnoded(v), Some(want))?;
                        self.same_data_at(v, out.2)?;
                        out
                    }
                    None => self.go(d, v, None)?,
                };
                (ve, vd, vt, None)
            }
        };
        Ok(Box::new(Bound {
            exp: ve,
            deriv: vd,
            ty: vt,
            generalized,
        }))
    }

    fn letrec(
        &mut self,
        d: &Denv,
        fields: &[(usize, Core)],
        body: &Core,
        want: Option<Id>,
    ) -> R<Out> {
        let (p, q) = (self.fresh(), self.fresh());
        let mut fields: Vec<&(usize, Core)> = fields.iter().collect();
        fields.sort_by_key(|(label, _)| *label);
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
        let mut failed = None;
        for ((label, value), t) in fields.iter().zip(&field_types) {
            match self.go(&inner, value, Some(*t)) {
                Ok((e, dv, _)) => {
                    exps.push(Field {
                        label: *label as Label,
                        value: e,
                        method: false,
                    });
                    derivs.push(dv);
                }
                Err(e) => {
                    failed = Some(e);
                    break;
                }
            }
        }
        self.leave();
        if let Some(e) = failed {
            return Err(e);
        }
        self.enter(Scheme {
            tq: vt,
            rq: vr,
            body: group,
            sk: ks.clone(),
        });
        let rest = self.go(d, body, want);
        self.leave();
        let (be, bd, bt) = rest?;
        Ok((
            Exp::Letrec(exps, bx(be)),
            Deriv::Letrec {
                row,
                ks,
                rks,
                p,
                q,
                fields: derivs,
                body: bx(bd),
            },
            bt,
        ))
    }

    /// A trap, which has every type: `letrec f = program(x) do f(x) done in f()`,
    /// or `f(message)` for a computed message.
    fn diverge(&mut self, d: &Denv, message: Option<&Core>, want: Option<Id>) -> R<Out> {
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
        let (vt, vr) = self.quantify(group, &BTreeSet::new());
        self.quantified.extend(vt);
        self.quantified.extend(vr);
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
        slots: &[Core],
        want: Option<Id>,
    ) -> R<Out> {
        if let Some(mu) = want
            && let Node::Mu(body) = *self.types.node(mu)
        {
            let unrolled = self.types.unrolled(mu);
            let (e, dv, _) = self.con(d, decl, tag, slots, Some(unrolled))?;
            let deriv = Deriv::Fold {
                mu_body: body,
                inner: bx(dv),
            };
            return Ok((Exp::Fold(bx(e)), deriv, mu));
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
        (decl, scrutinee, arms, otherwise): (&GroupDecl, &Core, &[(usize, Core)], Option<&Core>),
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
    let (mut tvs, mut rvs) = (BTreeSet::new(), BTreeSet::new());
    types.free(t, &mut tvs, &mut rvs);
    let mut fields: Vec<Id> = Vec::new();
    for a in tvs.iter().filter(|a| pinned.contains(a)) {
        fields.push(types.var(*a));
    }
    for r in rvs.iter().filter(|r| pinned.contains(r)) {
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
    fn verify(mut self, types: &Types) -> Result<(), CertError> {
        let nodes = types.certificate(&mut self.ty, &mut self.deriv);
        goat_cert::check(&Cert {
            host: self.host,
            nodes,
            exp: self.exp,
            ty: self.ty,
            deriv: self.deriv,
        })
    }
}

/// One export of a program, and what it says about a better one.
struct Attempt {
    cert: Exported,
    quantified: BTreeSet<Atom>,
    has_mu: bool,
    instances: Instances,
    yielding: Option<Instances>,
    /// Whether a second pass, grounding what this one did not quantify, would write it otherwise.
    regrounds: bool,
}

fn run(
    program: &mut Certifying,
    ground: Option<BTreeSet<Atom>>,
    writing: Writing,
    fixed: &Fixed,
) -> R<Attempt> {
    let Certifying {
        checked,
        core,
        reader,
        spellings,
        types,
        ..
    } = program;
    let typed = &checked.typed;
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
        scope_free_t: HashMap::new(),
        scope_free_r: HashMap::new(),
        binders: Vec::new(),
        tail_vars: HashMap::new(),
        quantified: BTreeSet::new(),
        ground,
        writing,
        saw_mu: false,
        objects: Vec::new(),
        spellings,
        left_open: BTreeSet::new(),
        assumed_lacks: false,
        fixed,
        rewrites: Vec::new(),
        receiver_vars: 0,
        receiver_sorts: HashMap::new(),
        receiver_rows: HashMap::new(),
        ties: program.ties.as_ref().filter(|_| writing.tied),
        family: program.family.as_ref().filter(|_| writing.family),
        itself: None,
        presences: HashMap::new(),
        table: HashMap::new(),
        writing_table: false,
        checking: Vec::new(),
        objects_written: 0,
        widenings: program.widenings.as_ref().filter(|_| writing.widened),
        added: HashMap::new(),
        instances: match writing.reach {
            Reach::ExtendedTypes => Instances::yielding_types(),
            reach => Instances::new(reach == Reach::Extended),
        },
        yielding: (writing.reach == Reach::Extended).then(Instances::yielding_types),
    };
    for labels in &reader.objects {
        let labels = labels.iter().map(|l| ex.label(l)).collect();
        ex.objects.push(labels);
    }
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
    let family_ties;
    if writing.family {
        family_ties = ex.family_ties();
        ex.ties = Some(&family_ties);
    }
    let built = ex.typ(&typed.root_ty).and_then(|root| {
        let out = ex.go(&Denv::default(), core, Some(root))?;
        // A receiver's type replaces the checker's, so the program's own type is compared here.
        if writing.reach.receivers() && !agrees(ex.types, out.2, root) {
            return internal("the program's type is not the checker's");
        }
        Ok(out)
    });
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
            instances: ex.instances,
            yielding: ex.yielding,
        }),
        Err(Failure::Internal(why)) if ex.saw_mu => Err(Failure::Recursive(why)),
        Err(e) => Err(e),
    }
}

/// How many times a program is exported again with more variables fixed at their one instance.
/// Each time fixes at least one more, so this only bounds a long chain of functions that pass
/// each other recursive types.
const MOST_REFINEMENTS: usize = 4;

/// One program being certified, and what is kept from one export of it to the next.
struct Certifying<'a> {
    checked: &'a Checked,
    core: &'a Core,
    reader: &'a Reader<'a>,
    types: Types,
    spellings: Spellings,
    /// Found once the writings that tie are reached.
    ties: Option<Ties>,
    /// Found once the writings that widen are reached.
    widenings: Option<Widenings>,
    /// Found once every other writing has failed.
    family: Option<Family>,
    /// How many types the usual attempts spelled, once `spellings` is replaced.
    usual_spellings: usize,
    exports: usize,
}

impl Certifying<'_> {
    fn run(
        &mut self,
        ground: Option<BTreeSet<Atom>>,
        writing: Writing,
        fixed: &Fixed,
    ) -> R<Attempt> {
        self.exports += 1;
        run(self, ground, writing, fixed)
    }

    fn export(&mut self, writing: Writing, fixed: &Fixed) -> R<Attempt> {
        let first = self.run(None, writing, fixed)?;
        if !first.regrounds {
            return Ok(first);
        }
        let mut second = self.run(Some(first.quantified), writing, fixed)?;
        second.instances.add_aliases(&first.instances);
        if let (Some(second), Some(first)) = (&mut second.yielding, &first.yielding) {
            second.add_aliases(first);
        }
        Ok(second)
    }

    /// Exports the program as `writing` says and verifies it.
    fn certify_as(&mut self, writing: Writing) -> Result<(), Failure> {
        match self.certify_first(writing)? {
            None => Ok(()),
            Some((instances, _, failure)) => self.refine(writing, instances, failure),
        }
    }

    /// The first export of `writing`: `None` when it verifies, else its instances, those where
    /// blank ones yield, and why it does not.
    fn certify_first(
        &mut self,
        writing: Writing,
    ) -> Result<Option<(Instances, Option<Instances>, Failure)>, Failure> {
        let attempt = self
            .export(writing, &Fixed::default())
            .map_err(|e| match e {
                Failure::Internal(_) if self.reader.has_method() => {
                    Failure::Gap("a method, whose receiver's type is recursive")
                }
                e => e,
            })?;
        let Err(refused) = attempt.cert.verify(&self.types) else {
            return Ok(None);
        };
        let failure = if attempt.has_mu {
            Failure::Recursive(refused.to_string())
        } else {
            Failure::Verify(refused)
        };
        Ok(Some((attempt.instances, attempt.yielding, failure)))
    }

    /// Exports `writing` again with more variables fixed at the one instance `instances` found.
    fn refine(
        &mut self,
        writing: Writing,
        mut instances: Instances,
        failure: Failure,
    ) -> Result<(), Failure> {
        let mut fixed = Fixed::default();
        for _ in 0..MOST_REFINEMENTS {
            if !fixed.extend(&mut self.types, &instances) {
                break;
            }
            let Ok(refined) = self.export(writing, &fixed) else {
                break;
            };
            if refined.cert.verify(&self.types).is_ok() {
                return Ok(());
            }
            instances = refined.instances;
        }
        Err(failure)
    }

    /// [`Reach::Extended`], then [`Reach::ExtendedTypes`], whose first export is the same
    /// certificate and so is not made or verified again.
    fn certify_extensions(&mut self, writing: impl Fn(Reach) -> Writing) -> Result<(), Failure> {
        let Some((instances, yielding, failure)) = self.certify_first(writing(Reach::Extended))?
        else {
            return Ok(());
        };
        self.refine(writing(Reach::Extended), instances, failure)
            .or_else(|failure| match yielding {
                Some(yielding) => self.refine(writing(Reach::ExtendedTypes), yielding, failure),
                None => Err(failure),
            })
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

/// Tries each way of writing `checked`'s types until one verifies. Types as inferred cost the
/// least to write, so they come first unless the program has a method, which needs one spelling.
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
    let recursions = if reader.has_method() {
        [Recursion::OneSpelling, Recursion::AsInferred]
    } else {
        [Recursion::AsInferred, Recursion::OneSpelling]
    };
    let mut kinds = checked.typed.var_kinds.values();
    let quots: &[Quot] = if kinds.any(|k| sort_of(Some(k)) == Sort::Quot) {
        &[Quot::Float, Quot::Var]
    } else {
        &[Quot::Float]
    };
    let mut program = Certifying {
        checked,
        core: &core,
        reader: &reader,
        types: Types::new(),
        spellings: Spellings::default(),
        ties: None,
        widenings: None,
        family: None,
        usual_spellings: 0,
        exports: 0,
    };
    let mut outcome = program.certify_any(recursions, quots);
    if matches!(outcome, Err(Failure::Recursive(_))) && program.certify_extended().is_ok() {
        outcome = Ok(());
    }
    *work = Work {
        exports: program.exports,
        spellings: program.usual_spellings + program.spellings.count(),
        listed: program.types.len(),
    };
    outcome
}

impl Certifying<'_> {
    fn certify_any(&mut self, recursions: [Recursion; 2], quots: &[Quot]) -> Result<(), Failure> {
        let mut failure = None;
        for recursion in recursions {
            for quot in quots {
                let writing = Writing {
                    quot: *quot,
                    recursion,
                    reach: Reach::Usual,
                    tied: false,
                    widened: false,
                    family: false,
                };
                let Err(why) = self.certify_as(writing) else {
                    return Ok(());
                };
                if matches!(why, Failure::Gap(_)) {
                    return Err(why);
                }
                if recursion == Recursion::OneSpelling && *quot == Quot::Float {
                    failure = Some(why);
                }
            }
        }
        Err(failure.unwrap_or_else(|| Failure::Internal("no way to write the types".into())))
    }

    /// The last attempts, for a recursive type that no usual writing verifies.
    fn certify_extended(&mut self) -> Result<(), Failure> {
        self.usual_spellings = self.spellings.count();
        self.spellings = Spellings::binding_extensions();
        let extended = |reach| Writing {
            quot: Quot::Float,
            recursion: Recursion::OneSpelling,
            reach,
            tied: false,
            widened: false,
            family: false,
        };
        let spreads = self.reader.spreads_methods;
        let mut outcome = self.certify_extensions(extended);
        if spreads {
            outcome = outcome
                .or_else(|_| self.certify_as(extended(Reach::Receivers)))
                .or_else(|_| self.certify_as(extended(Reach::Replaced)));
        }
        outcome
            .or_else(|failure| self.certify_tied(extended, spreads, failure))
            .or_else(|failure| self.certify_widened(extended, spreads, failure))
            .or_else(|failure| self.certify_family(extended, failure))
    }

    /// The writing that gives every object one type (`family`).
    fn certify_family(
        &mut self,
        writing: impl Fn(Reach) -> Writing,
        failure: Failure,
    ) -> Result<(), Failure> {
        self.family = Family::of(&self.checked.typed, self.core);
        if self.family.is_none() {
            return Err(failure);
        }
        let writing = Writing {
            recursion: Recursion::AsInferred,
            family: true,
            ..writing(Reach::Usual)
        };
        if let Ok(None) = self.certify_first(writing) {
            return Ok(());
        }
        Err(failure)
    }

    /// The writings that name arguments' methods in a parameter (`widen`), or `failure` when no
    /// parameter can be given any.
    fn certify_widened(
        &mut self,
        writing: impl Fn(Reach) -> Writing,
        spreads: bool,
        failure: Failure,
    ) -> Result<(), Failure> {
        let widenings = widen::widenings(&self.checked.typed);
        if widenings.is_empty() {
            return Err(failure);
        }
        self.widenings = Some(widenings);
        let tied = self.ties.is_some();
        // One spelling would roll the methods a parameter is given into its receiver.
        let widened = |reach| Writing {
            recursion: Recursion::AsInferred,
            tied,
            widened: true,
            ..writing(reach)
        };
        let outcome = self.certify_as(widened(Reach::Usual));
        if spreads {
            return outcome.or_else(|_| self.certify_as(widened(Reach::Replaced)));
        }
        outcome
    }

    /// The writings that tie a method's result to its receiver (`tie`), or `failure` when the
    /// program has none to tie.
    fn certify_tied(
        &mut self,
        writing: impl Fn(Reach) -> Writing,
        spreads: bool,
        failure: Failure,
    ) -> Result<(), Failure> {
        let ties = tie::ties(&self.checked.typed);
        if ties.is_empty() {
            return Err(failure);
        }
        self.ties = Some(ties);
        let tied = |reach| Writing {
            tied: true,
            ..writing(reach)
        };
        let outcome = self.certify_as(tied(Reach::Usual));
        if spreads {
            return outcome.or_else(|_| self.certify_as(tied(Reach::Replaced)));
        }
        outcome
    }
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
