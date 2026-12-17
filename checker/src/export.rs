//! The exporter from the checker's tree to the calculus's term: the reader the differential test
//! writes its programs with (`checker/examples/core_corpus.rs`), and the certificate of ADR 0045
//! built over the same term.

use crate::captures::for_each_node;
use crate::hir::{
    BinOp, Boundary, Builtin, Expr, ExprId, ExprKind, MatchArm, PatternPayload, Symbol,
};
use crate::ty::{Group, Row, Ty, TypeVar};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};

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
}

/// The origin of a term: the HIR node it was read from, the binding it introduces, and whether
/// it stands for a trap.
#[derive(Clone, Copy, Debug, Default)]
pub struct Meta {
    pub id: Option<ExprId>,
    pub symbol: Option<Symbol>,
    pub diverge: bool,
}

fn relabel_fields(fields: &mut [(usize, Core)], rank: &[usize]) {
    for (label, value) in fields {
        *label = rank[*label];
        value.relabel(rank);
    }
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

/// The calculus's slot code of a payload type: 0 the group itself, 1 to 5 Int,
/// Float, Bool, Unit, String, and 6 + j the group's `j`th `_`. Any other type has
/// no code of its own.
fn slot_code(ty: &Ty, group: &Group) -> Option<usize> {
    match ty {
        Ty::Int => Some(1),
        Ty::Float => Some(2),
        Ty::Bool => Some(3),
        Ty::Unit => Some(4),
        Ty::Str => Some(5),
        Ty::Var(v) if *v == Group::SELF => Some(0),
        Ty::Var(v) if *v < Group::SELF && Group::SELF - 1 - *v < group.params as TypeVar => {
            Some(6 + (Group::SELF - 1 - *v) as usize)
        }
        _ => None,
    }
}

/// The fields of a closed row labelled `"0"`, `"1"`, ... in order, which is how a
/// tag with several values holds them; `None` for any other row.
fn positional_fields(row: &Row) -> Option<Vec<&Ty>> {
    let mut fields = Vec::new();
    let mut at = row;
    loop {
        match at {
            Row::Empty => break,
            Row::Extend {
                label, field, rest, ..
            } => {
                fields.push((label.as_str(), &**field));
                at = rest;
            }
            _ => return None,
        }
    }
    if fields.len() < 2 {
        return None;
    }
    (0..fields.len())
        .map(|i| {
            let label = i.to_string();
            fields.iter().find(|(l, _)| *l == label).map(|(_, ty)| *ty)
        })
        .collect()
}

/// The slot types of a tag's payload: none for a bare tag, one for a single
/// value, one for each positional field of several.
fn payload_slots(payload: &Ty) -> Vec<&Ty> {
    match payload {
        Ty::Unit => Vec::new(),
        Ty::Record(row) => positional_fields(row).unwrap_or_else(|| vec![payload]),
        single => vec![single],
    }
}

/// The slot codes of each tag of `group`. A slot of a type the calculus has no
/// code for (a list, a record) becomes a further parameter of the group, after the
/// declared ones, numbered in the order of the tags; its type is read off each use.
/// `None` for such a slot when `extend` is false, which is the differential's reading.
fn group_slots(group: &Group, extend: bool) -> Option<Vec<Vec<usize>>> {
    let mut extra = group.params;
    group
        .tags
        .iter()
        .map(|(_, payload)| {
            payload_slots(payload)
                .into_iter()
                .map(|slot| match slot_code(slot, group) {
                    Some(code) => Some(code),
                    None if extend => {
                        extra += 1;
                        Some(6 + extra - 1)
                    }
                    None => None,
                })
                .collect()
        })
        .collect()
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
        match self {
            Core::Var(_)
            | Core::Host(_)
            | Core::Num(_)
            | Core::Float
            | Core::Str(_)
            | Core::Unit
            | Core::Bool(_) => {}
            Core::If(a, b, c) => {
                for e in [a, b, c] {
                    e.relabel(rank);
                }
            }
            Core::Bin(_, a, b) | Core::App(a, b) | Core::Let(a, b) => {
                a.relabel(rank);
                b.relabel(rank);
            }
            Core::ToFloat(e) | Core::Abs(e) | Core::Meth(e) => e.relabel(rank),
            Core::Rec(fields) => relabel_fields(fields, rank),
            Core::Letrec(fields, body) => {
                relabel_fields(fields, rank);
                body.relabel(rank);
            }
            Core::Proj(e, label) | Core::Restrict(e, label) => {
                *label = rank[*label];
                e.relabel(rank);
            }
            Core::Spread(base, label, value) => {
                *label = rank[*label];
                base.relabel(rank);
                value.relabel(rank);
            }
            Core::Con(_, _, slots) => {
                for slot in slots {
                    slot.relabel(rank);
                }
            }
            Core::Slot(e, _) | Core::Node(_, e) => e.relabel(rank),
            Core::Match(_, scrutinee, arms, otherwise) => {
                scrutinee.relabel(rank);
                for (_, body) in arms {
                    body.relabel(rank);
                }
                if let Some(body) = otherwise {
                    body.relabel(rank);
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
fn boundary_sexp(boundary: &Boundary) -> Option<&'static str> {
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

/// Reads lowered HIR as a core term, or says it is outside the fragment.
pub struct Reader<'a> {
    pub labels: Vec<String>,
    label_ids: HashMap<String, usize>,
    scope: Vec<Binder>,
    /// Cleared when a function or call has more than one parameter or argument,
    /// and, in a rejected program, when one has none: the reader cannot tell a
    /// call that matches the arity from one the checker refuses for it.
    pub unary: bool,
    /// The checker's node types when it accepted the program; a rejected
    /// program has none, so it is read without coercions.
    types: Option<&'a HashMap<ExprId, Ty>>,
    /// How many comparison operands the reader is inside.
    in_comparison: usize,
    /// The symbols of function parameters. A `let` of one (a record pattern
    /// binds its source so) holds no numeral the calculus could generalize.
    /// Why the reader stopped, when the cause is the shape of the program and
    /// not a node the calculus lacks.
    pub empty_rest: bool,
    /// The tag groups read so far; a group's position is its name.
    pub groups: Vec<Arc<Group>>,
    /// For a certificate, the one group of every tag the host provides (a `Tag` or a match arm
    /// with no declared group), at position 0 of `groups`.
    host_group: Option<Arc<Group>>,
    /// The type of each foreign function read so far, as the driver writes it:
    /// the context the program is typed in.
    pub hosts: Vec<String>,
    /// Whether the term is read for a certificate, which also takes the constructs the
    /// differential leaves out: `trap`, the write builtins and foreign types.
    certify: bool,
    /// The boundary types of each host name, for a certificate.
    pub host_sigs: Vec<(Vec<Boundary>, Boundary)>,
    /// The node the reader stopped at, when it was one the calculus has no rule for.
    pub stuck: Option<&'static str>,
    /// Whether a record literal has a method, whose receiver's type is recursive.
    pub has_method: bool,
}

/// What a name in scope is bound by: a parameter or `let`, one binder; or a
/// group of functions, which share one binder naming the record of them, each
/// reached by the label it has in that record.
enum Binder {
    Bound(Symbol),
    Group(HashMap<Symbol, usize>),
}

/// One step of a block once its groups are placed: a value binding, by its
/// position in the block, or a group, by its position among the block's groups.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Unit {
    Value(usize),
    Group(usize),
}

/// How the checker settles a block's function bindings into groups. `mentions[m]`
/// holds the other members that member `m` mentions. The checker infers the
/// members in order and generalizes a member only once every member it is
/// connected to, through what either mentions among the members not yet
/// generalized, has been inferred; a group is those members, in the order the
/// checker generalizes them.
fn function_groups(mentions: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut mentioned_by = vec![Vec::new(); mentions.len()];
    for (member, used) in mentions.iter().enumerate() {
        for &used in used {
            mentioned_by[used].push(member);
        }
    }
    let mut pending = vec![true; mentions.len()];
    let mut inferred = vec![false; mentions.len()];
    let mut in_group = vec![usize::MAX; mentions.len()];
    let mut groups = Vec::new();
    for member in 0..mentions.len() {
        inferred[member] = true;
        in_group[member] = member;
        let mut group = vec![member];
        let mut at = 0;
        let mut closed = true;
        'grow: while at < group.len() {
            let current = group[at];
            at += 1;
            let users = mentioned_by[current]
                .iter()
                .filter(|&&other| inferred[other]);
            for &used in mentions[current].iter().chain(users) {
                if used == current || in_group[used] == member {
                    continue;
                }
                if !inferred[used] {
                    if pending[used] && inferred[current] {
                        closed = false;
                        break 'grow;
                    }
                    continue;
                }
                in_group[used] = member;
                group.push(used);
            }
        }
        if closed {
            group.sort_unstable();
            for &m in &group {
                pending[m] = false;
                inferred[m] = false;
            }
            groups.push(group);
        }
    }
    groups
}

impl<'a> Reader<'a> {
    pub fn new(types: Option<&'a HashMap<ExprId, Ty>>, certify: bool) -> Self {
        Reader {
            labels: Vec::new(),
            label_ids: HashMap::new(),
            scope: Vec::new(),
            unary: true,
            types,
            in_comparison: 0,
            empty_rest: false,
            groups: Vec::new(),
            host_group: None,
            hosts: Vec::new(),
            certify,
            host_sigs: Vec::new(),
            stuck: None,
            has_method: false,
        }
    }
}

impl Reader<'_> {
    /// Declares the group of the host's tags: each tag that has no declared group in `root`,
    /// with one parameter for its payload when some use gives it one. A host tag is open in the
    /// checker (any other tag may join it) and a certificate has no open variants, so the
    /// certificate types it at this closed group, and a `match` on it that does not name every
    /// tag gets an `else` that traps.
    pub fn declare_host_group(&mut self, root: &Expr) {
        let mut tags: BTreeMap<String, bool> = BTreeMap::new();
        for_each_node(root, &mut |e| match &e.kind {
            ExprKind::Tag {
                name,
                payload,
                group: None,
            } => {
                *tags.entry(name.clone()).or_default() |= payload.is_some();
            }
            ExprKind::Match { arms, .. } => {
                for arm in arms.iter().filter(|a| a.pattern.group.is_none()) {
                    let payload = !matches!(arm.pattern.payload, PatternPayload::None);
                    *tags.entry(arm.pattern.tag.clone()).or_default() |= payload;
                }
            }
            _ => {}
        });
        if tags.is_empty() {
            return;
        }
        let mut params = 0;
        let tags = tags
            .into_iter()
            .map(|(name, payload)| {
                let slot = if payload {
                    params += 1;
                    Ty::Var(Group::SELF - params as TypeVar)
                } else {
                    Ty::Unit
                };
                (name, slot)
            })
            .collect();
        let group = Arc::new(Group {
            name: String::new(),
            tags,
            recursive: false,
            params,
        });
        self.groups.insert(0, group.clone());
        self.host_group = Some(group);
    }

    fn label(&mut self, name: &str) -> usize {
        *self.label_ids.entry(name.to_string()).or_insert_with(|| {
            self.labels.push(name.to_string());
            self.labels.len() - 1
        })
    }

    /// Renumbers the labels in name order, so the calculus's `nat` order on
    /// labels is the checker's alphabetical one and a record comparison
    /// agrees between the two.
    pub fn number_labels_by_name(&mut self, core: &mut Core) {
        let mut sorted = self.labels.clone();
        sorted.sort();
        let rank: Vec<usize> = self
            .labels
            .iter()
            .map(|l| sorted.binary_search(l).unwrap_or_else(|at| at))
            .collect();
        core.relabel(&rank);
        self.labels = sorted;
    }

    fn node_ty(&self, expr: &Expr) -> Option<&Ty> {
        self.types?.get(&expr.id)
    }

    /// The type of an operator's operand, which must be one the calculus has
    /// an operator signature for. A comparison or a division also takes `Unit`
    /// and a record, when both operands have one type, so no field needs a
    /// coercion.
    fn operand_ty(&self, expr: &Expr, other: &Expr, same_type: bool) -> Option<Ty> {
        match self.node_ty(expr)? {
            ty @ (Ty::Int | Ty::Float | Ty::Str | Ty::Bool) => Some(ty.clone()),
            ty @ (Ty::Unit | Ty::Record(_)) if same_type && self.node_ty(other) == Some(ty) => {
                Some(ty.clone())
            }
            _ => None,
        }
    }

    /// The core term for a use of the variable bound as `symbol`, or `None`
    /// when no binder in scope binds it. It looks up by symbol, not by name,
    /// because a hoisted group can sit past a binding that reuses a name a
    /// member reads from further out.
    fn var(&self, symbol: &Symbol) -> Option<Core> {
        for (depth, binder) in self.scope.iter().rev().enumerate() {
            match binder {
                Binder::Bound(s) if s == symbol => return Some(Core::Var(depth)),
                Binder::Group(members) => {
                    if let Some(label) = members.get(symbol) {
                        return Some(Core::Proj(Box::new(Core::Var(depth)), *label));
                    }
                }
                Binder::Bound(_) => {}
            }
        }
        None
    }

    /// A chain of `let`s and its result. A `program` binding that mentions
    /// itself, or belongs to a group with another, is a `letrec`; the others
    /// are `let`s. A group is placed after the last binding its members
    /// mention, which is where elaboration hoists it past value bindings that
    /// split it; the checker infers the group there too.
    fn block(&mut self, first: &Expr) -> Option<Core> {
        let mut bindings = Vec::new();
        let mut cursor = Some(first);
        while let Some(ExprKind::Let {
            symbol,
            name,
            value,
            rest,
        }) = cursor.map(|c| &c.kind)
        {
            bindings.push((*symbol, name.as_str(), &**value));
            cursor = rest.as_deref();
        }
        let tail = cursor;
        let members: Vec<usize> = (0..bindings.len())
            .filter(|&i| matches!(bindings[i].2.kind, ExprKind::Func { .. }))
            .collect();
        let used: Vec<HashSet<Symbol>> = bindings
            .iter()
            .map(|&(.., value)| {
                let mut used = HashSet::new();
                for_each_node(value, &mut |e| {
                    if let ExprKind::Var { symbol, .. } = &e.kind {
                        used.insert(*symbol);
                    }
                });
                used
            })
            .collect();
        let symbols: Vec<Symbol> = members.iter().map(|&i| bindings[i].0).collect();
        let member_of: HashMap<Symbol, usize> =
            symbols.iter().enumerate().map(|(m, s)| (*s, m)).collect();
        let mentions: Vec<Vec<usize>> = members
            .iter()
            .map(|&i| {
                let mut mentioned: Vec<usize> = used[i]
                    .iter()
                    .filter_map(|s| member_of.get(s).copied())
                    .filter(|&m| symbols[m] != bindings[i].0)
                    .collect();
                mentioned.sort_unstable();
                mentioned
            })
            .collect();
        let groups: Vec<Vec<usize>> = function_groups(&mentions)
            .into_iter()
            .filter(|group| group.len() > 1 || used[members[group[0]]].contains(&symbols[group[0]]))
            .map(|group| group.into_iter().map(|m| members[m]).collect())
            .collect();
        let units = self.place_groups(&bindings, &used, &groups)?;
        self.chain(&bindings, &groups, &units, tail)
    }

    /// The order of a block's bindings and groups: the value bindings in
    /// source order, each group directly after the last binding or group its
    /// members mention. `None` when a binding needs a group whose own
    /// dependencies come later, which the checker rejects.
    fn place_groups(
        &mut self,
        bindings: &[(Symbol, &str, &Expr)],
        used: &[HashSet<Symbol>],
        groups: &[Vec<usize>],
    ) -> Option<Vec<Unit>> {
        let grouped: HashSet<usize> = groups.iter().flatten().copied().collect();
        let owner = |symbol: &Symbol| {
            let at = bindings.iter().position(|b| b.0 == *symbol)?;
            Some(match groups.iter().position(|g| g.contains(&at)) {
                Some(g) => Unit::Group(g),
                None => Unit::Value(at),
            })
        };
        let needs = |at: usize| used[at].iter().filter_map(&owner).collect::<Vec<_>>();
        let group_needs: Vec<Vec<Unit>> = groups
            .iter()
            .enumerate()
            .map(|(g, members)| {
                let mut needed: Vec<Unit> = members.iter().flat_map(|&at| needs(at)).collect();
                needed.retain(|u| *u != Unit::Group(g));
                needed
            })
            .collect();
        let mut units = Vec::new();
        let done = |units: &mut Vec<Unit>| {
            while let Some(g) = (0..groups.len()).find(|&g| {
                !units.contains(&Unit::Group(g)) && group_needs[g].iter().all(|u| units.contains(u))
            }) {
                units.push(Unit::Group(g));
            }
        };
        done(&mut units);
        for i in (0..bindings.len()).filter(|i| !grouped.contains(i)) {
            if !needs(i).iter().all(|u| units.contains(u)) {
                return None;
            }
            units.push(Unit::Value(i));
            done(&mut units);
        }
        if units.len() != groups.len() + bindings.len() - grouped.len() {
            return None;
        }
        Some(units)
    }

    fn chain(
        &mut self,
        bindings: &[(Symbol, &str, &Expr)],
        groups: &[Vec<usize>],
        units: &[Unit],
        tail: Option<&Expr>,
    ) -> Option<Core> {
        let Some((unit, units)) = units.split_first() else {
            return match tail {
                Some(tail) => self.read(tail),
                None => self.var(&bindings.last()?.0),
            };
        };
        let group = match *unit {
            Unit::Value(at) => {
                let (symbol, _, value) = bindings[at];
                let value = self.read(value)?;
                self.scope.push(Binder::Bound(symbol));
                let body = self.chain(bindings, groups, units, tail);
                self.scope.pop();
                let meta = Meta {
                    symbol: Some(symbol),
                    ..Meta::default()
                };
                let bound = Core::Let(Box::new(value), Box::new(body?));
                return Some(Core::Node(meta, Box::new(bound)));
            }
            Unit::Group(g) => &groups[g],
        };
        let members: HashMap<Symbol, usize> = group
            .iter()
            .map(|&i| {
                let (symbol, name, _) = bindings[i];
                (symbol, self.label(name))
            })
            .collect();
        self.scope.push(Binder::Group(members));
        let fields: Option<Vec<(usize, Core)>> = group
            .iter()
            .map(|&i| {
                let label = self.label(bindings[i].1);
                Some((label, self.read(bindings[i].2)?))
            })
            .collect();
        let body = fields.and_then(|fields| {
            let body = self.chain(bindings, groups, units, tail)?;
            Some(Core::Letrec(fields, Box::new(body)))
        });
        self.scope.pop();
        body
    }

    /// `group` as the calculus declares it: numbered by first use, so two
    /// groups of one shape stay two.
    fn group_decl(&mut self, group: &Arc<Group>) -> Option<GroupDecl> {
        let Some(slots) = group_slots(group, self.certify) else {
            self.stuck.get_or_insert("a tag payload with no slot");
            return None;
        };
        let name = match self.groups.iter().position(|g| Arc::ptr_eq(g, group)) {
            Some(name) => name,
            None => {
                self.groups.push(group.clone());
                self.groups.len() - 1
            }
        };
        Some((name, slots))
    }

    /// `Tag(a, b)` is the tag with a record of its slots, an `Int` made a
    /// `Float` where the slot is one.
    fn tag(&mut self, name: &str, payload: Option<&Expr>, group: &Arc<Group>) -> Option<Core> {
        let decl = self.group_decl(group)?;
        let slots = &decl.1;
        let tag = group.tags.iter().position(|(n, _)| n == name)?;
        let values: Vec<&Expr> = match (payload, slots[tag].len()) {
            (None, 0) => Vec::new(),
            (Some(only), 1) => vec![only],
            (Some(record), n) if n > 1 => match &record.kind {
                ExprKind::Record { fields } if fields.len() == n => {
                    fields.iter().map(|(_, value)| value).collect()
                }
                _ => return None,
            },
            _ => return None,
        };
        let mut read = Vec::new();
        for (value, code) in values.into_iter().zip(&slots[tag]) {
            let mut core = self.read(value)?;
            if *code == 2 && self.node_ty(value) == Some(&Ty::Int) {
                core = Core::ToFloat(Box::new(core));
            }
            read.push(core);
        }
        Some(Core::Con(decl, tag, read))
    }

    /// What lowering's `Trap` is to the calculus: `letrec f = program(x) do f(x) done in f()`,
    /// a term of every type that never returns, as the checker types a trap.
    fn diverge(&mut self) -> Core {
        let label = self.label("@trap");
        let call = |depth| Core::Proj(Box::new(Core::Var(depth)), label);
        let step = Core::App(Box::new(call(1)), Box::new(Core::Var(0)));
        let meta = Meta {
            diverge: true,
            ..Meta::default()
        };
        let trap = Core::Letrec(
            vec![(label, Core::Abs(Box::new(step)))],
            Box::new(Core::App(Box::new(call(0)), Box::new(Core::Unit))),
        );
        Core::Node(meta, Box::new(trap))
    }

    /// Each arm binds the payload as one variable and each name as a `let` of
    /// its slot, in the arm's body; the `else` binds nothing.
    fn match_arms(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        else_branch: Option<&Expr>,
    ) -> Option<Core> {
        let group = match &arms.first()?.pattern.group {
            Some(group) => group.clone(),
            None => self.host_group.clone()?,
        };
        let group = &group;
        let decl = self.group_decl(group)?;
        let slots = &decl.1;
        let scrutinee = self.read(scrutinee)?;
        let mut read = Vec::new();
        for arm in arms {
            let arm_group = arm.pattern.group.as_ref().or(self.host_group.as_ref());
            if !arm_group.is_some_and(|g| Arc::ptr_eq(g, group)) {
                return None;
            }
            let tag = group.tags.iter().position(|(n, _)| *n == arm.pattern.tag)?;
            let binders: Vec<_> = arm.pattern.payload.binders().collect();
            if binders.len() > slots[tag].len() {
                return None;
            }
            let mark = self.scope.len();
            self.scope.push(Binder::Bound(Symbol::MAX));
            self.scope
                .extend(binders.iter().map(|p| Binder::Bound(p.symbol)));
            let body = self.read(&arm.body);
            self.scope.truncate(mark);
            let body = (0..binders.len()).rev().fold(body?, |body, i| {
                Core::Let(
                    Box::new(Core::Slot(Box::new(Core::Var(i)), i)),
                    Box::new(body),
                )
            });
            read.push((tag, body));
        }
        let otherwise = match else_branch {
            Some(Expr {
                kind: ExprKind::Trap(_),
                ..
            }) => Some(Box::new(self.diverge())),
            Some(body) => Some(Box::new(self.read(body)?)),
            None if self
                .host_group
                .as_ref()
                .is_some_and(|h| Arc::ptr_eq(h, group))
                && (0..group.tags.len()).any(|t| !read.iter().any(|(at, _)| *at == t)) =>
            {
                Some(Box::new(self.diverge()))
            }
            None => None,
        };
        Some(Core::Match(decl, Box::new(scrutinee), read, otherwise))
    }

    pub fn read(&mut self, expr: &Expr) -> Option<Core> {
        let meta = Meta {
            id: Some(expr.id),
            ..Meta::default()
        };
        let kind = self.read_kind(expr);
        if kind.is_none() && self.stuck.is_none() {
            self.stuck = Some(match &expr.kind {
                ExprKind::Unit => "unit",
                ExprKind::Int(_) => "an integer too large for the calculus",
                ExprKind::Float(_) => "a float",
                ExprKind::Str(_) => "a string",
                ExprKind::Bool(_) => "a bool",
                ExprKind::Var { .. } => "a variable no binder in scope binds",
                ExprKind::Builtin(_) => "a builtin",
                ExprKind::Trap(_) => "trap",
                ExprKind::Foreign { .. } => "foreign",
                ExprKind::Func { .. } => "a function",
                ExprKind::App { .. } => "a call",
                ExprKind::If { .. } => "if",
                ExprKind::And { .. } | ExprKind::Or { .. } | ExprKind::Not(_) => "and, or, not",
                ExprKind::Let { .. } => "a block that places no groups",
                ExprKind::Bin { .. } => "an operator whose operands have no signature",
                ExprKind::Record { .. } => "a record with a repeated label",
                ExprKind::Spread { .. } => "spread",
                ExprKind::Restrict { .. } => "a rest pattern with no fields",
                ExprKind::Field { .. } => "a field",
                ExprKind::Tag { .. } => "a tag with an unwritable payload",
                ExprKind::Match { .. } => "a match with an unwritable arm",
            });
        }
        Some(Core::Node(meta, Box::new(kind?)))
    }

    fn read_kind(&mut self, expr: &Expr) -> Option<Core> {
        match &expr.kind {
            ExprKind::Int(n) => {
                let num = Some(*n)
                    .filter(|n| n.unsigned_abs() < 1 << 30)
                    .map(Core::Num)?;
                match self.node_ty(expr) {
                    Some(Ty::Float) if self.in_comparison > 0 => Some(Core::ToFloat(Box::new(num))),
                    _ => Some(num),
                }
            }
            ExprKind::Float(_) => Some(Core::Float),
            ExprKind::Str(text) => Some(Core::Str(text.bytes().collect())),
            ExprKind::Unit => Some(Core::Unit),
            ExprKind::Bool(b) => Some(Core::Bool(*b)),
            ExprKind::If {
                cond,
                then_branch,
                else_branch: Some(else_branch),
            } => {
                let result = self.node_ty(expr) == Some(&Ty::Float);
                let branch = |this: &mut Self, branch: &Expr| {
                    let value = this.read(branch)?;
                    let widens = result && this.node_ty(branch) == Some(&Ty::Int);
                    Some(if widens {
                        Core::ToFloat(Box::new(value))
                    } else {
                        value
                    })
                };
                Some(Core::If(
                    Box::new(self.read(cond)?),
                    Box::new(branch(self, then_branch)?),
                    Box::new(branch(self, else_branch)?),
                ))
            }
            ExprKind::If {
                cond,
                then_branch,
                else_branch: None,
            } => Some(Core::If(
                Box::new(self.read(cond)?),
                Box::new(self.read(then_branch)?),
                Box::new(Core::Unit),
            )),
            ExprKind::And { lhs, rhs } => Some(Core::If(
                Box::new(self.read(lhs)?),
                Box::new(self.read(rhs)?),
                Box::new(Core::Bool(false)),
            )),
            ExprKind::Or { lhs, rhs } => Some(Core::If(
                Box::new(self.read(lhs)?),
                Box::new(Core::Bool(true)),
                Box::new(self.read(rhs)?),
            )),
            ExprKind::Not(operand) => Some(Core::If(
                Box::new(self.read(operand)?),
                Box::new(Core::Bool(false)),
                Box::new(Core::Bool(true)),
            )),
            ExprKind::Bin { op, lhs, rhs } => {
                let comparison = matches!(
                    op,
                    BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte | BinOp::Eq | BinOp::Ne
                );
                self.in_comparison += usize::from(comparison);
                let operands = (self.read(lhs), self.read(rhs));
                self.in_comparison -= usize::from(comparison);
                let (mut a, mut b) = (operands.0?, operands.1?);
                if self.types.is_some() {
                    let to_float = |c: Core| Core::ToFloat(Box::new(c));
                    let generic = (comparison
                        || matches!(
                            op,
                            BinOp::Add
                                | BinOp::Sub
                                | BinOp::Mul
                                | BinOp::Div
                                | BinOp::FloorDiv
                                | BinOp::Mod
                        ))
                        && [lhs, rhs]
                            .iter()
                            .any(|e| matches!(self.node_ty(e), Some(Ty::Var(_))));
                    if !generic {
                        let division = *op == BinOp::Div;
                        let (x, y) = (
                            self.operand_ty(lhs, rhs, comparison || division)?,
                            self.operand_ty(rhs, lhs, comparison || division)?,
                        );
                        match (op, x, y) {
                            (BinOp::Div, Ty::Record(_), _) | (BinOp::Div, _, Ty::Record(_)) => {}
                            (BinOp::Div, x, y) => {
                                if x != Ty::Float {
                                    a = to_float(a);
                                }
                                if y != Ty::Float {
                                    b = to_float(b);
                                }
                            }
                            (_, Ty::Int, Ty::Int)
                                if !comparison && self.node_ty(expr) == Some(&Ty::Float) =>
                            {
                                (a, b) = (to_float(a), to_float(b));
                            }
                            (_, Ty::Int, Ty::Float) => a = to_float(a),
                            (_, Ty::Float, Ty::Int) => b = to_float(b),
                            _ => {}
                        }
                    }
                }
                Some(Core::Bin(*op, Box::new(a), Box::new(b)))
            }
            ExprKind::Var { symbol, .. } => self.var(symbol),
            ExprKind::Foreign { params, ret, .. } if self.certify => {
                self.host_sigs.push((params.clone(), ret.clone()));
                Some(Core::Host(self.host_sigs.len() - 1))
            }
            ExprKind::Builtin(
                builtin @ (Builtin::WriteText
                | Builtin::WriteNumber
                | Builtin::WriteWhole
                | Builtin::EndLine),
            ) if self.certify => {
                let (params, ret) = match builtin {
                    Builtin::WriteText => (vec![Boundary::Str], Boundary::Unit),
                    Builtin::WriteNumber => (vec![Boundary::Number], Boundary::Unit),
                    Builtin::WriteWhole => (vec![Boundary::Int], Boundary::Unit),
                    _ => (Vec::new(), Boundary::Unit),
                };
                self.host_sigs.push((params, ret));
                Some(Core::Host(self.host_sigs.len() - 1))
            }
            ExprKind::Trap(_) if self.certify => Some(self.diverge()),
            ExprKind::Foreign { params, ret, .. } => {
                let mut ty = boundary_sexp(ret)?.to_string();
                if params.is_empty() {
                    ty = format!("(arr unit {ty})");
                }
                for param in params.iter().rev() {
                    ty = format!("(arr {} {ty})", boundary_sexp(param)?);
                }
                self.hosts.push(ty);
                Some(Core::Host(self.hosts.len() - 1))
            }
            ExprKind::Func { params, body } if params.is_empty() => {
                self.unary &= self.types.is_some();
                let mark = self.scope.len();
                self.scope.push(Binder::Bound(Symbol::MAX));
                self.scope.push(Binder::Bound(Symbol::MAX));
                let body = self.read(body);
                self.scope.truncate(mark);
                let pin = Core::Bin(BinOp::Eq, Box::new(Core::Var(0)), Box::new(Core::Unit));
                Some(Core::Abs(Box::new(Core::Let(
                    Box::new(pin),
                    Box::new(body?),
                ))))
            }
            ExprKind::Func { params, body } => {
                self.unary &= params.len() == 1;
                let mark = self.scope.len();
                self.scope
                    .extend(params.iter().map(|p| Binder::Bound(p.symbol)));
                let body = self.read(body);
                self.scope.truncate(mark);
                Some(
                    params
                        .iter()
                        .fold(body?, |body, _| Core::Abs(Box::new(body))),
                )
            }
            ExprKind::App { callee, args } if args.is_empty() => {
                self.unary &= self.types.is_some();
                Some(Core::App(
                    Box::new(self.read(callee)?),
                    Box::new(Core::Unit),
                ))
            }
            ExprKind::App { callee, args } => {
                self.unary &= args.len() == 1;
                let params = match self.node_ty(callee) {
                    Some(Ty::Func(params, _)) if params.len() == args.len() => Some(params.clone()),
                    _ => None,
                };
                let callee = self.read(callee)?;
                args.iter()
                    .enumerate()
                    .try_fold(callee, |callee, (i, arg)| {
                        let mut value = self.read(arg)?;
                        if let Some(params) = &params
                            && params[i] == Ty::Float
                            && self.node_ty(arg) == Some(&Ty::Int)
                        {
                            value = Core::ToFloat(Box::new(value));
                        }
                        Some(Core::App(Box::new(callee), Box::new(value)))
                    })
            }
            ExprKind::Let { .. } => self.block(expr),
            ExprKind::Record { fields } => {
                let mut seen = Vec::new();
                let mut out = Vec::new();
                for (label, value) in fields {
                    if seen.contains(label) {
                        return None;
                    }
                    seen.push(label.clone());
                    let label = self.label(label);
                    let body = self.read(value)?;
                    self.has_method |= is_method(value);
                    out.push((
                        label,
                        if is_method(value) {
                            Core::Meth(Box::new(body))
                        } else {
                            body
                        },
                    ));
                }
                Some(Core::Rec(out))
            }
            ExprKind::Field { record, label } => {
                let base = self.read(record)?;
                Some(Core::Proj(Box::new(base), self.label(label)))
            }
            ExprKind::Spread { base, fields } => {
                fields
                    .iter()
                    .try_fold(self.read(base)?, |base, (label, value)| {
                        let label = self.label(label);
                        Some(Core::Spread(
                            Box::new(base),
                            label,
                            Box::new(self.read(value)?),
                        ))
                    })
            }
            ExprKind::Tag {
                name,
                payload,
                group: Some(group),
            } => self.tag(name, payload.as_deref(), group),
            ExprKind::Match {
                scrutinee,
                arms,
                else_branch,
            } => self.match_arms(scrutinee, arms, else_branch.as_deref()),
            ExprKind::Restrict { record, labels } => {
                if labels.is_empty() {
                    self.empty_rest = true;
                    return None;
                }
                labels.iter().try_fold(self.read(record)?, |record, label| {
                    Some(Core::Restrict(Box::new(record), self.label(label)))
                })
            }
            ExprKind::Builtin(Builtin::Describe) if self.certify => {
                Some(Core::Abs(Box::new(self.diverge())))
            }
            ExprKind::Tag {
                name,
                payload,
                group: None,
            } => {
                let Some(host) = self.host_group.clone() else {
                    self.stuck = Some("a host tag");
                    return None;
                };
                self.tag(name, payload.as_deref(), &host)
            }
            _ => None,
        }
    }
}

/// Whether `expr` is a function whose first parameter is `self`, which is what
/// the checker reads as a method when it is a field of a record literal.
fn is_method(expr: &Expr) -> bool {
    matches!(&expr.kind, ExprKind::Func { params, .. }
        if params.first().is_some_and(|p| p.name == "self"))
}

/// The fields of a closed row, in order; `None` when it is open or has a
/// presence entry.
pub fn closed_fields(row: &Row) -> Option<Vec<(&str, &Ty)>> {
    let mut fields = Vec::new();
    let mut at = row;
    loop {
        match at {
            Row::Empty => return Some(fields),
            Row::Extend {
                label, field, rest, ..
            } => {
                fields.push((label.as_str(), &**field));
                at = rest;
            }
            _ => return None,
        }
    }
}

/// The tags of a variant row, whatever it ends in.
fn tags_before_tail(row: &Row) -> Vec<(&str, &Ty)> {
    let mut fields = Vec::new();
    let mut at = row;
    while let Row::Extend {
        label, field, rest, ..
    } = at
    {
        fields.push((label.as_str(), &**field));
        at = rest;
    }
    fields
}

/// The parts of `actual` that stand where `pattern`, a tag's payload type in a
/// group, holds one of the group's parameters.
pub fn read_params<'a>(pattern: &Ty, actual: &'a Ty, params: &mut [Option<&'a Ty>]) {
    match (pattern, actual) {
        (&Ty::Var(v), _) if v < Group::SELF && Group::SELF - 1 - v < params.len() as TypeVar => {
            params[(Group::SELF - 1 - v) as usize].get_or_insert(actual);
        }
        (Ty::Record(wanted), Ty::Record(given)) => {
            if let (Some(wanted), Some(given)) = (closed_fields(wanted), closed_fields(given)) {
                for (label, field) in wanted {
                    if let Some((_, part)) = given.iter().find(|(l, _)| *l == label) {
                        read_params(field, part, params);
                    }
                }
            }
        }
        _ => {}
    }
}

/// The types at a use of a tag's slots that have no code of their own, in the
/// order `group_slots` numbers them as further parameters.
fn uncoded_slots<'a>(group: &Group, pattern: &Ty, actual: &'a Ty) -> Vec<&'a Ty> {
    let uses: Vec<&Ty> = match pattern {
        Ty::Unit => Vec::new(),
        Ty::Record(row) if positional_fields(row).is_some() => match actual {
            Ty::Record(given) => positional_fields(given).unwrap_or_default(),
            _ => Vec::new(),
        },
        _ => vec![actual],
    };
    payload_slots(pattern)
        .into_iter()
        .zip(uses)
        .filter(|(slot, _)| slot_code(slot, group).is_none())
        .map(|(_, used)| used)
        .collect()
}

// ---------------------------------------------------------------------------------------------
// The certificate (ADR 0045)
// ---------------------------------------------------------------------------------------------

use crate::Checked;
use crate::infer::Typed;
use crate::kinds::{Kind, Kinds};
use goat_cert::cert::{ArmDeriv, Cert, Deriv};
use goat_cert::env::{
    CRKind, CSort, Denv, Scheme as CScheme, Sort, gen_env, rlacks_d, rm, tag_payload,
};
use goat_cert::syntax::{self as cx, Atom, Bop, Exp, Field, Label, open_typ};
use goat_cert::{CertError, check};
use std::collections::BTreeSet;

type CTyp = cx::Typ;
type CRow = cx::Row;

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

type R<T> = Result<T, Failure>;
type Out = (Exp, Deriv, CTyp);

fn internal<T>(why: impl Into<String>) -> R<T> {
    Err(Failure::Internal(why.into()))
}

fn bx<T>(t: T) -> Box<T> {
    Box::new(t)
}

struct Entry {
    scheme: CScheme,
}

/// The first of the foreign type groups' names; declared groups are numbered from 0.
const FOREIGN_GROUP: u32 = 1 << 31;

struct Exporter<'a> {
    typed: &'a Typed,
    labels: Vec<String>,
    label_ids: HashMap<String, usize>,
    groups: Vec<Arc<Group>>,
    /// Whether `groups[0]` is the group of the host's tags.
    has_host_group: bool,
    foreign: Vec<String>,
    hosts: Vec<(Atom, CTyp)>,
    next: Atom,
    scope: Vec<Entry>,
    /// How many schemes of `scope` each type and row variable is free in.
    scope_free_t: HashMap<Atom, usize>,
    scope_free_r: HashMap<Atom, usize>,
    binders: Vec<TypeVar>,
    /// The variables some `let` or `letrec` generalizes, as the first pass found them.
    quantified: BTreeSet<Atom>,
    /// On the second pass, the variables the first pass found; every other variable is free
    /// in the program, and a free variable gets a type that satisfies its sort.
    ground: Option<BTreeSet<Atom>>,
    saw_mu: bool,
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

fn slot_ty(w: &cx::Gdecl, ts: &[CTyp], code: u32) -> CTyp {
    match code {
        0 => CTyp::grp(&Arc::new(w.clone()), cx::spine(ts)),
        1 => CTyp::Int,
        2 => CTyp::Float,
        3 => CTyp::Bool,
        4 => CTyp::Unit,
        5 => CTyp::String,
        _ => ts.get((code - 6) as usize).cloned().unwrap_or(CTyp::Unit),
    }
}

fn unspine(t: &CTyp) -> Vec<CTyp> {
    let mut ts = Vec::new();
    let mut at = t;
    while let CTyp::Arrow(a, rest) = at {
        ts.push((**a).clone());
        at = rest;
    }
    ts
}

/// `r` split at its first entry labelled `l`: the presence it carries (`None` for a plain
/// field), its type, and the row without it.
fn split_label(r: &CRow, l: Label) -> Option<(Option<CTyp>, CTyp, CRow)> {
    match r {
        CRow::Empty | CRow::Var(_) => None,
        CRow::Ext(l2, t, rest) => {
            if *l2 == l {
                Some((None, (**t).clone(), (**rest).clone()))
            } else {
                let (p, t0, r0) = split_label(rest, l)?;
                Some((p, t0, CRow::ext(*l2, (**t).clone(), r0)))
            }
        }
        CRow::Maybe(l2, p, t, rest) => {
            if *l2 == l {
                Some((Some((**p).clone()), (**t).clone(), (**rest).clone()))
            } else {
                let (p0, t0, r0) = split_label(rest, l)?;
                Some((p0, t0, CRow::maybe(*l2, (**p).clone(), (**t).clone(), r0)))
            }
        }
    }
}

type TypeMap = BTreeMap<Atom, CTyp>;
type RowMap = BTreeMap<Atom, CRow>;

fn ap_typ(cs: &TypeMap, cr: &RowMap, t: &CTyp) -> CTyp {
    match t {
        CTyp::Var(a) => cs.get(a).cloned().unwrap_or_else(|| t.clone()),
        CTyp::Arrow(a, b) => CTyp::arrow(ap_typ(cs, cr, a), ap_typ(cs, cr, b)),
        CTyp::Record(r) => CTyp::record(ap_row(cs, cr, r)),
        CTyp::Mu(b) => CTyp::mu(ap_typ(cs, cr, b)),
        CTyp::Grp(w, a) => CTyp::grp(w, ap_typ(cs, cr, a)),
        _ => t.clone(),
    }
}

fn ap_row(cs: &TypeMap, cr: &RowMap, r: &CRow) -> CRow {
    match r {
        CRow::Empty => CRow::Empty,
        CRow::Var(v) => cr.get(v).cloned().unwrap_or_else(|| r.clone()),
        CRow::Ext(l, t, rest) => CRow::ext(*l, ap_typ(cs, cr, t), ap_row(cs, cr, rest)),
        CRow::Maybe(l, p, t, rest) => CRow::maybe(
            *l,
            ap_typ(cs, cr, p),
            ap_typ(cs, cr, t),
            ap_row(cs, cr, rest),
        ),
    }
}

struct Matcher<'a> {
    tq: &'a BTreeSet<Atom>,
    rq: &'a BTreeSet<Atom>,
    cs: TypeMap,
    cr: RowMap,
}

impl Matcher<'_> {
    fn typ(&mut self, pattern: &CTyp, actual: &CTyp) {
        match (pattern, actual) {
            (CTyp::Var(a), _) if self.tq.contains(a) => {
                self.cs.entry(*a).or_insert_with(|| actual.clone());
            }
            (CTyp::Arrow(p1, p2), CTyp::Arrow(a1, a2)) => {
                self.typ(p1, a1);
                self.typ(p2, a2);
            }
            (CTyp::Record(p), CTyp::Record(a)) => self.row(p, a),
            (CTyp::Mu(p), CTyp::Mu(a)) | (CTyp::Grp(_, p), CTyp::Grp(_, a)) => self.typ(p, a),
            _ => {}
        }
    }

    fn row(&mut self, pattern: &CRow, actual: &CRow) {
        let mut entries: Vec<(Label, Option<CTyp>, CTyp)> = Vec::new();
        let mut at = actual;
        let tail = loop {
            match at {
                CRow::Ext(l, t, rest) => {
                    entries.push((*l, None, (**t).clone()));
                    at = rest;
                }
                CRow::Maybe(l, p, t, rest) => {
                    entries.push((*l, Some((**p).clone()), (**t).clone()));
                    at = rest;
                }
                _ => break at.clone(),
            }
        };
        let mut at = pattern;
        loop {
            match at {
                CRow::Ext(l, t, rest) => {
                    if let Some(pos) = entries.iter().position(|e| e.0 == *l) {
                        let (_, _, field) = entries.remove(pos);
                        self.typ(t, &field);
                    }
                    at = rest;
                }
                CRow::Maybe(l, p, t, rest) => {
                    if let Some(pos) = entries.iter().position(|e| e.0 == *l) {
                        let (_, pres, field) = entries.remove(pos);
                        self.typ(p, &pres.unwrap_or(CTyp::Unit));
                        self.typ(t, &field);
                    } else {
                        self.typ(p, &CTyp::Bool);
                    }
                    at = rest;
                }
                CRow::Var(r) if self.rq.contains(r) => {
                    let rest = entries
                        .into_iter()
                        .rev()
                        .fold(tail, |rest, (l, p, t)| match p {
                            None => CRow::ext(l, t, rest),
                            Some(p) => CRow::maybe(l, p, t, rest),
                        });
                    self.cr.entry(*r).or_insert(rest);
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
        *self.label_ids.entry(name.to_string()).or_insert_with(|| {
            self.labels.push(name.to_string());
            self.labels.len() - 1
        }) as Label
    }

    fn grounded(&self, v: TypeVar) -> bool {
        self.ground.as_ref().is_some_and(|q| !q.contains(&v))
    }

    fn var_typ(&self, v: TypeVar) -> CTyp {
        if let Some(pos) = self.binders.iter().rposition(|b| *b == v) {
            return CTyp::Bvar((self.binders.len() - 1 - pos) as u32);
        }
        let sort = sort_of(self.typed.var_kinds.get(&v));
        if sort == Sort::Quot {
            return CTyp::Float;
        }
        if !self.grounded(v) {
            return CTyp::Var(v);
        }
        match sort {
            Sort::Quot => CTyp::Float,
            Sort::Literal | Sort::Numeric => CTyp::Int,
            Sort::Eq | Sort::Any => CTyp::Unit,
        }
    }

    fn foreign_typ(&mut self, name: &str) -> CTyp {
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
        CTyp::grp(&w, CTyp::Unit)
    }

    fn boundary_typ(&mut self, b: &Boundary) -> CTyp {
        match b {
            Boundary::Number => CTyp::Float,
            Boundary::Int => CTyp::Int,
            Boundary::Bool => CTyp::Bool,
            Boundary::Unit => CTyp::Unit,
            Boundary::Str => CTyp::String,
            Boundary::Foreign(name) => self.foreign_typ(name),
        }
    }

    fn typ(&mut self, ty: &Ty) -> R<CTyp> {
        Ok(match ty {
            Ty::Int => CTyp::Int,
            Ty::Float => CTyp::Float,
            Ty::Str => CTyp::String,
            Ty::Bool => CTyp::Bool,
            Ty::Unit => CTyp::Unit,
            Ty::Var(v) => self.var_typ(*v),
            Ty::Func(params, ret) => {
                let mut t = self.typ(ret)?;
                if params.is_empty() {
                    t = CTyp::arrow(CTyp::Unit, t);
                }
                for p in params.iter().rev() {
                    t = CTyp::arrow(self.typ(p)?, t);
                }
                t
            }
            Ty::Record(row) => CTyp::record(self.row(row)?),
            Ty::Variant(row) => self.variant(row, None)?,
            Ty::Rec(binder, body) => match &**body {
                Ty::Variant(row) => self.variant(row, Some(*binder))?,
                _ => {
                    self.saw_mu = true;
                    self.binders.push(*binder);
                    let body = self.typ(body);
                    self.binders.pop();
                    CTyp::mu(body?)
                }
            },
            Ty::Foreign(name) => self.foreign_typ(name),
        })
    }

    fn row(&mut self, row: &Row) -> R<CRow> {
        Ok(match row {
            Row::Empty => CRow::Empty,
            Row::Var(v) if self.grounded(*v) => CRow::Empty,
            Row::Var(v) => CRow::Var(*v),
            Row::Extend {
                label, field, rest, ..
            } => {
                let l = self.label(label);
                CRow::ext(l, self.typ(field)?, self.row(rest)?)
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
                CRow::maybe(l, p, self.typ(field)?, self.row(rest)?)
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

    fn gdecl(&self, at: usize) -> R<cx::Group> {
        let slots = group_slots(&self.groups[at], true)
            .ok_or(Failure::Gap("a tag payload with no slot"))?;
        Ok(Arc::new(group_decl_of(&(at, slots))))
    }

    /// A variant of a declared group, as the group applied to the types in its parameter slots.
    fn variant(&mut self, row: &Row, binder: Option<TypeVar>) -> R<CTyp> {
        let closed = closed_fields(row);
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
        let params = if host {
            Some(params.into_iter().map(|p| p.unwrap_or(&unit)).collect())
        } else {
            params.into_iter().collect::<Option<Vec<_>>>()
        };
        let Some(mut params) = params else {
            return internal("a group parameter has no type");
        };
        params.extend(coded);
        let knot = binder.filter(|b| {
            params.iter().any(|p| {
                let mut free = BTreeSet::new();
                p.free_vars(&mut free);
                free.contains(b)
            })
        });
        if let Some(binder) = knot {
            self.saw_mu = true;
            self.binders.push(binder);
        }
        let ts: R<Vec<CTyp>> = params.into_iter().map(|p| self.typ(p)).collect();
        if knot.is_some() {
            self.binders.pop();
        }
        let t = CTyp::grp(&self.gdecl(at)?, cx::spine(&ts?));
        Ok(if knot.is_some() { CTyp::mu(t) } else { t })
    }

    fn node_typ(&mut self, id: ExprId) -> R<Option<CTyp>> {
        match self.typed.node_types.get(&id) {
            Some(ty) => Ok(Some(self.typ(ty)?)),
            None => Ok(None),
        }
    }

    fn enter(&mut self, scheme: CScheme) {
        self.count_free(&scheme, true);
        self.scope.push(Entry { scheme });
    }

    fn leave(&mut self) {
        if let Some(entry) = self.scope.pop() {
            self.count_free(&entry.scheme, false);
        }
    }

    fn count_free(&mut self, scheme: &CScheme, entering: bool) {
        let (mut vt, mut vr) = (BTreeSet::new(), BTreeSet::new());
        scheme.ftv(&mut vt);
        scheme.frv(&mut vr);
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

    /// The variables of `t` free in neither `pin` nor the context.
    fn quantify(&self, t: &CTyp, pin: Option<&CTyp>) -> (BTreeSet<Atom>, BTreeSet<Atom>) {
        let (mut vt, mut vr) = (BTreeSet::new(), BTreeSet::new());
        cx::ftv_typ(t, &mut vt);
        cx::frv_typ(t, &mut vr);
        let (mut pinned_t, mut pinned_r) = (BTreeSet::new(), BTreeSet::new());
        if let Some(pin) = pin {
            cx::ftv_typ(pin, &mut pinned_t);
            cx::frv_typ(pin, &mut pinned_r);
        }
        vt.retain(|a| !self.scope_free_t.contains_key(a) && !pinned_t.contains(a));
        vr.retain(|a| !self.scope_free_r.contains_key(a) && !pinned_r.contains(a));
        (vt, vr)
    }

    /// The sort of each generalized type variable and the row kind of each row variable.
    fn kinds(&mut self, vt: &BTreeSet<Atom>, vr: &BTreeSet<Atom>) -> (CSort, CRKind) {
        self.quantified.extend(vt);
        self.quantified.extend(vr);
        let ks = vt
            .iter()
            .map(|a| (*a, sort_of(self.typed.var_kinds.get(a))))
            .filter(|(_, s)| *s != Sort::Any)
            .collect();
        let typed = self.typed;
        let mut rks = CRKind::new();
        for r in vr {
            let sort = sort_of(typed.row_var_kinds.get(r));
            let lacks: Vec<Label> = typed
                .row_lacks
                .get(r)
                .into_iter()
                .flatten()
                .map(|l| self.label(l))
                .collect();
            if sort != Sort::Any || !lacks.is_empty() {
                rks.push((*r, (sort, lacks)));
            }
        }
        (ks, rks)
    }

    /// A type that stands where a quantified variable of this sort may.
    fn witness(&self, s: &CScheme, a: Atom) -> CTyp {
        match goat_cert::env::sortfn(&s.sk, a) {
            Sort::Quot => CTyp::Float,
            Sort::Literal | Sort::Numeric => CTyp::Int,
            Sort::Eq | Sort::Any => CTyp::Unit,
        }
    }

    /// The instantiation under which `pattern`, a type built from the scheme's body, is
    /// `actual`.
    fn instance(&self, s: &CScheme, pattern: &CTyp, actual: Option<&CTyp>) -> (TypeMap, RowMap) {
        let mut m = Matcher {
            tq: &s.tq,
            rq: &s.rq,
            cs: TypeMap::new(),
            cr: RowMap::new(),
        };
        if let Some(actual) = actual {
            m.typ(pattern, actual);
        }
        let (mut cs, mut cr) = (m.cs, m.cr);
        for &a in &s.tq {
            cs.entry(a).or_insert_with(|| self.witness(s, a));
        }
        for &r in &s.rq {
            cr.entry(r).or_insert(CRow::Empty);
        }
        (cs, cr)
    }

    fn fit((e, dv, t): Out, want: Option<&CTyp>) -> Out {
        match want {
            Some(w) if *w != t => (
                e,
                Deriv::Conv {
                    to: w.clone(),
                    inner: bx(dv),
                },
                w.clone(),
            ),
            _ => (e, dv, t),
        }
    }

    fn var_use(&mut self, i: u32, field: Option<Label>, want: Option<&CTyp>) -> R<Out> {
        let Some(at) = self.scope.len().checked_sub(i as usize + 1) else {
            return internal("a variable has no binder");
        };
        let scheme = self.scope[at].scheme.clone();
        let pattern = match field {
            None => scheme.body.clone(),
            Some(l) => match &scheme.body {
                CTyp::Record(r) => match split_label(r, l) {
                    Some((_, t, _)) => t,
                    None => return internal("a group has no such member"),
                },
                _ => return internal("a group is not a record"),
            },
        };
        let (cs, cr) = self.instance(&scheme, &pattern, want);
        let t = ap_typ(&cs, &cr, &scheme.body);
        let dv = Deriv::Var {
            cs: cs.into_iter().collect(),
            cr: cr.into_iter().collect(),
        };
        Ok((Exp::Bvar(i), dv, t))
    }

    fn go(&mut self, d: &Denv, core: &Core, want: Option<&CTyp>) -> R<Out> {
        if let Core::Node(meta, inner) = core {
            if meta.diverge {
                return Ok(Self::fit(self.diverge(want)?, want));
            }
            if let (Some(_), Core::Let(v, b)) = (meta.symbol, &**inner) {
                return Ok(Self::fit(self.let_(d, meta.symbol, v, b, want)?, want));
            }
            let node = match meta.id {
                Some(id) => self.node_typ(id)?,
                None => None,
            };
            let w = node.as_ref().or(want);
            let out = self.go(d, inner, w)?;
            return Ok(Self::fit(out, want));
        }
        let out = self.rule(d, core, want)?;
        Ok(Self::fit(out, want))
    }

    /// The type of `core` at its own node when it has one, else `want`.
    fn own_type(&mut self, core: &Core, want: Option<&CTyp>) -> R<Option<CTyp>> {
        Ok(match node_id(core) {
            Some(id) => self.node_typ(id)?.or_else(|| want.cloned()),
            None => want.cloned(),
        })
    }

    fn rule(&mut self, d: &Denv, core: &Core, want: Option<&CTyp>) -> R<Out> {
        match core {
            Core::Node(..) => self.go(d, core, want),
            Core::Var(i) => self.var_use(*i as u32, None, want),
            Core::Host(k) => {
                let (atom, t) = self.hosts[*k].clone();
                Ok((
                    Exp::Fvar(atom),
                    Deriv::Var {
                        cs: vec![],
                        cr: vec![],
                    },
                    t,
                ))
            }
            Core::Num(n) => {
                let t = want.cloned().unwrap_or(CTyp::Int);
                Ok((Exp::Num(*n), Deriv::Num(t.clone()), t))
            }
            Core::Float => Ok((Exp::Dec, Deriv::Dec, CTyp::Float)),
            Core::Str(bytes) => Ok((Exp::Str(bytes.clone()), Deriv::Str, CTyp::String)),
            Core::Unit => Ok((Exp::Unit, Deriv::Unit, CTyp::Unit)),
            Core::Bool(true) => Ok((Exp::True, Deriv::True, CTyp::Bool)),
            Core::Bool(false) => Ok((Exp::False, Deriv::False, CTyp::Bool)),
            Core::If(c, a, b) => {
                let (ce, cd, _) = self.go(d, c, Some(&CTyp::Bool))?;
                let (ae, ad, at) = self.go(d, a, want)?;
                let (be, bd, _) = self.go(d, b, Some(&at))?;
                Ok((
                    Exp::Ite(bx(ce), bx(ae), bx(be)),
                    Deriv::If(bx(cd), bx(ad), bx(bd)),
                    at,
                ))
            }
            Core::Bin(op, a, b) => {
                let (ae, ad, at) = self.go(d, a, None)?;
                let (be, bd, _) = self.go(d, b, Some(&at))?;
                let op = bop(*op);
                let t = match op.kind() {
                    cx::BopKind::Cmp => CTyp::Bool,
                    _ => at,
                };
                Ok((Exp::Bin(bx(ae), op, bx(be)), Deriv::Bin(bx(ad), bx(bd)), t))
            }
            Core::ToFloat(e) => {
                let (ee, ed, _) = self.go(d, e, None)?;
                Ok((Exp::ToFloat(bx(ee)), Deriv::ToFloat(bx(ed)), CTyp::Float))
            }
            Core::Abs(body) => {
                let Some(CTyp::Arrow(t1, t2)) = want else {
                    return internal("a function has no function type");
                };
                let x = self.fresh();
                self.enter(CScheme::mono((**t1).clone()));
                let body = self.go(d, body, Some(t2));
                self.leave();
                let (be, bd, _) = body?;
                Ok((
                    Exp::Abs(bx(be)),
                    Deriv::Abs {
                        x,
                        t1: (**t1).clone(),
                        body: bx(bd),
                    },
                    CTyp::Arrow(t1.clone(), t2.clone()),
                ))
            }
            Core::App(f, a) => {
                let (fe, fd, ft) = self.go(d, f, None)?;
                let CTyp::Arrow(t1, t2) = ft else {
                    return internal("the callee is not a function");
                };
                let (ae, ad, _) = self.go(d, a, Some(&t1))?;
                Ok((
                    Exp::App(bx(fe), bx(ae)),
                    Deriv::App(bx(fd), bx(ad)),
                    (*t2).clone(),
                ))
            }
            Core::Let(v, b) => self.let_(d, None, v, b, want),
            Core::Letrec(fields, body) => self.letrec(d, fields, body, want),
            Core::Rec(fields) => self.record(d, fields),
            Core::Meth(e) => self.go(d, e, want),
            Core::Proj(e, label) => self.proj(d, e, *label as Label, want),
            Core::Slot(e, i) => self.proj(d, e, *i as Label, want),
            Core::Spread(base, label, value) => self.spread(d, base, *label as Label, value),
            Core::Restrict(e, label) => {
                let (ee, ed, et) = self.go(d, e, None)?;
                let CTyp::Record(row) = &et else {
                    return internal("a restriction of a non-record");
                };
                let Some((_, rest)) = rm(*label as Label, row) else {
                    return internal("a restriction of a missing field");
                };
                Ok((
                    Exp::Restrict(bx(ee), *label as Label),
                    Deriv::Restrict(bx(ed)),
                    CTyp::record(rest),
                ))
            }
            Core::Con(decl, tag, slots) => self.con(d, decl, *tag, slots, want),
            Core::Match(decl, scrutinee, arms, otherwise) => {
                self.match_(d, decl, scrutinee, arms, otherwise.as_deref(), want)
            }
        }
    }

    fn proj(&mut self, d: &Denv, e: &Core, label: Label, want: Option<&CTyp>) -> R<Out> {
        let (ee, ed, et) = match e {
            Core::Var(i) => {
                let (ee, ed, et) = self.var_use(*i as u32, Some(label), want)?;
                (ee, ed, et)
            }
            _ => self.go(d, e, None)?,
        };
        let CTyp::Record(row) = &et else {
            return internal("a projection of a non-record");
        };
        let Some((field, rest)) = rm(label, row) else {
            return internal("a projection of a missing field");
        };
        let target = CTyp::record(CRow::ext(label, field.clone(), rest));
        let (_, ed, _) = Self::fit((Exp::Unit, ed, et), Some(&target));
        Ok((Exp::Proj(bx(ee), label), Deriv::Proj(bx(ed)), field))
    }

    fn record(&mut self, d: &Denv, fields: &[(usize, Core)]) -> R<Out> {
        let mut exps = Vec::new();
        let mut derivs = Vec::new();
        let mut types = Vec::new();
        let mut methods = 0;
        for (label, value) in fields {
            let method = matches!(value, Core::Meth(_));
            methods += usize::from(method);
            let (ve, vd, vt) = self.go(d, value, None)?;
            exps.push(Field {
                label: *label as Label,
                value: ve,
                method,
            });
            derivs.push(vd);
            types.push(vt);
        }
        let row = fields
            .iter()
            .zip(types)
            .rev()
            .fold(CRow::Empty, |rest, ((l, _), t)| {
                CRow::ext(*l as Label, t, rest)
            });
        let deriv = if methods == 0 {
            Deriv::Record(derivs)
        } else {
            Deriv::Obj {
                rt: CRow::Empty,
                fuel: vec![0; methods],
                fields: derivs,
            }
        };
        Ok((Exp::Rec(exps), deriv, CTyp::record(row)))
    }

    fn spread(&mut self, d: &Denv, base: &Core, label: Label, value: &Core) -> R<Out> {
        let (be, bd, bt) = self.go(d, base, None)?;
        let CTyp::Record(row) = &bt else {
            return internal("a spread of a non-record");
        };
        if rlacks_d(d, label, row) {
            let (ve, vd, vt) = self.go(d, value, None)?;
            let t = CTyp::record(CRow::ext(label, vt, (**row).clone()));
            return Ok((
                Exp::Spread(bx(be), label, bx(ve)),
                Deriv::SpreadL(bx(bd), bx(vd)),
                t,
            ));
        }
        let Some((pres, field, rest)) = split_label(row, label) else {
            return internal("a spread of a record that may or may not have the field");
        };
        let target = CTyp::record(CRow::maybe(
            label,
            pres.unwrap_or(CTyp::Unit),
            field.clone(),
            rest.clone(),
        ));
        let (_, bd, _) = Self::fit((Exp::Unit, bd, bt), Some(&target));
        let (ve, vd, _) = self.go(d, value, Some(&field))?;
        Ok((
            Exp::Spread(bx(be), label, bx(ve)),
            Deriv::Spread(bx(bd), bx(vd)),
            CTyp::record(CRow::ext(label, field, rest)),
        ))
    }

    fn let_(
        &mut self,
        d: &Denv,
        symbol: Option<Symbol>,
        v: &Core,
        b: &Core,
        want: Option<&CTyp>,
    ) -> R<Out> {
        let x = self.fresh();
        let t1 = match (symbol, is_value(v)) {
            (Some(_), true) => self.own_type(v, None)?,
            _ => None,
        };
        let (ve, vd, vt, generalized) = match (symbol, t1) {
            (Some(symbol), Some(t1)) => {
                let mut free = BTreeSet::new();
                cx::ftv_typ(&t1, &mut free);
                cx::frv_typ(&t1, &mut free);
                let kept: BTreeSet<Atom> = self
                    .typed
                    .schemes
                    .get(&symbol)
                    .map(|s| s.vars.iter().copied().collect())
                    .unwrap_or_default();
                let mut pinned: BTreeSet<Atom> = free.difference(&kept).copied().collect();
                let (mut vt, mut vr) = self.quantify(&t1, Some(&pin_type(&t1, &pinned)));
                if !is_open(v) {
                    let literal: Vec<Atom> = vt
                        .iter()
                        .filter(|a| sort_of(self.typed.var_kinds.get(a)) == Sort::Literal)
                        .copied()
                        .collect();
                    if !literal.is_empty() {
                        pinned.extend(literal);
                        (vt, vr) = self.quantify(&t1, Some(&pin_type(&t1, &pinned)));
                    }
                }
                let tm = pin_type(&t1, &pinned);
                let (ks, rks) = self.kinds(&vt, &vr);
                let inner = gen_env(d, &vt, &vr, &ks, &rks);
                let (ve, vd, _) = self.go(&inner, v, Some(&t1))?;
                let scheme = CScheme {
                    tq: vt,
                    rq: vr,
                    body: t1.clone(),
                    sk: ks.clone(),
                    rk: rks.clone(),
                };
                (ve, vd, t1.clone(), Some((scheme, tm, ks, rks)))
            }
            _ => {
                let (ve, vd, vt) = self.go(d, v, None)?;
                (ve, vd, vt, None)
            }
        };
        let scheme = match &generalized {
            Some((scheme, ..)) => scheme.clone(),
            None => CScheme::mono(vt.clone()),
        };
        self.enter(scheme);
        let body = self.go(d, b, want);
        self.leave();
        let (be, bd, bt) = body?;
        let deriv = match generalized {
            Some((_, tm, ks, rks)) => Deriv::Let {
                t1: vt,
                tm,
                ks,
                rks,
                x,
                value: bx(vd),
                body: bx(bd),
            },
            None => Deriv::LetMono {
                x,
                value: bx(vd),
                body: bx(bd),
            },
        };
        Ok((Exp::Let(bx(ve), bx(be)), deriv, bt))
    }

    fn letrec(
        &mut self,
        d: &Denv,
        fields: &[(usize, Core)],
        body: &Core,
        want: Option<&CTyp>,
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
        let row = fields
            .iter()
            .zip(&field_types)
            .rev()
            .fold(CRow::Empty, |rest, ((l, _), t)| {
                CRow::ext(*l as Label, t.clone(), rest)
            });
        let group = CTyp::record(row.clone());
        let (vt, vr) = self.quantify(&group, None);
        let (ks, rks) = self.kinds(&vt, &vr);
        let inner = gen_env(d, &vt, &vr, &ks, &rks);
        self.enter(CScheme::mono(group.clone()));
        let mut exps = Vec::new();
        let mut derivs = Vec::new();
        let mut failed = None;
        for ((label, value), t) in fields.iter().zip(&field_types) {
            match self.go(&inner, value, Some(t)) {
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
        self.enter(CScheme {
            tq: vt,
            rq: vr,
            body: group,
            sk: ks.clone(),
            rk: rks.clone(),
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

    /// A trap, which has every type: `letrec f = program(x) do f(x) done in f()`.
    fn diverge(&mut self, want: Option<&CTyp>) -> R<Out> {
        let Some(t) = want else {
            return internal("a trap has no type");
        };
        let (p, q, x) = (self.fresh(), self.fresh(), self.fresh());
        let label = self.label("@trap");
        let row = CRow::ext(label, CTyp::arrow(CTyp::Unit, t.clone()), CRow::Empty);
        let group = CTyp::record(row.clone());
        let (vt, vr) = self.quantify(&group, None);
        self.quantified.extend(&vt);
        self.quantified.extend(&vr);
        let _ = (vt, vr);
        let call = |depth| Exp::Proj(bx(Exp::Bvar(depth)), label);
        let exp = Exp::Letrec(
            vec![Field {
                label,
                value: Exp::Abs(bx(Exp::App(bx(call(1)), bx(Exp::Bvar(0))))),
                method: false,
            }],
            bx(Exp::App(bx(call(0)), bx(Exp::Unit))),
        );
        let var = || Deriv::Var {
            cs: vec![],
            cr: vec![],
        };
        let deriv = Deriv::Letrec {
            row,
            ks: vec![],
            rks: vec![],
            p,
            q,
            fields: vec![Deriv::Abs {
                x,
                t1: CTyp::Unit,
                body: bx(Deriv::App(bx(Deriv::Proj(bx(var()))), bx(var()))),
            }],
            body: bx(Deriv::App(bx(Deriv::Proj(bx(var()))), bx(Deriv::Unit))),
        };
        Ok((exp, deriv, t.clone()))
    }

    fn group_of(&self, decl: &GroupDecl) -> cx::Group {
        Arc::new(group_decl_of(decl))
    }

    fn con(
        &mut self,
        d: &Denv,
        decl: &GroupDecl,
        tag: usize,
        slots: &[Core],
        want: Option<&CTyp>,
    ) -> R<Out> {
        if let Some(mu @ CTyp::Mu(body)) = want {
            let Some(unrolled) = open_typ(0, mu, body) else {
                return internal("a recursive type is nested too deeply");
            };
            let (e, dv, _) = self.con(d, decl, tag, slots, Some(&unrolled))?;
            let deriv = Deriv::Fold {
                body: (**body).clone(),
                inner: bx(dv),
            };
            return Ok((Exp::Fold(bx(e)), deriv, mu.clone()));
        }
        let w = self.group_of(decl);
        let ts = match want {
            Some(CTyp::Grp(w2, spine)) if *w2 == w => unspine(spine),
            _ => return internal("a tag is not at its group's type"),
        };
        let (pe, pd) = if slots.is_empty() {
            (Exp::Unit, Deriv::Unit)
        } else {
            let mut fields = Vec::new();
            let mut derivs = Vec::new();
            for (i, slot) in slots.iter().enumerate() {
                let code = decl.1[tag][i] as u32;
                let t = slot_ty(&w, &ts, code);
                let (se, sd, _) = self.go(d, slot, Some(&t))?;
                fields.push(Field {
                    label: i as Label,
                    value: se,
                    method: false,
                });
                derivs.push(sd);
            }
            (Exp::Rec(fields), Deriv::Record(derivs))
        };
        let t = CTyp::grp(&w, cx::spine(&ts));
        Ok((
            Exp::Con(w, tag as u32, bx(pe)),
            Deriv::Con { ts, inner: bx(pd) },
            t,
        ))
    }

    fn match_(
        &mut self,
        d: &Denv,
        decl: &GroupDecl,
        scrutinee: &Core,
        arms: &[(usize, Core)],
        otherwise: Option<&Core>,
        want: Option<&CTyp>,
    ) -> R<Out> {
        let w = self.group_of(decl);
        let (mut se, mut sd, mut st) = self.go(d, scrutinee, None)?;
        if let CTyp::Mu(body) = &st {
            let Some(unrolled) = open_typ(0, &st, body) else {
                return internal("a recursive type is nested too deeply");
            };
            sd = Deriv::Unfold {
                body: (**body).clone(),
                inner: bx(sd),
            };
            se = Exp::Unfold(bx(se));
            st = unrolled;
        }
        let ts = match &st {
            CTyp::Grp(w2, spine) if *w2 == w => unspine(spine),
            _ => return internal("a scrutinee is not at its group's type"),
        };
        let Some(result) = want else {
            return internal("a match has no type");
        };
        let mut cases = Vec::new();
        let mut derivs = Vec::new();
        for (tag, body) in arms {
            let x = self.fresh();
            self.enter(CScheme::mono(tag_payload(&w, &ts, *tag as u32)));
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
                result: result.clone(),
                scrutinee: bx(sd),
                arms: derivs,
                default: default_deriv,
            },
            result.clone(),
        ))
    }
}

/// A type that mentions each of `pinned`, so a `let` that keeps those variables monomorphic can
/// name them: a record with a field of each type variable and, for a row variable, a record
/// open on it.
fn pin_type(t: &CTyp, pinned: &BTreeSet<Atom>) -> CTyp {
    let (mut tvs, mut rvs) = (BTreeSet::new(), BTreeSet::new());
    cx::ftv_typ(t, &mut tvs);
    cx::frv_typ(t, &mut rvs);
    let mut fields: Vec<CTyp> = Vec::new();
    for a in tvs.iter().filter(|a| pinned.contains(a)) {
        fields.push(CTyp::Var(*a));
    }
    for r in rvs.iter().filter(|r| pinned.contains(r)) {
        fields.push(CTyp::record(CRow::Var(*r)));
    }
    let row = fields
        .into_iter()
        .enumerate()
        .rev()
        .fold(CRow::Empty, |rest, (i, f)| CRow::ext(i as Label, f, rest));
    CTyp::record(row)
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

fn run(
    checked: &Checked,
    core: &Core,
    reader: &Reader,
    ground: Option<BTreeSet<Atom>>,
) -> R<(Cert, BTreeSet<Atom>, bool)> {
    let typed = &checked.typed;
    let mut ex = Exporter {
        typed,
        labels: reader.labels.clone(),
        label_ids: reader
            .labels
            .iter()
            .enumerate()
            .map(|(at, l)| (l.clone(), at))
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
        quantified: BTreeSet::new(),
        ground,
        saw_mu: false,
    };
    let mut host = Vec::new();
    for (params, ret) in &reader.host_sigs {
        let mut t = ex.boundary_typ(ret);
        if params.is_empty() {
            t = CTyp::arrow(CTyp::Unit, t);
        }
        for p in params.iter().rev() {
            t = CTyp::arrow(ex.boundary_typ(p), t);
        }
        let atom = ex.fresh();
        ex.hosts.push((atom, t.clone()));
        host.push((atom, t));
    }
    let built = ex
        .typ(&typed.root_ty)
        .and_then(|ty| Ok((ex.go(&Denv::default(), core, Some(&ty))?, ty)));
    match built {
        Ok(((exp, deriv, _), ty)) => Ok((
            Cert {
                host,
                exp,
                ty,
                deriv,
            },
            ex.quantified,
            ex.saw_mu,
        )),
        Err(Failure::Internal(why)) if ex.saw_mu => Err(Failure::Recursive(why)),
        Err(e) => Err(e),
    }
}

/// The certificate of an accepted program: the term, its type, and the derivation, and whether
/// the checker's types included a recursive type the certificate had to write as a `mu`.
pub fn export(checked: &Checked) -> R<(Cert, bool)> {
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
    let method_gap = |e| match e {
        Failure::Internal(_) if reader.has_method => {
            Failure::Gap("a method, whose receiver's type is recursive")
        }
        e => e,
    };
    let (_, quantified, _) = run(checked, &core, &reader, None).map_err(method_gap)?;
    let (cert, _, mu) = run(checked, &core, &reader, Some(quantified)).map_err(method_gap)?;
    Ok((cert, mu))
}

#[cfg(not(target_arch = "wasm32"))]
const STACK: usize = 1 << 29;

/// Exports the certificate of `checked` and verifies it, on a thread with a stack deep enough
/// for a long chain of bindings.
pub fn certify(checked: &Checked) -> Result<(), Failure> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(STACK)
                .spawn_scoped(scope, || certify_here(checked))
                .map_err(|e| Failure::Internal(e.to_string()))?
                .join()
                .unwrap_or_else(|_| internal("the exporter panicked"))
        })
    }
    #[cfg(target_arch = "wasm32")]
    certify_here(checked)
}

fn certify_here(checked: &Checked) -> Result<(), Failure> {
    let (cert, mu) = export(checked)?;
    match check(&cert) {
        Ok(()) => Ok(()),
        Err(e) if mu => Err(Failure::Recursive(e.to_string())),
        Err(e) => Err(Failure::Verify(e)),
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
