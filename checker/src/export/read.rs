//! The reader: lowered HIR to a core term, or a statement that it is outside the fragment.

use super::binders::{Binder, Binders};
use super::sexp::{Core, GroupDecl, Meta, boundary_sexp};
use super::slots::{group_slots, tags_before_tail};
use crate::groups::components;
use crate::hir::walk::for_each_node;
use crate::hir::{
    BinOp, Boundary, Builtin, Expr, ExprId, ExprKind, MatchArm, PatternPayload, Symbol,
};
use crate::lower::payload::index_of;
use crate::ty::{Group, Ty, TypeVar, Wrapper};
use goat_cert::{Mix, MixMap};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::hash::BuildHasherDefault;
use std::sync::Arc;

/// Reads lowered HIR as a core term, or says it is outside the fragment.
pub struct Reader<'a> {
    pub labels: Vec<String>,
    label_ids: HashMap<String, usize>,
    scope: Binders,
    /// Cleared when a function or call has more than one parameter or argument,
    /// and, in a rejected program, when one has none: the reader cannot tell a
    /// call that matches the arity from one the checker refuses for it.
    pub unary: bool,
    /// The checker's node types when it accepted the program; a rejected
    /// program has none, so it is read without coercions.
    types: Option<&'a HashMap<ExprId, Ty>>,
    /// How many comparison operands the reader is inside.
    in_comparison: usize,
    /// The types that say whether each `?` of a tree not yet rewritten takes a result.
    marks: Option<&'a HashMap<ExprId, Ty>>,
    /// The symbols of function parameters. A `let` of one (a record pattern
    /// binds its source so) holds no numeral the calculus could generalize.
    /// Why the reader stopped, when the cause is the shape of the program and
    /// not a node the calculus lacks.
    pub empty_rest: bool,
    /// The tag groups read so far; a group's position is its name.
    pub groups: Vec<Arc<Group>>,
    /// For a certificate, the one group of every tag the host provides (a `Tag` or a match arm
    /// with no declared group), at position 0 of `groups`.
    pub(super) host_group: Option<Arc<Group>>,
    /// The type of each foreign function read so far, as the driver writes it:
    /// the context the program is typed in.
    pub hosts: Vec<String>,
    /// Whether the term is read for a certificate, which also takes the constructs the
    /// differential leaves out: `trap`, the write builtins and foreign types.
    certify: bool,
    /// The type of each host name, for a certificate.
    pub host_sigs: Vec<HostSig>,
    /// The node the reader stopped at, when it was one the calculus has no rule for.
    pub stuck: Option<&'static str>,
    /// The labels of each record literal with a method, whose receiver's type is recursive.
    pub(super) objects: Vec<Vec<String>>,
}

/// The type of a host name in a certificate: a function over the boundary types, or one of the
/// built-ins that make channels and tasks, each polymorphic in the message type (ADR 0048).
#[derive(Clone, Debug, PartialEq)]
pub enum HostSig {
    Foreign(Vec<Boundary>, Boundary),
    Task(Builtin),
}

type MixSet<T> = HashSet<T, BuildHasherDefault<Mix>>;

/// One step of a block once its groups are placed: a value binding, by its
/// position in the block, or a group, by its position among the block's groups.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Unit {
    Value(usize),
    Group(usize),
}

/// A unit of a block as read, without what it scopes over.
enum ReadUnit {
    Value(Symbol, Core),
    Group(Vec<(usize, Core)>),
}

/// The units placed so far, and the groups that wait for one still to come.
struct Placing {
    units: Vec<Unit>,
    placed: MixSet<Unit>,
    /// The groups that need each unit not yet placed, once per need.
    waiters: MixMap<Unit, Vec<usize>>,
    /// How many needs of each group are not yet placed.
    waiting: Vec<usize>,
    /// The groups with none, the first of which is placed next.
    ready: BTreeSet<usize>,
}

impl Placing {
    fn new(group_needs: Vec<Vec<Unit>>) -> Self {
        let mut waiters: MixMap<Unit, Vec<usize>> = MixMap::default();
        let mut waiting = Vec::with_capacity(group_needs.len());
        for (g, needs) in group_needs.into_iter().enumerate() {
            waiting.push(needs.len());
            for need in needs {
                waiters.entry(need).or_default().push(g);
            }
        }
        let ready = (0..waiting.len()).filter(|&g| waiting[g] == 0).collect();
        Placing {
            units: Vec::new(),
            placed: MixSet::default(),
            waiters,
            waiting,
            ready,
        }
    }

    fn place(&mut self, unit: Unit) {
        self.units.push(unit);
        self.placed.insert(unit);
        for g in self.waiters.remove(&unit).unwrap_or_default() {
            self.waiting[g] -= 1;
            if self.waiting[g] == 0 {
                self.ready.insert(g);
            }
        }
    }

    fn place_ready_groups(&mut self) {
        while let Some(g) = self.ready.pop_first() {
            self.place(Unit::Group(g));
        }
    }
}

/// Named labels are numbered from here, past every slot index: a spread of a whole payload
/// (`{...p, x: 1}`) is a record that holds both kinds.
const FIRST_NAMED_LABEL: usize = 1 << 31;

/// A certificate's number for the label `name`: its index for a payload's slot, which is how
/// `tag_payload` numbers it, and otherwise the `rank`th named label.
pub(super) fn label_number(name: &str, rank: usize) -> usize {
    index_of(name).unwrap_or(FIRST_NAMED_LABEL + rank)
}

impl<'a> Reader<'a> {
    pub fn new(types: Option<&'a HashMap<ExprId, Ty>>, certify: bool) -> Self {
        Reader {
            labels: Vec::new(),
            label_ids: HashMap::new(),
            scope: Binders::default(),
            unary: true,
            types,
            in_comparison: 0,
            marks: None,
            empty_rest: false,
            groups: Vec::new(),
            host_group: None,
            hosts: Vec::new(),
            certify,
            host_sigs: Vec::new(),
            stuck: None,
            objects: Vec::new(),
        }
    }
}

impl<'a> Reader<'a> {
    /// Reads each `?` as a marked node, its kind taken from `types`.
    pub fn marking(&mut self, types: Option<&'a HashMap<ExprId, Ty>>) {
        self.marks = types;
    }

    pub(super) fn has_method(&self) -> bool {
        !self.objects.is_empty()
    }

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
    /// agrees between the two. A certificate numbers them by `label_number`.
    pub fn number_labels_by_name(&mut self, core: &mut Core) {
        let mut sorted = self.labels.clone();
        sorted.sort();
        let rank: Vec<usize> = self
            .labels
            .iter()
            .map(|l| {
                let at = sorted.binary_search(l).unwrap_or_else(|at| at);
                if self.certify {
                    label_number(l, at)
                } else {
                    at
                }
            })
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
    /// coercion. A certificate takes an operand of any type: its verifier judges
    /// the signature.
    fn operand_ty(&self, expr: &Expr, other: &Expr, same_type: bool) -> Option<Ty> {
        match self.node_ty(expr)? {
            ty @ (Ty::Int | Ty::Float | Ty::Str | Ty::Bool) => Some(ty.clone()),
            ty if self.certify => Some(ty.clone()),
            ty @ (Ty::Unit | Ty::Record(_)) if same_type && self.node_ty(other) == Some(ty) => {
                Some(ty.clone())
            }
            _ => None,
        }
    }

    /// A chain of `let`s and its result. A `program` binding that mentions
    /// itself, or calls in a cycle with another, is a `letrec`; the others
    /// are `let`s, unless one is used before its binding, when each function
    /// is a `letrec`. A group is placed after the last binding its members
    /// mention, which is where elaboration hoists it past value bindings that
    /// split it.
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
        // With no function there is no group to place. A value that names a later binding
        // finds it out of scope as it is read.
        if members.is_empty() {
            let units: Vec<Unit> = (0..bindings.len()).map(Unit::Value).collect();
            return self.chain(&bindings, &[], &units, tail);
        }
        let used: Vec<Vec<Symbol>> = bindings
            .iter()
            .map(|&(.., value)| {
                let mut used = Vec::new();
                for_each_node(value, &mut |e| {
                    if let ExprKind::Var { symbol, .. } = &e.kind {
                        used.push(*symbol);
                    }
                });
                used.sort_unstable();
                used.dedup();
                used
            })
            .collect();
        let symbols: Vec<Symbol> = members.iter().map(|&i| bindings[i].0).collect();
        let member_of: MixMap<Symbol, usize> =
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
        let every: Vec<Vec<usize>> = components(&mentions)
            .into_iter()
            .map(|group| group.into_iter().map(|m| members[m]).collect())
            .collect();
        let recursive: Vec<Vec<usize>> = every
            .iter()
            .filter(|group| {
                group.len() > 1 || used[group[0]].binary_search(&bindings[group[0]].0).is_ok()
            })
            .cloned()
            .collect();
        if let Some(units) = self.place_groups(&bindings, &used, &recursive) {
            return self.chain(&bindings, &recursive, &units, tail);
        }
        // A function used before its binding is a group of one, which is placed as early
        // as its own mentions allow.
        let units = self.place_groups(&bindings, &used, &every)?;
        self.chain(&bindings, &every, &units, tail)
    }

    /// The order of a block's bindings and groups: the value bindings in
    /// source order, each group directly after the last binding or group its
    /// members mention. `None` when a binding needs a group whose own
    /// dependencies come later, which the checker rejects.
    fn place_groups(
        &mut self,
        bindings: &[(Symbol, &str, &Expr)],
        used: &[Vec<Symbol>],
        groups: &[Vec<usize>],
    ) -> Option<Vec<Unit>> {
        let position: MixMap<Symbol, usize> = bindings
            .iter()
            .enumerate()
            .rev()
            .map(|(at, b)| (b.0, at))
            .collect();
        let mut group_of = vec![None; bindings.len()];
        for (g, members) in groups.iter().enumerate() {
            for &at in members {
                group_of[at] = Some(g);
            }
        }
        let owner = |symbol: &Symbol| {
            let at = *position.get(symbol)?;
            Some(group_of[at].map_or(Unit::Value(at), Unit::Group))
        };
        let needs = |at: usize| used[at].iter().filter_map(&owner).collect::<Vec<_>>();
        let group_needs = groups
            .iter()
            .enumerate()
            .map(|(g, members)| {
                let mut needed: Vec<Unit> = members.iter().flat_map(|&at| needs(at)).collect();
                needed.retain(|u| *u != Unit::Group(g));
                needed
            })
            .collect();
        let mut placing = Placing::new(group_needs);
        placing.place_ready_groups();
        for i in (0..bindings.len()).filter(|&i| group_of[i].is_none()) {
            if !needs(i).iter().all(|u| placing.placed.contains(u)) {
                return None;
            }
            placing.place(Unit::Value(i));
            placing.place_ready_groups();
        }
        let grouped = group_of.iter().flatten().count();
        if placing.units.len() != groups.len() + bindings.len() - grouped {
            return None;
        }
        Some(placing.units)
    }

    /// The term of a block's units, each scoping over the ones after it. A block is as long as
    /// the program, so the units are read in turn and wrapped from the last one back.
    fn chain(
        &mut self,
        bindings: &[(Symbol, &str, &Expr)],
        groups: &[Vec<usize>],
        units: &[Unit],
        tail: Option<&Expr>,
    ) -> Option<Core> {
        let mark = self.scope.len();
        let body = self.chain_in_scope(bindings, groups, units, tail);
        self.scope.truncate(mark);
        body
    }

    /// [`Reader::chain`], leaving its binders in scope.
    fn chain_in_scope(
        &mut self,
        bindings: &[(Symbol, &str, &Expr)],
        groups: &[Vec<usize>],
        units: &[Unit],
        tail: Option<&Expr>,
    ) -> Option<Core> {
        let mut read = Vec::with_capacity(units.len());
        for unit in units {
            read.push(match *unit {
                Unit::Value(at) => {
                    let (symbol, _, value) = bindings[at];
                    let mut value = self.read(value)?;
                    if self.certify {
                        value = expand_members(value);
                    }
                    self.scope.push(Binder::Bound(symbol));
                    ReadUnit::Value(symbol, value)
                }
                Unit::Group(g) => {
                    let group = &groups[g];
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
                    ReadUnit::Group(fields?)
                }
            });
        }
        let body = match tail {
            Some(tail) => self.read(tail),
            None => self.scope.var(bindings.last()?.0),
        }?;
        Some(read.into_iter().rev().fold(body, |body, unit| match unit {
            ReadUnit::Value(symbol, value) => {
                let meta = Meta {
                    symbol: Some(symbol),
                    ..Meta::default()
                };
                let bound = Core::Let(Box::new(value), Box::new(body));
                Core::Node(meta, Box::new(bound))
            }
            ReadUnit::Group(fields) => Core::Letrec(fields, Box::new(body)),
        }))
    }

    /// `group` as the calculus declares it: numbered by first use, so two
    /// groups of one shape stay two.
    pub fn group_decl(&mut self, group: &Arc<Group>) -> Option<GroupDecl> {
        let Some(slots) = group_slots(group, self.certify) else {
            self.stuck.get_or_insert("a tag payload with no slot");
            return None;
        };
        let name = match self.groups.iter().position(|g| g.tags == group.tags) {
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
    fn tag(
        &mut self,
        expr: &Expr,
        name: &str,
        payload: Option<&Expr>,
        group: &Arc<Group>,
    ) -> Option<Core> {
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
                _ if self.certify => return self.tag_of_whole(decl, tag, record),
                _ => return None,
            },
            _ => return None,
        };
        let instance = self.float_slots(expr, name, values.len());
        let mut read = Vec::new();
        for (i, (value, code)) in values.into_iter().zip(&slots[tag]).enumerate() {
            let mut core = self.read(value)?;
            let float = *code == 2 || instance.contains(&i);
            if float && self.node_ty(value) == Some(&Ty::Int) {
                core = Core::ToFloat(Box::new(core));
            }
            read.push(core);
        }
        Some(Core::Con(decl, tag, read))
    }

    /// The slots of the tag `name` that are `Float` at this use. The backend widens an `Int`
    /// into one of several slots by that instance, not only by the declared type.
    fn float_slots(&self, expr: &Expr, name: &str, count: usize) -> HashSet<usize> {
        let row = match self.node_ty(expr) {
            Some(Ty::Variant(row)) => Some(row),
            Some(Ty::Rec(_, body)) => match &**body {
                Ty::Variant(row) => Some(row),
                _ => None,
            },
            _ => None,
        };
        let payload = row
            .into_iter()
            .flat_map(|row| tags_before_tail(row))
            .find_map(|(tag, payload)| (tag == name).then_some(payload));
        match payload {
            Some(Ty::Float) if count == 1 => HashSet::from([0]),
            Some(Ty::Record(slots)) if count > 1 => tags_before_tail(slots)
                .into_iter()
                .filter(|(_, ty)| **ty == Ty::Float)
                .filter_map(|(label, _)| index_of(label))
                .collect(),
            _ => HashSet::new(),
        }
    }

    /// `Tag(p)` for a tag of several slots, as `p`'s slots read off one binding of it.
    fn tag_of_whole(&mut self, decl: GroupDecl, tag: usize, payload: &Expr) -> Option<Core> {
        let payload = self.read(payload)?;
        let slots = (0..decl.1[tag].len())
            .map(|i| Core::Slot(Box::new(Core::Var(0)), i))
            .collect();
        Some(Core::Let(
            Box::new(payload),
            Box::new(Core::Con(decl, tag, slots)),
        ))
    }

    /// What lowering's `Trap` is to the calculus: `letrec f = program(x) do f(x) done in f()`,
    /// a term of every type that never returns, as the checker types a trap. A computed
    /// message is the argument instead, with `f` applied outside the group so it is checked.
    fn diverge(&mut self, message: Option<Core>) -> Core {
        let label = self.label("@trap");
        let call = |depth| Core::Proj(Box::new(Core::Var(depth)), label);
        let step = Core::App(Box::new(call(1)), Box::new(Core::Var(0)));
        let functions = vec![(label, Core::Abs(Box::new(step)))];
        let meta = Meta {
            diverge: true,
            ..Meta::default()
        };
        let trap = match message {
            Some(message) => {
                let function = Core::Letrec(functions, Box::new(call(0)));
                Core::App(Box::new(function), Box::new(message))
            }
            None => {
                let called = Core::App(Box::new(call(0)), Box::new(Core::Unit));
                Core::Letrec(functions, Box::new(called))
            }
        };
        Core::Node(meta, Box::new(trap))
    }

    /// Each arm binds the payload as one variable and each name as a `let` of
    /// its slot, in the arm's body; the `else` binds nothing.
    fn match_arms(
        &mut self,
        expr: &Expr,
        scrutinee: &Expr,
        arms: &[MatchArm],
        else_branch: Option<&Expr>,
    ) -> Option<Core> {
        let group = match &arms.first()?.pattern.group {
            Some(group) => group.clone(),
            None => self.host_group.clone()?,
        };
        let group = &group;
        let result = self.node_ty(expr) == Some(&Ty::Float);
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
            let arity = slots[tag].len();
            // Several names against one declared slot take apart the record that slot holds.
            let nested = self.certify && arity == 1 && binders.len() > 1;
            if binders.len() > arity && !nested {
                return None;
            }
            let whole = matches!(arm.pattern.payload, PatternPayload::Whole(_)) && arity > 1;
            let mark = self.scope.len();
            self.scope.push(Binder::Bound(Symbol::MAX));
            self.scope
                .extend(binders.iter().map(|p| Binder::Bound(p.symbol)));
            let body = self.branch(&arm.body, result);
            self.scope.truncate(mark);
            let body = (0..binders.len()).rev().fold(body?, |body, i| {
                let mut value = Core::Var(i);
                if nested {
                    value = Core::Slot(Box::new(value), 0);
                }
                if !whole {
                    value = Core::Slot(Box::new(value), i);
                }
                Core::Let(Box::new(value), Box::new(body))
            });
            read.push((tag, body));
        }
        let otherwise = match else_branch {
            Some(Expr {
                kind: ExprKind::Trap(_),
                ..
            }) => Some(Box::new(self.diverge(None))),
            Some(body) => Some(Box::new(self.branch(body, result)?)),
            None if self
                .host_group
                .as_ref()
                .is_some_and(|h| Arc::ptr_eq(h, group))
                && (0..group.tags.len()).any(|t| !read.iter().any(|(at, _)| *at == t)) =>
            {
                Some(Box::new(self.diverge(None)))
            }
            None => None,
        };
        Some(Core::Match(decl, Box::new(scrutinee), read, otherwise))
    }

    /// One branch of an `if` or `match`: lowering widens an `Int` branch of a `Float` result.
    fn branch(&mut self, branch: &Expr, result_is_float: bool) -> Option<Core> {
        let value = self.read(branch)?;
        Some(
            if result_is_float && self.node_ty(branch) == Some(&Ty::Int) {
                Core::ToFloat(Box::new(value))
            } else {
                value
            },
        )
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
                ExprKind::Trap(_) | ExprKind::TrapText(_) => "trap",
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
                ExprKind::Try(_) => "a `?` that was not rewritten",
            });
        }
        Some(Core::Node(meta, Box::new(kind?)))
    }

    fn read_kind(&mut self, expr: &Expr) -> Option<Core> {
        match &expr.kind {
            ExprKind::Try(operand) => {
                let Ty::Variant(row) = self.marks?.get(&operand.id)?.unfold_head() else {
                    return None;
                };
                let result = Wrapper::of(&row)? == Wrapper::Result;
                Some(Core::Try(result, Box::new(self.read(operand)?)))
            }
            ExprKind::Int(n) => {
                // The differential's fragment stops at 2^30; a certificate holds any numeral.
                let num = Some(*n)
                    .filter(|n| self.certify || n.unsigned_abs() < 1 << 30)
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
                Some(Core::If(
                    Box::new(self.read(cond)?),
                    Box::new(self.branch(then_branch, result)?),
                    Box::new(self.branch(else_branch, result)?),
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
                    if generic && self.certify && *op == BinOp::Div {
                        // The open operand is written `Float`, so a whole one beside it widens.
                        if self.node_ty(lhs) == Some(&Ty::Int) {
                            a = to_float(a);
                        }
                        if self.node_ty(rhs) == Some(&Ty::Int) {
                            b = to_float(b);
                        }
                    }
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
            ExprKind::Var { symbol, .. } => self.scope.var(*symbol),
            ExprKind::Foreign { params, ret, .. } if self.certify => {
                self.host_sigs
                    .push(HostSig::Foreign(params.clone(), ret.clone()));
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
                self.host_sigs.push(HostSig::Foreign(params, ret));
                Some(Core::Host(self.host_sigs.len() - 1))
            }
            ExprKind::Builtin(
                task @ (Builtin::Channel | Builtin::BoundedChannel | Builtin::Spawn),
            ) if self.certify => {
                self.host_sigs.push(HostSig::Task(*task));
                Some(Core::Host(self.host_sigs.len() - 1))
            }
            ExprKind::Trap(_) if self.certify => Some(self.diverge(None)),
            ExprKind::TrapText(message) if self.certify => {
                let message = self.read(message)?;
                Some(self.diverge(Some(message)))
            }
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
                    out.push((
                        label,
                        if is_method(value) {
                            Core::Meth(Box::new(body))
                        } else {
                            body
                        },
                    ));
                }
                if fields.iter().any(|(_, value)| is_method(value)) {
                    self.objects.push(seen);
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
                        let field = self.read(value)?;
                        Some(Core::Spread(Box::new(base), label, Box::new(field)))
                    })
            }
            ExprKind::Tag {
                name,
                payload,
                group: Some(group),
            } => self.tag(expr, name, payload.as_deref(), group),
            ExprKind::Match {
                scrutinee,
                arms,
                else_branch,
            } => self.match_arms(expr, scrutinee, arms, else_branch.as_deref()),
            ExprKind::Restrict { record, labels } => {
                if labels.is_empty() && !self.certify {
                    self.empty_rest = true;
                    return None;
                }
                labels.iter().try_fold(self.read(record)?, |record, label| {
                    Some(Core::Restrict(Box::new(record), self.label(label)))
                })
            }
            ExprKind::Builtin(Builtin::Describe) if self.certify => {
                Some(Core::Abs(Box::new(self.diverge(None))))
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
                self.tag(expr, name, payload.as_deref(), &host)
            }
            _ => None,
        }
    }
}

/// `value`, a `let`'s, with each group member it holds written `program(x) do f(x) done`. A
/// member is read as a projection of its group, which the calculus's `let` does not generalize,
/// and the checker's does, as it does any name. The function written does what `f` does.
fn expand_members(value: Core) -> Core {
    let each = |part: Box<Core>| Box::new(expand_members(*part));
    let all = |parts: Vec<Core>| parts.into_iter().map(expand_members).collect();
    match value {
        Core::Node(meta, inner) => match *inner {
            Core::Proj(group, label) if let Core::Var(depth) = *group => {
                let member = Core::Proj(Box::new(Core::Var(depth + 1)), label);
                let call = Core::App(
                    Box::new(Core::Node(meta, Box::new(member))),
                    Box::new(Core::Var(0)),
                );
                Core::Node(meta, Box::new(Core::Abs(Box::new(call))))
            }
            inner => Core::Node(meta, each(Box::new(inner))),
        },
        Core::Meth(part) => Core::Meth(each(part)),
        Core::ToFloat(part) => Core::ToFloat(each(part)),
        Core::Rec(fields) => Core::Rec(
            fields
                .into_iter()
                .map(|(label, value)| (label, expand_members(value)))
                .collect(),
        ),
        Core::Con(decl, tag, slots) => Core::Con(decl, tag, all(slots)),
        Core::Spread(base, label, value) => Core::Spread(each(base), label, each(value)),
        other => other,
    }
}

/// Whether `expr` is a function whose first parameter is `self`, which is what
/// the checker reads as a method when it is a field of a record literal.
fn is_method(expr: &Expr) -> bool {
    matches!(&expr.kind, ExprKind::Func { params, .. }
        if params.first().is_some_and(|p| p.name == "self"))
}
