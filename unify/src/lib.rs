//! A unifier over an arena of type nodes, written to be read by both Aeneas
//! and Verus: plain structs and enums, index loops, `Copy` ids, no borrows
//! returned from the store, and recursion bounded by an explicit fuel count.
//! Labels arrive already interned as `u32`.
//!
//! The specifications and proofs sit in the same `verus!` block as the code. A normal build
//! erases them; `proofs/verus/run.sh` verifies them (see `proofs/verus/README.md`).
#![forbid(unsafe_code)]
// Errors propagate with explicit matches rather than `?`, and emptiness is `len() == 0`:
// Aeneas models neither `?`, `Option::is_none`, `Result::err`, `Vec::is_empty` nor
// the deref from `&Vec<T>` to `&[T]`.
#![allow(
    clippy::question_mark,
    clippy::len_zero,
    clippy::redundant_pattern_matching,
    clippy::manual_ok_err,
    clippy::ptr_arg
)]

use vstd::prelude::*;

verus! {

#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct NodeId(pub u32);

#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct VarId(pub u32);

#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, PartialOrd, Ord))]
pub struct Label(pub u32);

/// A position in the trail: the number of entries recorded so far.
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct Mark(pub u32);

#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum Base {
    Int,
    Float,
    Bool,
    Str,
}

fn same_base(x: Base, y: Base) -> (r: bool)
    ensures
        r == (x == y),
{
    matches!(
        (x, y),
        (Base::Int, Base::Int)
            | (Base::Float, Base::Float)
            | (Base::Bool, Base::Bool)
            | (Base::Str, Base::Str)
    )
}

/// `Eq` variables may only be bound to types without function arrows.
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum Sort {
    Any,
    Eq,
}

#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum Node {
    Base(Base),
    Fun(NodeId, NodeId),
    Var(VarId),
    Record(NodeId),
    RowEmpty,
    /// Label, field type, presence, rest of the row. A field is certain when
    /// its presence resolves to `PresYes` and uncertain while it is a variable.
    RowCons(Label, NodeId, NodeId, NodeId),
    PresYes,
    PresNo,
}

#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum UnifyError {
    Mismatch { left: NodeId, right: NodeId },
    Occurs { var: VarId, ty: NodeId },
    MissingField { label: Label, row: NodeId },
    NotEq { ty: NodeId },
    OutOfFuel,
}

/// An error plus the trail mark from before the failing call, so a caller can
/// resolve types as they stood then, or roll back the partial bindings.
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct Failure {
    pub error: UnifyError,
    pub mark: Mark,
}

/// One field of a row spine.
#[derive(Clone, Copy)]
struct Field {
    label: Label,
    ty: NodeId,
    pres: NodeId,
}

#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
enum TrailEntry {
    Bound(VarId),
    MadeEq(VarId),
}

pub const DEFAULT_FUEL: u32 = 10_000;

pub struct Store {
    nodes: Vec<Node>,
    binding: Vec<Option<NodeId>>,
    bound_at: Vec<u32>,
    sorts: Vec<Sort>,
    /// A variable's cached resolution: the node its chain of bindings ends at. `rollback`
    /// clears every shortcut, since undoing a binding can cut a chain.
    shortcut: Vec<Option<NodeId>>,
    shortcuts_made: bool,
    trail: Vec<TrailEntry>,
    yes: NodeId,
    no: NodeId,
}

// ---------------------------------------------------------------------------
// Specification: well-formedness of the arena.

impl Store {
    spec fn id_ok(&self, id: NodeId) -> bool {
        id.0 < self.nodes@.len()
    }

    spec fn fields_ok(&self, fields: Seq<Field>) -> bool {
        forall|k: int|
            0 <= k < fields.len() ==> self.id_ok(#[trigger] fields[k].ty) && self.id_ok(
                fields[k].pres,
            )
    }

    pub closed spec fn var_ok(&self, var: VarId) -> bool {
        var.0 < self.binding@.len()
    }

    pub closed spec fn node_ok(&self, node: Node) -> bool {
        match node {
            Node::Base(_) | Node::RowEmpty | Node::PresYes | Node::PresNo => true,
            Node::Fun(a, r) => self.id_ok(a) && self.id_ok(r),
            Node::Var(v) => self.var_ok(v),
            Node::Record(r) => self.id_ok(r),
            Node::RowCons(_, t, p, r) => self.id_ok(t) && self.id_ok(p) && self.id_ok(r),
        }
    }

    spec fn trail_entry_ok(&self, entry: TrailEntry) -> bool {
        match entry {
            TrailEntry::Bound(v) | TrailEntry::MadeEq(v) => self.var_ok(v),
        }
    }

    /// Every id and variable stored in the arena points inside it, the parallel
    /// vectors have one length, no vector outgrows `u32` indexing, and the bindings
    /// agree with the trail (`recorded`, `binds_forward`).
    pub closed spec fn wf(&self) -> bool {
        &&& self.binding@.len() == self.bound_at@.len()
        &&& self.binding@.len() == self.sorts@.len()
        &&& self.nodes@.len() <= u32::MAX
        &&& self.binding@.len() < u32::MAX
        &&& self.trail@.len() <= u32::MAX
        &&& self.nodes@.len() >= 2
        &&& self.yes == NodeId(0u32)
        &&& self.no == NodeId(1u32)
        &&& self.nodes@[0] == Node::PresYes
        &&& self.nodes@[1] == Node::PresNo
        &&& forall|i: int| 0 <= i < self.nodes@.len() ==> self.node_ok(#[trigger] self.nodes@[i])
        &&& forall|i: int| 0 <= i < self.binding@.len() ==> match #[trigger] self.binding@[i] {
            Some(t) => self.id_ok(t),
            None => true,
        }
        &&& forall|i: int| 0 <= i < self.trail@.len() ==> self.trail_entry_ok(#[trigger] self.trail@[i])
        &&& forall|i: int|
            0 <= i < self.binding@.len() && #[trigger] self.binding@[i] is Some ==> self.recorded(i)
        &&& forall|i: int|
            0 <= i < self.binding@.len() ==> match #[trigger] self.binding@[i] {
                Some(t) => self.binds_forward(i, t),
                None => true,
            }
        &&& self.sc_wf()
    }

    /// A shortcut belongs to a bound variable and names a node its chain of bindings reaches.
    /// Until a shortcut is made, none exists.
    spec fn sc_wf(&self) -> bool {
        &&& self.shortcut@.len() == self.binding@.len()
        &&& forall|i: int| 0 <= i < self.shortcut@.len() ==> match #[trigger] self.shortcut@[i] {
            Some(r) => self.id_ok(r) && match self.binding@[i] {
                Some(next) => self.reaches(next, r),
                None => false,
            },
            None => true,
        }
        &&& !self.shortcuts_made ==> forall|i: int|
            0 <= i < self.shortcut@.len() ==> #[trigger] self.shortcut@[i] is None
    }

    /// `s` bindings lead from `x` to `r`.
    spec fn walk(&self, x: NodeId, r: NodeId, s: nat) -> bool
        decreases s,
    {
        if s == 0 {
            x == r
        } else {
            match self.node_at(x) {
                Node::Var(v) => match self.binding_at(v) {
                    Some(next) => self.walk(next, r, (s - 1) as nat),
                    None => false,
                },
                _ => false,
            }
        }
    }

    spec fn reaches(&self, x: NodeId, r: NodeId) -> bool {
        exists|s: nat| self.walk(x, r, s)
    }

    /// A bound variable has its trail entry, at the position `bound_at` names.
    spec fn recorded(&self, i: int) -> bool {
        &&& self.bound_at@[i] < self.trail@.len()
        &&& self.trail@[self.bound_at@[i] as int] == TrailEntry::Bound(VarId(i as u32))
    }

    /// Variable `i`, bound to `t`, was bound before any variable at the end of its chain.
    /// Chains of bound variables therefore never repeat a variable.
    spec fn binds_forward(&self, i: int, t: NodeId) -> bool {
        match self.nodes@[t.0 as int] {
            Node::Var(w) => self.binding@[w.0 as int] is None
                || self.bound_at@[w.0 as int] > self.bound_at@[i],
            _ => true,
        }
    }

    /// A node that resolution cannot move past: not a variable, or an unbound one.
    pub closed spec fn stuck(&self, id: NodeId) -> bool {
        match self.node_at(id) {
            Node::Var(v) => self.binding_at(v) is None,
            _ => true,
        }
    }

    /// What `resolve` returns.
    pub closed spec fn res(&self, id: NodeId) -> NodeId {
        self.resolve_spec(id, Mark(self.trail@.len() as u32), self.binding@.len() + 1)
    }

    /// The two nodes read, `n` levels deep, as `teq` types, or as the same non-type.
    pub closed spec fn teq_at(&self, a: NodeId, b: NodeId, n: nat) -> bool {
        match (self.den(a, n), self.den(b, n)) {
            (Some(x), Some(y)) => teq(x, y),
            (None, None) => true,
            _ => false,
        }
    }

    /// The type `id` stands for, read `n` levels deep, on the base-and-function fragment:
    /// bindings are followed, unbound variables are kept as `Ty::Var`, and `None` means
    /// a record or row, or a type deeper than `n`.
    pub closed spec fn den(&self, id: NodeId, n: nat) -> Option<Ty>
        decreases n,
    {
        if n == 0 {
            None
        } else {
            match self.node_at(self.res(id)) {
                Node::Base(b) => Some(Ty::Base(b)),
                Node::Var(v) => Some(Ty::Var(v.0)),
                Node::Fun(a, r) => match (self.den(a, (n - 1) as nat), self.den(r, (n - 1) as nat)) {
                    (Some(x), Some(y)) => Some(Ty::Fun(Box::new(x), Box::new(y))),
                    _ => None,
                },
                _ => None,
            }
        }
    }

    /// `self` is `older` plus new nodes, new variables, new trail entries and new bindings:
    /// no node changed and no bound variable was rebound.
    pub closed spec fn extends(&self, older: Store) -> bool {
        &&& older.nodes@.len() <= self.nodes@.len()
        &&& forall|i: int| 0 <= i < older.nodes@.len() ==> self.nodes@[i] == older.nodes@[i]
        &&& older.binding@.len() <= self.binding@.len()
        &&& older.trail@.len() <= self.trail@.len()
        &&& forall|i: int|
            0 <= i < older.binding@.len() && older.binding@[i] is Some ==> self.binding@[i]
                == older.binding@[i] && self.bound_at@[i] == older.bound_at@[i]
    }

    pub closed spec fn node_count(&self) -> nat {
        self.nodes@.len()
    }

    pub closed spec fn contains(&self, id: NodeId) -> bool {
        self.id_ok(id)
    }

    pub closed spec fn node_at(&self, id: NodeId) -> Node {
        self.nodes@[id.0 as int]
    }

    pub closed spec fn sort_at(&self, var: VarId) -> Sort {
        self.sorts@[var.0 as int]
    }

    pub closed spec fn binding_at(&self, var: VarId) -> Option<NodeId> {
        self.binding@[var.0 as int]
    }

    pub closed spec fn bound_at_pos(&self, var: VarId) -> int {
        self.bound_at@[var.0 as int] as int
    }

    pub closed spec fn next_var(&self) -> VarId {
        VarId(self.binding@.len() as u32)
    }

    pub closed spec fn yes_id(&self) -> NodeId {
        self.yes
    }

    pub closed spec fn var_count(&self) -> nat {
        self.binding@.len()
    }

    pub closed spec fn trail_len(&self) -> nat {
        self.trail@.len()
    }

    /// `resolve_at` as a recursive function: follow bindings made before `mark`,
    /// taking at most `steps` of them.
    pub closed spec fn resolve_spec(&self, id: NodeId, mark: Mark, steps: nat) -> NodeId
        decreases steps,
    {
        if steps == 0 {
            id
        } else {
            match self.node_at(id) {
                Node::Var(var) => match self.binding_at(var) {
                    Some(next) if self.bound_at_pos(var) < mark.0 as int => {
                        self.resolve_spec(next, mark, (steps - 1) as nat)
                    },
                    _ => id,
                },
                _ => id,
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The calculus on the base-and-function fragment (Rocq: GoatDefs `teq`, `sat`).

#[cfg(verus_keep_ghost)]
pub enum Ty {
    Base(Base),
    Fun(Box<Ty>, Box<Ty>),
    /// An unbound unification variable, named by its index.
    Var(u32),
}

/// Rocq's `teq` restricted to the fragment: the syntax-directed rules
/// (`teq_int`, `teq_float`, `teq_bool`, `teq_string`, `teq_arrow` with one
/// argument). `teq_sym` and `teq_trans` are lemmas below.
pub open spec fn teq(a: Ty, b: Ty) -> bool
    decreases a,
{
    match (a, b) {
        (Ty::Base(x), Ty::Base(y)) => x == y,
        (Ty::Fun(a1, r1), Ty::Fun(a2, r2)) => teq(*a1, *a2) && teq(*r1, *r2),
        (Ty::Var(x), Ty::Var(y)) => x == y,
        _ => false,
    }
}

/// Rocq's `sat D k T` on the fragment: every base type satisfies both sorts,
/// a function only `Any`.
pub open spec fn sat(k: Sort, t: Ty) -> bool {
    match t {
        Ty::Base(_) => true,
        Ty::Fun(_, _) | Ty::Var(_) => k == Sort::Any,
    }
}

pub proof fn lemma_teq_refl(a: Ty)
    ensures
        teq(a, a),
    decreases a,
{
    match a {
        Ty::Base(_) | Ty::Var(_) => {},
        Ty::Fun(a1, r1) => {
            lemma_teq_refl(*a1);
            lemma_teq_refl(*r1);
        },
    }
}

proof fn lemma_teq_refl_option(t: Option<Ty>)
    ensures
        t is Some ==> teq(t.unwrap(), t.unwrap()),
{
    if let Some(x) = t {
        lemma_teq_refl(x);
    }
}

pub proof fn lemma_teq_sym(a: Ty, b: Ty)
    requires
        teq(a, b),
    ensures
        teq(b, a),
    decreases a,
{
    match (a, b) {
        (Ty::Fun(a1, r1), Ty::Fun(a2, r2)) => {
            lemma_teq_sym(*a1, *a2);
            lemma_teq_sym(*r1, *r2);
        },
        _ => {},
    }
}

pub proof fn lemma_teq_trans(a: Ty, b: Ty, c: Ty)
    requires
        teq(a, b),
        teq(b, c),
    ensures
        teq(a, c),
    decreases a,
{
    match (a, b, c) {
        (Ty::Fun(a1, r1), Ty::Fun(a2, r2), Ty::Fun(a3, r3)) => {
            lemma_teq_trans(*a1, *a2, *a3);
            lemma_teq_trans(*r1, *r2, *r3);
        },
        _ => {},
    }
}

pub proof fn lemma_teq_is_structural_equality(a: Ty, b: Ty)
    ensures
        teq(a, b) <==> a == b,
    decreases a,
{
    match (a, b) {
        (Ty::Fun(a1, r1), Ty::Fun(a2, r2)) => {
            lemma_teq_is_structural_equality(*a1, *a2);
            lemma_teq_is_structural_equality(*r1, *r2);
        },
        _ => {},
    }
}

pub proof fn lemma_sat_respects_teq(k: Sort, a: Ty, b: Ty)
    requires
        teq(a, b),
    ensures
        sat(k, a) <==> sat(k, b),
{
}

/// A variable of sort `Eq` accepts no function, so `Eq` is strictly finer than `Any`.
pub proof fn lemma_fun_is_not_eq(a: Ty, r: Ty)
    ensures
        !sat(Sort::Eq, Ty::Fun(Box::new(a), Box::new(r))),
        sat(Sort::Any, Ty::Fun(Box::new(a), Box::new(r))),
{
}

// ---------------------------------------------------------------------------
// Arena operations.

/// Panics unless `len` fits a `u32` id with room to spare. It unwraps an `Option` rather than
/// calling `panic!` because Aeneas models `Option::unwrap` and has no model of `panic_fmt`.
#[verifier::external_body]
fn check_room(len: usize)
    ensures
        len < u32::MAX,
{
    let room = if len < u32::MAX as usize { Some(()) } else { None };
    room.unwrap()
}

spec fn came_from(source: Seq<Field>, f: Field) -> bool {
    exists|j: int| 0 <= j < source.len() && source[j] == f
}

proof fn lemma_came_from_index(source: Seq<Field>, j: int)
    requires
        0 <= j < source.len(),
    ensures
        came_from(source, source[j]),
{
}

/// An insertion sort by label. Every field it returns was in its input.
fn sort_fields(input: Vec<Field>) -> (sorted: Vec<Field>)
    ensures
        sorted@.len() == input@.len(),
        forall|k: int| 0 <= k < sorted@.len() ==> came_from(input@, #[trigger] sorted@[k]),
{
    let ghost orig = input@;
    let mut fields = input;
    proof {
        assert forall|k: int| 0 <= k < fields@.len() implies came_from(orig, #[trigger] fields@[k]) by {
            lemma_came_from_index(orig, k);
        }
    }
    let mut i = 1;
    while i < fields.len()
        invariant
            fields@.len() == orig.len(),
            1 <= i <= fields@.len() || fields@.len() == 0,
            forall|k: int| 0 <= k < fields@.len() ==> came_from(orig, #[trigger] fields@[k]),
        decreases fields@.len() - i,
    {
        let f = fields[i];
        let mut j = i;
        while j > 0 && fields[j - 1].label.0 > f.label.0
            invariant
                fields@.len() == orig.len(),
                0 <= j <= i < fields@.len(),
                came_from(orig, f),
                forall|k: int| 0 <= k < fields@.len() ==> came_from(orig, #[trigger] fields@[k]),
            decreases j,
        {
            fields[j] = fields[j - 1];
            j -= 1;
        }
        fields[j] = f;
        i += 1;
    }
    fields
}

impl Default for Store {
    fn default() -> Self {
        Self::new()
    }
}

impl Store {
    pub fn new() -> (s: Store)
        ensures
            s.wf(),
    {
        Store {
            nodes: vec![Node::PresYes, Node::PresNo],
            binding: Vec::new(),
            bound_at: Vec::new(),
            sorts: Vec::new(),
            shortcut: Vec::new(),
            shortcuts_made: false,
            trail: Vec::new(),
            yes: NodeId(0),
            no: NodeId(1),
        }
    }

    fn push(&mut self, node: Node) -> (id: NodeId)
        requires
            old(self).wf(),
            old(self).node_ok(node),
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
            id.0 == old(self).nodes@.len(),
            final(self).nodes@ == old(self).nodes@.push(node),
            final(self).binding@ == old(self).binding@,
            final(self).sorts@ == old(self).sorts@,
            final(self).bound_at@ == old(self).bound_at@,
            final(self).trail@ == old(self).trail@,
            final(self).yes == old(self).yes,
            final(self).no == old(self).no,
    {
        check_room(self.nodes.len());
        let id = NodeId(self.nodes.len() as u32);
        let ghost s0 = *self;
        self.nodes.push(node);
        proof {
            assert(self.extends(s0));
            s0.lemma_shortcuts_extend(self);
        }
        id
    }

    pub fn node(&self, id: NodeId) -> (n: Node)
        requires
            self.wf(),
            self.contains(id),
        ensures
            n == self.node_at(id),
            self.node_ok(n),
    {
        self.nodes[id.0 as usize]
    }

    pub fn sort(&self, var: VarId) -> (s: Sort)
        requires
            self.wf(),
            self.var_ok(var),
        ensures
            s == self.sort_at(var),
    {
        self.sorts[var.0 as usize]
    }

    pub fn fresh_var(&mut self, sort: Sort) -> (id: NodeId)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
            final(self).contains(id),
            final(self).node_at(id) == Node::Var(old(self).next_var()),
            final(self).binding_at(old(self).next_var()) == None::<NodeId>,
            final(self).sort_at(old(self).next_var()) == sort,
            final(self).node_count() == old(self).node_count() + 1,
            final(self).var_count() == old(self).var_count() + 1,
    {
        check_room(self.binding.len() + 1);
        let ghost s0 = *self;
        let var = VarId(self.binding.len() as u32);
        self.binding.push(None);
        self.bound_at.push(0);
        self.sorts.push(sort);
        self.shortcut.push(None);
        proof {
            assert(self.extends(s0));
            s0.lemma_shortcuts_extend(self);
        }
        self.push(Node::Var(var))
    }

    pub fn base(&mut self, base: Base) -> (id: NodeId)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
            final(self).contains(id),
            final(self).node_at(id) == Node::Base(base),
    {
        self.push(Node::Base(base))
    }

    pub fn fun(&mut self, arg: NodeId, ret: NodeId) -> (id: NodeId)
        requires
            old(self).wf(),
            old(self).contains(arg),
            old(self).contains(ret),
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
            final(self).contains(id),
            final(self).node_at(id) == Node::Fun(arg, ret),
    {
        self.push(Node::Fun(arg, ret))
    }

    pub fn record(&mut self, row: NodeId) -> (id: NodeId)
        requires
            old(self).wf(),
            old(self).contains(row),
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
            final(self).contains(id),
            final(self).node_at(id) == Node::Record(row),
    {
        self.push(Node::Record(row))
    }

    pub fn row_empty(&mut self) -> (id: NodeId)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
            final(self).contains(id),
            final(self).node_at(id) == Node::RowEmpty,
    {
        self.push(Node::RowEmpty)
    }

    pub fn pres_yes(&self) -> (id: NodeId)
        requires
            self.wf(),
        ensures
            self.contains(id),
            self.node_at(id) == Node::PresYes,
    {
        self.yes
    }

    pub fn pres_no(&self) -> (id: NodeId)
        requires
            self.wf(),
        ensures
            self.contains(id),
            self.node_at(id) == Node::PresNo,
    {
        self.no
    }

    pub fn row_cons(&mut self, label: Label, ty: NodeId, pres: NodeId, rest: NodeId) -> (id: NodeId)
        requires
            old(self).wf(),
            old(self).contains(ty),
            old(self).contains(pres),
            old(self).contains(rest),
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
            final(self).contains(id),
            final(self).node_at(id) == Node::RowCons(label, ty, pres, rest),
    {
        self.push(Node::RowCons(label, ty, pres, rest))
    }

    /// A field that is certainly present.
    pub fn row_field(&mut self, label: Label, ty: NodeId, rest: NodeId) -> (id: NodeId)
        requires
            old(self).wf(),
            old(self).contains(ty),
            old(self).contains(rest),
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
            final(self).contains(id),
            final(self).node_at(id) == Node::RowCons(label, ty, old(self).yes_id(), rest),
    {
        let yes = self.yes;
        self.row_cons(label, ty, yes, rest)
    }

    /// A field whose presence is a fresh variable.
    pub fn row_maybe(&mut self, label: Label, ty: NodeId, rest: NodeId) -> (id: NodeId)
        requires
            old(self).wf(),
            old(self).contains(ty),
            old(self).contains(rest),
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
            final(self).contains(id),
    {
        let pres = self.fresh_var(Sort::Any);
        self.row_cons(label, ty, pres, rest)
    }

    pub fn mark(&self) -> (m: Mark)
        requires
            self.wf(),
        ensures
            m.0 == self.trail_len(),
    {
        Mark(self.trail.len() as u32)
    }

    /// Undoes every binding and sort change made since `mark`.
    pub fn rollback(&mut self, mark: Mark)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).node_count() == old(self).node_count(),
            final(self).var_count() == old(self).var_count(),
    {
        if self.shortcuts_made {
            let mut i = 0;
            while i < self.shortcut.len()
                invariant
                    self.wf(),
                    self.nodes@ == old(self).nodes@,
                    self.binding@ == old(self).binding@,
                    self.trail@ == old(self).trail@,
                    self.sorts@ == old(self).sorts@,
                    self.bound_at@ == old(self).bound_at@,
                    self.shortcuts_made,
                    0 <= i <= self.shortcut@.len(),
                    forall|j: int| 0 <= j < i ==> #[trigger] self.shortcut@[j] is None,
                decreases self.shortcut@.len() - i,
            {
                let ghost s0 = *self;
                self.shortcut[i] = None;
                proof {
                    assert(self.extends(s0));
                    s0.lemma_shortcut_clear(self, i as int);
                }
                i += 1;
            }
            self.shortcuts_made = false;
        }
        while self.trail.len() > mark.0 as usize
            invariant
                self.wf(),
                !self.shortcuts_made,
                self.nodes@ == old(self).nodes@,
                self.binding@.len() == old(self).binding@.len(),
            decreases self.trail@.len(),
        {
            match self.trail.pop() {
                Some(TrailEntry::Bound(var)) => self.binding[var.0 as usize] = None,
                Some(TrailEntry::MadeEq(var)) => self.sorts[var.0 as usize] = Sort::Any,
                None => {}
            }
        }
    }

    /// Follows variable bindings made before `mark` to the first unbound
    /// variable or non-variable node.
    pub fn resolve_at(&self, id: NodeId, mark: Mark) -> (r: NodeId)
        requires
            self.wf(),
            self.contains(id),
        ensures
            self.contains(r),
            r == self.resolve_spec(id, mark, self.var_count() + 1),
    {
        let mut cur = id;
        let mut steps = 0;
        while steps <= self.binding.len()
            invariant
                self.wf(),
                self.contains(cur),
                steps <= self.binding@.len() + 1,
                self.resolve_spec(id, mark, self.binding@.len() + 1)
                    == self.resolve_spec(cur, mark, (self.binding@.len() + 1 - steps) as nat),
            decreases self.binding@.len() + 1 - steps,
        {
            match self.nodes[cur.0 as usize] {
                Node::Var(var) => match self.binding[var.0 as usize] {
                    Some(next) if self.bound_at[var.0 as usize] < mark.0 => cur = next,
                    _ => return cur,
                },
                _ => return cur,
            }
            steps += 1;
        }
        cur
    }

    pub fn resolve(&self, id: NodeId) -> (r: NodeId)
        requires
            self.wf(),
            self.contains(id),
        ensures
            self.contains(r),
            r == self.res(id),
            self.stuck(r),
    {
        proof {
            self.lemma_resolve_stuck(id);
        }
        let ghost root = self.res(id);
        let ghost mut k = self.lemma_res_walk(id);
        let mut cur = id;
        loop
            invariant
                self.wf(),
                self.contains(cur),
                self.stuck(root),
                root == self.res(id),
                self.walk(cur, root, k),
            decreases k,
        {
            match self.nodes[cur.0 as usize] {
                Node::Var(var) => match self.binding[var.0 as usize] {
                    Some(next) => {
                        let nxt = match self.shortcut[var.0 as usize] {
                            Some(root) => root,
                            None => next,
                        };
                        proof {
                            k = self.lemma_advance(cur, var, next, nxt, root, k);
                        }
                        cur = nxt;
                    }
                    None => {
                        proof {
                            self.lemma_walk_end(cur, root, k);
                        }
                        return cur;
                    }
                },
                _ => {
                    proof {
                        self.lemma_walk_end(cur, root, k);
                    }
                    return cur;
                },
            }
        }
    }

    /// Records a shortcut to `root`, the end of the chain that starts at `id`, on every
    /// variable along it.
    fn compress(&mut self, id: NodeId, root: NodeId)
        requires
            old(self).wf(),
            old(self).contains(id),
            old(self).contains(root),
            old(self).stuck(root),
            old(self).res(id) == root,
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
            final(self).nodes@ == old(self).nodes@,
            final(self).binding@ == old(self).binding@,
            final(self).bound_at@ == old(self).bound_at@,
            final(self).trail@ == old(self).trail@,
    {
        let ghost mut k = self.lemma_res_walk(id);
        let mut cur = id;
        while cur.0 != root.0
            invariant
                self.wf(),
                self.contains(cur),
                self.contains(root),
                self.stuck(root),
                self.walk(cur, root, k),
                self.extends(*old(self)),
                self.nodes@ == old(self).nodes@,
                self.binding@ == old(self).binding@,
                self.bound_at@ == old(self).bound_at@,
                self.trail@ == old(self).trail@,
            decreases k,
        {
            match self.nodes[cur.0 as usize] {
                Node::Var(var) => match self.binding[var.0 as usize] {
                    Some(next) => {
                        let nxt = match self.shortcut[var.0 as usize] {
                            Some(far) => far,
                            None => next,
                        };
                        let ghost s0 = *self;
                        proof {
                            self.lemma_walk_step(cur, var, next, root, k);
                        }
                        self.shortcut[var.0 as usize] = Some(root);
                        self.shortcuts_made = true;
                        proof {
                            s0.lemma_shortcut_set(self, var, next, root);
                            k = s0.lemma_advance(cur, var, next, nxt, root, k);
                            s0.lemma_walk_mono(self, nxt, root, k);
                        }
                        cur = nxt;
                    }
                    None => {
                        proof {
                            self.lemma_walk_end(cur, root, k);
                        }
                        return ;
                    }
                },
                _ => {
                    proof {
                        self.lemma_walk_end(cur, root, k);
                    }
                    return ;
                },
            }
        }
    }

    fn resolve_compress(&mut self, id: NodeId) -> (r: NodeId)
        requires
            old(self).wf(),
            old(self).contains(id),
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
            final(self).contains(r),
            r == old(self).res(id),
            r == final(self).res(id),
            final(self).stuck(r),
            final(self).nodes@ == old(self).nodes@,
            final(self).binding@ == old(self).binding@,
            final(self).bound_at@ == old(self).bound_at@,
            final(self).trail@ == old(self).trail@,
    {
        let root = self.resolve(id);
        let ghost s0 = *self;
        self.compress(id, root);
        proof {
            s0.lemma_res_frame(self, id);
        }
        root
    }

    pub fn unify(&mut self, a: NodeId, b: NodeId) -> (r: Result<(), Failure>)
        requires
            old(self).wf(),
            old(self).contains(a),
            old(self).contains(b),
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
            r is Ok ==> final(self).teq_at(a, b, DEFAULT_FUEL as nat),
    {
        self.unify_with_fuel(a, b, DEFAULT_FUEL)
    }

    pub fn unify_with_fuel(&mut self, a: NodeId, b: NodeId, fuel: u32) -> (r: Result<(), Failure>)
        requires
            old(self).wf(),
            old(self).contains(a),
            old(self).contains(b),
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
            r is Ok ==> final(self).teq_at(a, b, fuel as nat),
    {
        let mark = self.mark();
        match self.unify_ty(a, b, fuel) {
            Ok(()) => {
                proof {
                    lemma_teq_refl_option(self.den(a, fuel as nat));
                }
                Ok(())
            },
            Err(error) => Err(Failure { error, mark }),
        }
    }

    fn unify_ty(&mut self, a: NodeId, b: NodeId, fuel: u32) -> (r: Result<(), UnifyError>)
        requires
            old(self).wf(),
            old(self).contains(a),
            old(self).contains(b),
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
            r is Ok ==> final(self).den(a, fuel as nat) == final(self).den(b, fuel as nat),
        decreases fuel,
    {
        if fuel == 0 {
            return Err(UnifyError::OutOfFuel);
        }
        let ghost s0 = *self;
        let ghost a_in = a;
        let ghost b_in = b;
        let a = self.resolve_compress(a);
        let ghost s1 = *self;
        let b = self.resolve_compress(b);
        proof {
            s0.lemma_res_frame(&s1, b_in);
        }
        if a.0 == b.0 {
            proof {
                s0.lemma_den_res(self, a_in, fuel as nat);
                s0.lemma_den_res(self, b_in, fuel as nat);
            }
            return Ok(());
        }
        match (self.node(a), self.node(b)) {
            (Node::Var(v), Node::Var(w)) => {
                if matches!(self.sort(v), Sort::Eq) && matches!(self.sort(w), Sort::Any) {
                    let r = self.bind(w, a, fuel - 1);
                    proof {
                        if r is Ok {
                            s0.lemma_bind_sound(self, b_in, a_in, w, fuel as nat);
                        }
                    }
                    r
                } else {
                    let r = self.bind(v, b, fuel - 1);
                    proof {
                        if r is Ok {
                            s0.lemma_bind_sound(self, a_in, b_in, v, fuel as nat);
                        }
                    }
                    r
                }
            }
            (Node::Var(v), _) => {
                let r = self.bind(v, b, fuel - 1);
                proof {
                    if r is Ok {
                        s0.lemma_bind_sound(self, a_in, b_in, v, fuel as nat);
                    }
                }
                r
            }
            (_, Node::Var(w)) => {
                let r = self.bind(w, a, fuel - 1);
                proof {
                    if r is Ok {
                        s0.lemma_bind_sound(self, b_in, a_in, w, fuel as nat);
                    }
                }
                r
            }
            (Node::Base(x), Node::Base(y)) if same_base(x, y) => {
                proof {
                    s0.lemma_den_res(self, a_in, fuel as nat);
                    s0.lemma_den_res(self, b_in, fuel as nat);
                    s0.lemma_resolve_id(a, s0.now(), s0.binding@.len() + 1);
                    s0.lemma_resolve_id(b, s0.now(), s0.binding@.len() + 1);
                }
                Ok(())
            }
            (Node::Fun(a1, r1), Node::Fun(a2, r2)) => {
                if let Err(e) = self.unify_ty(a1, a2, fuel - 1) {
                    return Err(e);
                }
                let ghost s1 = *self;
                let r = self.unify_ty(r1, r2, fuel - 1);
                proof {
                    if r is Ok {
                        s0.lemma_extends_trans(&s1, self);
                        s1.lemma_den_eq_mono(self, a1, a2, (fuel - 1) as nat);
                        s0.lemma_den_res(self, a_in, fuel as nat);
                        s0.lemma_den_res(self, b_in, fuel as nat);
                        self.lemma_resolve_id(a, self.now(), self.binding@.len() + 1);
                        self.lemma_resolve_id(b, self.now(), self.binding@.len() + 1);
                    }
                }
                r
            }
            (Node::Record(r1), Node::Record(r2)) => {
                let r = self.unify_row(r1, r2, fuel - 1);
                proof {
                    if r is Ok {
                        s0.lemma_den_res(self, a_in, fuel as nat);
                        s0.lemma_den_res(self, b_in, fuel as nat);
                        self.lemma_resolve_id(a, self.now(), self.binding@.len() + 1);
                        self.lemma_resolve_id(b, self.now(), self.binding@.len() + 1);
                    }
                }
                r
            }
            _ => Err(UnifyError::Mismatch { left: a, right: b }),
        }
    }

    fn unify_row(&mut self, a: NodeId, b: NodeId, fuel: u32) -> (r: Result<(), UnifyError>)
        requires
            old(self).wf(),
            old(self).contains(a),
            old(self).contains(b),
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
        decreases fuel,
    {
        if fuel == 0 {
            return Err(UnifyError::OutOfFuel);
        }
        let a = self.resolve_compress(a);
        let b = self.resolve_compress(b);
        if a.0 == b.0 {
            return Ok(());
        }
        match (self.node(a), self.node(b)) {
            (Node::Var(_), _) | (_, Node::Var(_)) => self.unify_ty(a, b, fuel - 1),
            (Node::RowEmpty, Node::RowEmpty) => Ok(()),
            (Node::RowEmpty, Node::RowCons(label, _, pres, rest)) => {
                self.unify_absent(label, pres, rest, b, fuel - 1)
            }
            (Node::RowCons(label, _, pres, rest), Node::RowEmpty) => {
                self.unify_absent(label, pres, rest, a, fuel - 1)
            }
            (Node::RowCons(l1, t1, p1, r1), Node::RowCons(l2, t2, p2, r2)) => {
                if l1.0 == l2.0 {
                    if let Err(e) = self.unify_ty(t1, t2, fuel - 1) {
                        return Err(e);
                    }
                    if let Err(e) = self.unify_ty(p1, p2, fuel - 1) {
                        return Err(e);
                    }
                    return self.unify_row(r1, r2, fuel - 1);
                }
                self.unify_unordered_rows(a, b, fuel - 1)
            }
            _ => Err(UnifyError::Mismatch { left: a, right: b }),
        }
    }

    /// A closed row has no room for a field, so the field must be absent.
    fn unify_absent(
        &mut self,
        label: Label,
        pres: NodeId,
        rest: NodeId,
        row: NodeId,
        fuel: u32,
    ) -> (r: Result<(), UnifyError>)
        requires
            old(self).wf(),
            old(self).contains(pres),
            old(self).contains(rest),
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
        decreases fuel,
    {
        if fuel == 0 {
            return Err(UnifyError::OutOfFuel);
        }
        let no = self.no;
        match self.unify_ty(pres, no, fuel - 1) {
            Ok(()) => {}
            Err(UnifyError::OutOfFuel) => return Err(UnifyError::OutOfFuel),
            Err(_) => return Err(UnifyError::MissingField { label, row }),
        }
        let empty = self.row_empty();
        self.unify_row(rest, empty, fuel - 1)
    }

    /// Rows whose first labels differ. Both are cut into their fields, sorted by label and
    /// merged: shared labels unify, and each row's tail takes the fields only the other row has.
    fn unify_unordered_rows(&mut self, a: NodeId, b: NodeId, fuel: u32) -> (r: Result<(), UnifyError>)
        requires
            old(self).wf(),
            old(self).contains(a),
            old(self).contains(b),
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
        decreases fuel,
    {
        if fuel == 0 {
            return Err(UnifyError::OutOfFuel);
        }
        let ghost s0 = *self;
        let (fields_a, tail_a) = match self.row_fields(a, fuel - 1) {
            Ok(split) => split,
            Err(e) => return Err(e),
        };
        let (fields_b, tail_b) = match self.row_fields(b, fuel - 1) {
            Ok(split) => split,
            Err(e) => return Err(e),
        };
        let fields_a = sort_fields(fields_a);
        let fields_b = sort_fields(fields_b);
        proof {
            assert(self.fields_ok(fields_a@));
            assert(self.fields_ok(fields_b@));
        }
        let mut only_a: Vec<Field> = Vec::new();
        let mut only_b: Vec<Field> = Vec::new();
        let mut failure = None;
        let mut i = 0;
        let mut j = 0;
        while matches!(failure, None) && i < fields_a.len() && j < fields_b.len()
            invariant
                self.wf(),
                fuel > 0,
                self.extends(s0),
                self.contains(tail_a),
                self.contains(tail_b),
                self.fields_ok(fields_a@),
                self.fields_ok(fields_b@),
                self.fields_ok(only_a@),
                self.fields_ok(only_b@),
                i <= fields_a@.len(),
                j <= fields_b@.len(),
            decreases fields_a@.len() - i + fields_b@.len() - j,
        {
            let (x, y) = (fields_a[i], fields_b[j]);
            if x.label.0 == y.label.0 {
                let ghost s1 = *self;
                let first = self.unify_ty(x.ty, y.ty, fuel - 1);
                proof {
                    s0.lemma_extends_trans(&s1, self);
                    s1.lemma_ids_mono(self, tail_a, tail_b, fields_a@, fields_b@, only_a@, only_b@);
                }
                failure = match first {
                    Ok(()) => {
                        let ghost s2 = *self;
                        let second = self.unify_ty(x.pres, y.pres, fuel - 1);
                        proof {
                            s0.lemma_extends_trans(&s2, self);
                            s2.lemma_ids_mono(self, tail_a, tail_b, fields_a@, fields_b@, only_a@, only_b@);
                        }
                        match second {
                            Ok(()) => None,
                            Err(e) => Some(e),
                        }
                    },
                    Err(e) => Some(e),
                };
                i += 1;
                j += 1;
            } else if x.label.0 < y.label.0 {
                proof {
                    assert(self.id_ok(fields_a@[i as int].ty));
                    self.lemma_fields_ok_push(only_a@, x);
                }
                only_a.push(x);
                i += 1;
            } else {
                proof {
                    assert(self.id_ok(fields_b@[j as int].ty));
                    self.lemma_fields_ok_push(only_b@, y);
                }
                only_b.push(y);
                j += 1;
            }
        }
        if let Some(e) = failure {
            return Err(e);
        }
        while i < fields_a.len()
            invariant
                self.wf(),
                self.fields_ok(fields_a@),
                self.fields_ok(only_a@),
                i <= fields_a@.len(),
            decreases fields_a@.len() - i,
        {
            proof {
                assert(self.id_ok(fields_a@[i as int].ty));
                self.lemma_fields_ok_push(only_a@, fields_a@[i as int]);
            }
            only_a.push(fields_a[i]);
            i += 1;
        }
        while j < fields_b.len()
            invariant
                self.wf(),
                self.fields_ok(fields_b@),
                self.fields_ok(only_b@),
                j <= fields_b@.len(),
            decreases fields_b@.len() - j,
        {
            proof {
                assert(self.id_ok(fields_b@[j as int].ty));
                self.lemma_fields_ok_push(only_b@, fields_b@[j as int]);
            }
            only_b.push(fields_b[j]);
            j += 1;
        }
        if only_a.len() == 0 && only_b.len() == 0 {
            let ghost s2 = *self;
            let r = self.unify_row(tail_a, tail_b, fuel - 1);
            proof {
                s0.lemma_extends_trans(&s2, self);
            }
            return r;
        }
        // Rows that share an open tail would each have to extend themselves.
        if tail_a.0 == tail_b.0
            && matches!(self.node(tail_a), Node::Var(_))
            && only_a.len() != 0
            && only_b.len() != 0
        {
            return Err(UnifyError::Mismatch { left: a, right: b });
        }
        let ghost s2 = *self;
        let tail = self.fresh_var(Sort::Any);
        proof {
            s0.lemma_extends_trans(&s2, self);
            s2.lemma_ids_mono(self, tail_a, tail_b, fields_a@, fields_b@, only_a@, only_b@);
        }
        let ghost s3 = *self;
        let extra_b = self.row_of_fields(&only_b, tail);
        proof {
            s0.lemma_extends_trans(&s3, self);
            s3.lemma_ids_mono(self, tail_a, tail_b, fields_a@, fields_b@, only_a@, only_b@);
        }
        let ghost s4 = *self;
        let extra_a = self.row_of_fields(&only_a, tail);
        proof {
            s0.lemma_extends_trans(&s4, self);
            s4.lemma_ids_mono(self, tail_a, tail_b, only_a@, only_b@, fields_a@, fields_b@);
            assert(self.contains(extra_b));
        }
        let ghost s5 = *self;
        if let Err(e) = self.unify_row(tail_a, extra_b, fuel - 1) {
            proof {
                s0.lemma_extends_trans(&s5, self);
            }
            return Err(e);
        }
        let ghost s6 = *self;
        proof {
            s0.lemma_extends_trans(&s5, self);
        }
        let r = self.unify_row(tail_b, extra_a, fuel - 1);
        proof {
            s0.lemma_extends_trans(&s6, self);
        }
        r
    }

    /// The fields along a row spine, and the unbound variable or `RowEmpty` that ends it.
    fn row_fields(&self, row: NodeId, fuel: u32) -> (r: Result<(Vec<Field>, NodeId), UnifyError>)
        requires
            self.wf(),
            self.contains(row),
        ensures
            r matches Ok((fields, tail)) ==> self.fields_ok(fields@) && self.contains(tail),
    {
        let mut fields = Vec::new();
        let mut cur = row;
        let mut left = fuel;
        loop
            invariant
                self.wf(),
                self.contains(cur),
                self.fields_ok(fields@),
            decreases left,
        {
            if left == 0 {
                return Err(UnifyError::OutOfFuel);
            }
            let cur_row = self.resolve(cur);
            match self.node(cur_row) {
                Node::RowCons(label, ty, pres, rest) => {
                    fields.push(Field { label, ty, pres });
                    cur = rest;
                    left -= 1;
                }
                _ => return Ok((fields, cur_row)),
            }
        }
    }

    /// The row holding `fields`, in order, in front of `tail`.
    fn row_of_fields(&mut self, fields: &Vec<Field>, tail: NodeId) -> (row: NodeId)
        requires
            old(self).wf(),
            old(self).fields_ok(fields@),
            old(self).contains(tail),
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
            final(self).contains(row),
    {
        let mut row = tail;
        let mut i = fields.len();
        while i > 0
            invariant
                self.wf(),
                self.extends(*old(self)),
                self.fields_ok(fields@),
                self.contains(row),
                0 <= i <= fields@.len(),
            decreases i,
        {
            i -= 1;
            let f = fields[i];
            let ghost s1 = *self;
            row = self.row_cons(f.label, f.ty, f.pres, row);
            proof {
                old(self).lemma_extends_trans(&s1, self);
                s1.lemma_fields_ok_mono(self, fields@);
            }
        }
        row
    }

    fn bind(&mut self, var: VarId, ty: NodeId, fuel: u32) -> (r: Result<(), UnifyError>)
        requires
            old(self).wf(),
            old(self).var_ok(var),
            old(self).contains(ty),
            old(self).stuck(ty),
            old(self).binding_at(var) is None,
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
            r is Ok ==> final(self).binding_at(var) == Some(ty) && final(self).stuck(ty),
    {
        if fuel == 0 {
            return Err(UnifyError::OutOfFuel);
        }
        match self.occurs(var, ty, fuel - 1) {
            Ok(false) => {}
            Ok(true) => return Err(UnifyError::Occurs { var, ty }),
            Err(e) => return Err(e),
        }
        if matches!(self.sort(var), Sort::Eq) {
            match self.require_eq(ty, fuel - 1) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        check_room(self.trail.len());
        let ghost s0 = *self;
        self.bound_at[var.0 as usize] = self.trail.len() as u32;
        self.binding[var.0 as usize] = Some(ty);
        self.trail.push(TrailEntry::Bound(var));
        proof {
            assert(self.extends(s0));
            s0.lemma_shortcuts_extend(self);
        }
        Ok(())
    }

    fn occurs(&self, var: VarId, ty: NodeId, fuel: u32) -> (r: Result<bool, UnifyError>)
        requires
            self.wf(),
            self.contains(ty),
        ensures
            r == Ok::<bool, UnifyError>(false) ==> self.node_at(self.res(ty)) != Node::Var(var),
        decreases fuel, 0int,
    {
        if fuel == 0 {
            return Err(UnifyError::OutOfFuel);
        }
        let ty = self.resolve(ty);
        match self.node(ty) {
            Node::Var(w) => Ok(w.0 == var.0),
            Node::Fun(a, r) => self.occurs_either(var, a, r, fuel - 1),
            Node::Record(row) => self.occurs(var, row, fuel - 1),
            Node::RowCons(_, t, p, rest) => {
                match self.occurs_either(var, t, p, fuel - 1) {
                    Ok(false) => {}
                    other => return other,
                }
                self.occurs(var, rest, fuel - 1)
            }
            _ => Ok(false),
        }
    }

    fn occurs_either(&self, var: VarId, a: NodeId, b: NodeId, fuel: u32) -> (r: Result<
        bool,
        UnifyError,
    >)
        requires
            self.wf(),
            self.contains(a),
            self.contains(b),
        decreases fuel, 1int,
    {
        match self.occurs(var, a, fuel) {
            Ok(false) => self.occurs(var, b, fuel),
            other => other,
        }
    }

    /// Checks that `ty` holds no function and marks its variables `Eq`.
    fn require_eq(&mut self, ty: NodeId, fuel: u32) -> (r: Result<(), UnifyError>)
        requires
            old(self).wf(),
            old(self).contains(ty),
        ensures
            final(self).wf(),
            final(self).extends(*old(self)),
            final(self).nodes@ == old(self).nodes@,
            final(self).binding@ == old(self).binding@,
            final(self).bound_at@ == old(self).bound_at@,
        decreases fuel,
    {
        if fuel == 0 {
            return Err(UnifyError::OutOfFuel);
        }
        let ty = self.resolve(ty);
        match self.node(ty) {
            Node::Var(w) => {
                if matches!(self.sort(w), Sort::Any) {
                    check_room(self.trail.len());
                    let ghost s0 = *self;
                    self.sorts[w.0 as usize] = Sort::Eq;
                    self.trail.push(TrailEntry::MadeEq(w));
                    proof {
                        assert(self.extends(s0));
                        s0.lemma_shortcuts_extend(self);
                    }
                }
                Ok(())
            }
            Node::Fun(_, _) => Err(UnifyError::NotEq { ty }),
            Node::Record(row) => self.require_eq(row, fuel - 1),
            Node::RowCons(_, t, _, rest) => {
                if let Err(e) = self.require_eq(t, fuel - 1) {
                    return Err(e);
                }
                self.require_eq(rest, fuel - 1)
            }
            _ => Ok(()),
        }
    }
}

// ---------------------------------------------------------------------------
// Lemmas about the arena.

impl Store {
    /// The mark every resolution inside the crate uses: the whole trail.
    spec fn now(&self) -> Mark {
        Mark(self.trail@.len() as u32)
    }

    /// `s` resolution steps from `id`, each through a variable bound before `now`.
    spec fn all_steps(&self, id: NodeId, s: nat) -> bool
        decreases s,
    {
        if s == 0 {
            true
        } else {
            match self.node_at(id) {
                Node::Var(v) => match self.binding_at(v) {
                    Some(next) if self.bound_at_pos(v) < self.now().0 as int => {
                        self.all_steps(next, (s - 1) as nat)
                    },
                    _ => false,
                },
                _ => false,
            }
        }
    }

    /// The variables passed through by `s` resolution steps from `id`.
    spec fn chain_vars(&self, id: NodeId, s: nat) -> Set<int>
        decreases s,
    {
        if s == 0 {
            Set::empty()
        } else {
            match self.node_at(id) {
                Node::Var(v) => match self.binding_at(v) {
                    Some(next) => self.chain_vars(next, (s - 1) as nat).insert(v.0 as int),
                    None => Set::empty(),
                },
                _ => Set::empty(),
            }
        }
    }

    /// Bound variables are bound before `now`, so resolution follows every binding.
    proof fn lemma_bound_before_now(&self, v: VarId)
        requires
            self.wf(),
            self.var_ok(v),
            self.binding_at(v) is Some,
        ensures
            self.bound_at_pos(v) < self.now().0 as int,
    {
    }

    /// `s` real steps from `id` pass through `s` distinct variables.
    proof fn lemma_chain_vars(&self, id: NodeId, s: nat)
        requires
            self.wf(),
            self.contains(id),
            self.all_steps(id, s),
        ensures
            self.chain_vars(id, s).len() == s,
            forall|u: int| #[trigger] self.chain_vars(id, s).contains(u) ==> 0 <= u < self.var_count(),
            s > 0 ==> forall|u: int|
                #[trigger] self.chain_vars(id, s).contains(u) ==> match self.node_at(id) {
                    Node::Var(v) => self.bound_at@[u] >= self.bound_at_pos(v),
                    _ => false,
                },
        decreases s,
    {
        if s > 0 {
            match self.node_at(id) {
                Node::Var(v) => match self.binding_at(v) {
                    Some(next) => {
                        self.lemma_chain_vars(next, (s - 1) as nat);
                        let rest = self.chain_vars(next, (s - 1) as nat);
                        if s > 1 {
                            match self.node_at(next) {
                                Node::Var(w) => {
                                    assert(self.binds_forward(v.0 as int, next));
                                    assert(self.binding_at(w) is Some);
                                    assert(self.bound_at_pos(w) > self.bound_at_pos(v));
                                },
                                _ => {},
                            }
                            assert(!rest.contains(v.0 as int));
                        }
                    },
                    None => {},
                },
                _ => {},
            }
        }
    }

    /// Resolution that has not stopped after `s` steps has taken `s + 1` real steps available.
    proof fn lemma_unstuck_steps(&self, id: NodeId, s: nat)
        requires
            self.wf(),
            self.contains(id),
            !self.stuck(self.resolve_spec(id, self.now(), s)),
        ensures
            self.all_steps(id, s + 1),
        decreases s,
    {
        assert(self.node_ok(self.node_at(id)));
        match self.node_at(id) {
            Node::Var(v) => match self.binding_at(v) {
                Some(next) => {
                    self.lemma_bound_before_now(v);
                    assert(self.bound_at_pos(v) < self.now().0 as int);
                    if s > 0 {
                        assert(self.resolve_spec(id, self.now(), s) == self.resolve_spec(
                            next,
                            self.now(),
                            (s - 1) as nat,
                        ));
                        self.lemma_unstuck_steps(next, (s - 1) as nat);
                        assert(self.all_steps(next, s));
                    }
                    reveal_with_fuel(Store::all_steps, 2);
                    assert(self.all_steps(id, s + 1));
                },
                None => {
                    assert(self.resolve_spec(id, self.now(), s) == id);
                },
            },
            _ => {},
        }
    }

    /// Chains of bound variables are shorter than the number of variables.
    proof fn lemma_resolve_short(&self, id: NodeId)
        requires
            self.wf(),
            self.contains(id),
        ensures
            self.stuck(self.resolve_spec(id, self.now(), self.var_count())),
    {
        if !self.stuck(self.resolve_spec(id, self.now(), self.var_count())) {
            self.lemma_unstuck_steps(id, self.var_count());
            self.lemma_chain_vars(id, self.var_count() + 1);
            let vars = self.chain_vars(id, self.var_count() + 1);
            let range = Set::<int>::range(0, self.var_count() as int);
            vstd::set_lib::lemma_int_range(0, self.var_count() as int);
            assert(vars.subset_of(range));
            vstd::set_lib::lemma_len_subset(vars, range);
        }
    }

    /// Once resolution has stopped, more steps change nothing.
    proof fn lemma_resolve_stable(&self, id: NodeId, s: nat, t: nat)
        requires
            self.wf(),
            self.contains(id),
            s <= t,
            self.stuck(self.resolve_spec(id, self.now(), s)),
        ensures
            self.resolve_spec(id, self.now(), t) == self.resolve_spec(id, self.now(), s),
        decreases s,
    {
        if s > 0 {
            assert(self.node_ok(self.node_at(id)));
            match self.node_at(id) {
                Node::Var(v) => match self.binding_at(v) {
                    Some(next) => {
                        self.lemma_bound_before_now(v);
                        self.lemma_resolve_stable(next, (s - 1) as nat, (t - 1) as nat);
                    },
                    None => {},
                },
                _ => {},
            }
        }
    }

    proof fn lemma_resolve_contains(&self, id: NodeId, s: nat)
        requires
            self.wf(),
            self.contains(id),
        ensures
            self.contains(self.resolve_spec(id, self.now(), s)),
        decreases s,
    {
        if s > 0 {
            match self.node_at(id) {
                Node::Var(v) => match self.binding_at(v) {
                    Some(next) if self.bound_at_pos(v) < self.now().0 as int => {
                        assert(self.node_ok(self.node_at(id)));
                        self.lemma_resolve_contains(next, (s - 1) as nat);
                    },
                    _ => {},
                },
                _ => {},
            }
        }
    }

    proof fn lemma_resolve_stuck(&self, id: NodeId)
        requires
            self.wf(),
            self.contains(id),
        ensures
            self.stuck(self.res(id)),
            self.contains(self.res(id)),
            self.res(id) == self.resolve_spec(id, self.now(), self.var_count()),
    {
        self.lemma_resolve_contains(id, self.var_count() + 1);
        self.lemma_resolve_short(id);
        self.lemma_resolve_stable(id, self.var_count(), self.var_count() + 1);
    }

    /// A stuck node has no bindings to follow.
    proof fn lemma_walk_end(&self, x: NodeId, r: NodeId, s: nat)
        requires
            self.stuck(x),
            self.walk(x, r, s),
        ensures
            s == 0,
            x == r,
    {
    }

    /// A walk from a bound variable towards a stuck node takes at least one binding.
    proof fn lemma_walk_step(&self, cur: NodeId, var: VarId, next: NodeId, root: NodeId, k: nat)
        requires
            self.walk(cur, root, k),
            self.stuck(root),
            self.node_at(cur) == Node::Var(var),
            self.binding_at(var) == Some(next),
        ensures
            k > 0,
            self.walk(next, root, (k - 1) as nat),
            self.reaches(next, root),
    {
        assert(self.walk(next, root, (k - 1) as nat));
    }

    /// Two walks from one node: the shorter one ends on the longer one's path.
    proof fn lemma_walk_split(&self, x: NodeId, a: NodeId, s: nat, b: NodeId, t: nat)
        requires
            self.walk(x, a, s),
            self.walk(x, b, t),
            s <= t,
        ensures
            self.walk(a, b, (t - s) as nat),
        decreases s,
    {
        if s > 0 {
            match self.node_at(x) {
                Node::Var(v) => match self.binding_at(v) {
                    Some(next) => self.lemma_walk_split(next, a, (s - 1) as nat, b, (t - 1) as nat),
                    None => {},
                },
                _ => {},
            }
        }
    }

    proof fn lemma_walk_mono(&self, newer: &Store, x: NodeId, r: NodeId, s: nat)
        requires
            self.wf(),
            newer.extends(*self),
            self.contains(x),
            self.walk(x, r, s),
        ensures
            newer.walk(x, r, s),
        decreases s,
    {
        if s > 0 {
            assert(self.node_ok(self.node_at(x)));
            match self.node_at(x) {
                Node::Var(v) => match self.binding_at(v) {
                    Some(next) => {
                        assert(newer.node_at(x) == self.node_at(x));
                        assert(newer.binding_at(v) == Some(next));
                        self.lemma_walk_mono(newer, next, r, (s - 1) as nat);
                    },
                    None => {},
                },
                _ => {},
            }
        }
    }

    /// `newer` has the shortcuts of `self`, or none, on top of bindings that only grew.
    proof fn lemma_shortcuts_extend(&self, newer: &Store)
        requires
            self.wf(),
            newer.extends(*self),
            newer.shortcut@.len() == newer.binding@.len(),
            forall|i: int|
                0 <= i < self.shortcut@.len() ==> #[trigger] newer.shortcut@[i] == self.shortcut@[i],
            forall|i: int|
                self.shortcut@.len() <= i < newer.shortcut@.len() ==> #[trigger] newer.shortcut@[i] is None,
            newer.shortcuts_made == self.shortcuts_made,
        ensures
            newer.sc_wf(),
    {
        assert forall|i: int| 0 <= i < newer.shortcut@.len() implies match #[trigger] newer.shortcut@[i] {
            Some(r) => newer.id_ok(r) && match newer.binding@[i] {
                Some(next) => newer.reaches(next, r),
                None => false,
            },
            None => true,
        } by {
            if i < self.shortcut@.len() {
                if let Some(r) = self.shortcut@[i] {
                    let next = self.binding@[i].unwrap();
                    let s = choose|s: nat| self.walk(next, r, s);
                    assert(self.id_ok(next));
                    self.lemma_walk_mono(newer, next, r, s);
                    assert(newer.walk(next, r, s));
                }
            }
        }
    }

    /// Setting one shortcut, to a node its variable's chain reaches, keeps the shortcuts well formed.
    proof fn lemma_shortcut_set(&self, newer: &Store, var: VarId, next: NodeId, root: NodeId)
        requires
            self.wf(),
            newer.extends(*self),
            self.var_ok(var),
            self.binding_at(var) == Some(next),
            self.id_ok(root),
            self.reaches(next, root),
            newer.binding@ == self.binding@,
            newer.shortcut@ == self.shortcut@.update(var.0 as int, Some(root)),
            newer.shortcuts_made,
        ensures
            newer.sc_wf(),
    {
        assert forall|i: int| 0 <= i < newer.shortcut@.len() implies match #[trigger] newer.shortcut@[i] {
            Some(r) => newer.id_ok(r) && match newer.binding@[i] {
                Some(nx) => newer.reaches(nx, r),
                None => false,
            },
            None => true,
        } by {
            if let Some(r) = newer.shortcut@[i] {
                if i == var.0 as int {
                    let s = choose|s: nat| self.walk(next, root, s);
                    assert(self.id_ok(next));
                    self.lemma_walk_mono(newer, next, root, s);
                    assert(newer.walk(next, root, s));
                } else {
                    let nx = self.binding@[i].unwrap();
                    let s = choose|s: nat| self.walk(nx, r, s);
                    assert(self.id_ok(nx));
                    self.lemma_walk_mono(newer, nx, r, s);
                    assert(newer.walk(nx, r, s));
                }
            }
        }
    }

    /// Dropping one shortcut keeps the shortcuts well formed.
    proof fn lemma_shortcut_clear(&self, newer: &Store, i: int)
        requires
            self.wf(),
            newer.extends(*self),
            newer.binding@ == self.binding@,
            newer.shortcut@ == self.shortcut@.update(i, None),
            newer.shortcuts_made == self.shortcuts_made,
        ensures
            newer.sc_wf(),
    {
        assert forall|j: int| 0 <= j < newer.shortcut@.len() implies match #[trigger] newer.shortcut@[j] {
            Some(r) => newer.id_ok(r) && match newer.binding@[j] {
                Some(nx) => newer.reaches(nx, r),
                None => false,
            },
            None => true,
        } by {
            if let Some(r) = newer.shortcut@[j] {
                let nx = self.binding@[j].unwrap();
                let s = choose|s: nat| self.walk(nx, r, s);
                assert(self.id_ok(nx));
                self.lemma_walk_mono(newer, nx, r, s);
                assert(newer.walk(nx, r, s));
            }
        }
    }

    /// One step of `resolve` or `compress`: through a shortcut when there is one, else
    /// through the binding. Either way the walk to `root` gets shorter.
    proof fn lemma_advance(
        &self,
        cur: NodeId,
        var: VarId,
        next: NodeId,
        nxt: NodeId,
        root: NodeId,
        k: nat,
    ) -> (k2: nat)
        requires
            self.wf(),
            self.contains(cur),
            self.walk(cur, root, k),
            self.stuck(root),
            self.node_at(cur) == Node::Var(var),
            self.binding_at(var) == Some(next),
            nxt == match self.shortcut@[var.0 as int] {
                Some(far) => far,
                None => next,
            },
        ensures
            self.contains(nxt),
            self.walk(nxt, root, k2),
            k2 < k,
    {
        self.lemma_walk_step(cur, var, next, root, k);
        assert(self.node_ok(self.node_at(cur)));
        assert(self.id_ok(next));
        match self.shortcut@[var.0 as int] {
            Some(far) => {
                let s = choose|s: nat| self.walk(next, far, s);
                if s <= (k - 1) as nat {
                    self.lemma_walk_split(next, far, s, root, (k - 1) as nat);
                    ((k - 1) as nat - s) as nat
                } else {
                    self.lemma_walk_split(next, root, (k - 1) as nat, far, s);
                    self.lemma_walk_end(root, far, (s - (k - 1)) as nat);
                    0
                }
            },
            None => (k - 1) as nat,
        }
    }

    /// `steps` resolution steps from `id` follow `steps` or fewer bindings.
    proof fn lemma_resolve_spec_walk(&self, id: NodeId, steps: nat) -> (k: nat)
        requires
            self.wf(),
            self.contains(id),
        ensures
            self.walk(id, self.resolve_spec(id, self.now(), steps), k),
        decreases steps,
    {
        if steps == 0 {
            0
        } else {
            assert(self.node_ok(self.node_at(id)));
            match self.node_at(id) {
                Node::Var(v) => match self.binding_at(v) {
                    Some(next) if self.bound_at_pos(v) < self.now().0 as int => {
                        assert(self.id_ok(next));
                        let k1 = self.lemma_resolve_spec_walk(next, (steps - 1) as nat);
                        k1 + 1
                    },
                    _ => 0,
                },
                _ => 0,
            }
        }
    }

    proof fn lemma_res_walk(&self, id: NodeId) -> (k: nat)
        requires
            self.wf(),
            self.contains(id),
        ensures
            self.walk(id, self.res(id), k),
    {
        self.lemma_resolve_spec_walk(id, self.binding@.len() + 1)
    }

    proof fn lemma_resolve_spec_frame(&self, other: &Store, id: NodeId, mark: Mark, s: nat)
        requires
            self.nodes@ == other.nodes@,
            self.binding@ == other.binding@,
            self.bound_at@ == other.bound_at@,
        ensures
            self.resolve_spec(id, mark, s) == other.resolve_spec(id, mark, s),
        decreases s,
    {
        if s > 0 {
            match self.node_at(id) {
                Node::Var(v) => match self.binding_at(v) {
                    Some(next) if self.bound_at_pos(v) < mark.0 as int => {
                        self.lemma_resolve_spec_frame(other, next, mark, (s - 1) as nat);
                    },
                    _ => {},
                },
                _ => {},
            }
        }
    }

    /// Resolution reads only the nodes, the bindings, their times and the trail length.
    proof fn lemma_res_frame(&self, other: &Store, id: NodeId)
        requires
            self.nodes@ == other.nodes@,
            self.binding@ == other.binding@,
            self.bound_at@ == other.bound_at@,
            self.trail@ == other.trail@,
        ensures
            self.res(id) == other.res(id),
    {
        self.lemma_resolve_spec_frame(
            other,
            id,
            Mark(self.trail@.len() as u32),
            self.binding@.len() + 1,
        );
    }

    proof fn lemma_fields_ok_mono(&self, newer: &Store, fields: Seq<Field>)
        requires
            self.fields_ok(fields),
            newer.extends(*self),
        ensures
            newer.fields_ok(fields),
    {
    }

    proof fn lemma_fields_ok_push(&self, fields: Seq<Field>, f: Field)
        requires
            self.fields_ok(fields),
            self.id_ok(f.ty),
            self.id_ok(f.pres),
        ensures
            self.fields_ok(fields.push(f)),
    {
        assert forall|k: int| 0 <= k < fields.push(f).len() implies self.id_ok(
            #[trigger] fields.push(f)[k].ty,
        ) && self.id_ok(fields.push(f)[k].pres) by {
            if k < fields.len() {
                assert(fields.push(f)[k] == fields[k]);
            }
        }
    }

    proof fn lemma_ids_mono(
        &self,
        newer: &Store,
        t1: NodeId,
        t2: NodeId,
        f1: Seq<Field>,
        f2: Seq<Field>,
        f3: Seq<Field>,
        f4: Seq<Field>,
    )
        requires
            self.contains(t1),
            self.contains(t2),
            self.fields_ok(f1),
            self.fields_ok(f2),
            self.fields_ok(f3),
            self.fields_ok(f4),
            newer.extends(*self),
        ensures
            newer.contains(t1),
            newer.contains(t2),
            newer.fields_ok(f1),
            newer.fields_ok(f2),
            newer.fields_ok(f3),
            newer.fields_ok(f4),
    {
    }

    proof fn lemma_extends_trans(&self, mid: &Store, newest: &Store)
        requires
            mid.extends(*self),
            newest.extends(*mid),
        ensures
            newest.extends(*self),
    {
    }

    /// Resolution does not move a stuck node.
    proof fn lemma_resolve_id(&self, id: NodeId, mark: Mark, s: nat)
        requires
            self.stuck(id),
        ensures
            self.resolve_spec(id, mark, s) == id,
    {
    }

    /// Resolution in a store that only gained bindings ends where resolving the older
    /// store's result ends.
    proof fn lemma_res_ext(&self, newer: &Store, id: NodeId)
        requires
            self.wf(),
            newer.wf(),
            newer.extends(*self),
            self.contains(id),
        ensures
            newer.res(id) == newer.res(self.res(id)),
    {
        self.lemma_res_ext_steps(newer, id, self.binding@.len() + 1);
    }

    proof fn lemma_res_ext_steps(&self, newer: &Store, id: NodeId, s: nat)
        requires
            self.wf(),
            newer.wf(),
            newer.extends(*self),
            self.contains(id),
        ensures
            newer.res(id) == newer.res(self.resolve_spec(id, self.now(), s)),
        decreases s,
    {
        if s > 0 {
            assert(self.node_ok(self.node_at(id)));
            match self.node_at(id) {
                Node::Var(v) => match self.binding_at(v) {
                    Some(next) if self.bound_at_pos(v) < self.now().0 as int => {
                        self.lemma_res_ext_steps(newer, next, (s - 1) as nat);
                        assert(newer.node_at(id) == self.node_at(id));
                        assert(newer.binding_at(v) == Some(next));
                        newer.lemma_bound_before_now(v);
                        newer.lemma_resolve_short(next);
                        newer.lemma_resolve_stable(
                            next,
                            newer.var_count(),
                            newer.var_count() + 1,
                        );
                    },
                    _ => {},
                },
                _ => {},
            }
        }
    }

    /// A node and what it resolves to in an older store have the same reading.
    proof fn lemma_den_res(&self, newer: &Store, id: NodeId, n: nat)
        requires
            self.wf(),
            newer.wf(),
            newer.extends(*self),
            self.contains(id),
        ensures
            newer.den(id, n) == newer.den(self.res(id), n),
    {
        self.lemma_res_ext(newer, id);
    }

    /// A variable bound to a stuck node reads as that node.
    proof fn lemma_bound_den(&self, node: NodeId, var: VarId, ty: NodeId, n: nat)
        requires
            self.wf(),
            self.contains(node),
            self.node_at(node) == Node::Var(var),
            self.binding_at(var) == Some(ty),
            self.contains(ty),
            self.stuck(ty),
        ensures
            self.den(node, n) == self.den(ty, n),
    {
        assert(self.node_ok(self.node_at(node)));
        self.lemma_bound_before_now(var);
        self.lemma_resolve_id(ty, self.now(), self.binding@.len());
        self.lemma_resolve_id(ty, self.now(), self.binding@.len() + 1);
    }

    /// What reads as `None` stays `None` when bindings are added.
    proof fn lemma_den_none_mono(&self, newer: &Store, id: NodeId, n: nat)
        requires
            self.wf(),
            newer.wf(),
            newer.extends(*self),
            self.contains(id),
            self.den(id, n) is None,
        ensures
            newer.den(id, n) is None,
        decreases n,
    {
        if n > 0 {
            self.lemma_den_res(newer, id, n);
            let r = self.res(id);
            self.lemma_resolve_stuck(id);
            assert(self.node_ok(self.node_at(r)));
            match self.node_at(r) {
                Node::Fun(a, c) => {
                    self.lemma_resolve_id(r, self.now(), self.binding@.len() + 1);
                    newer.lemma_resolve_id(r, newer.now(), newer.binding@.len() + 1);
                    if self.den(a, (n - 1) as nat) is None {
                        self.lemma_den_none_mono(newer, a, (n - 1) as nat);
                    } else {
                        self.lemma_den_none_mono(newer, c, (n - 1) as nat);
                    }
                },
                Node::Base(_) | Node::Var(_) => {},
                _ => {
                    newer.lemma_resolve_id(r, newer.now(), newer.binding@.len() + 1);
                },
            }
        }
    }

    /// Equal readings stay equal when bindings are added.
    proof fn lemma_den_eq_mono(&self, newer: &Store, a: NodeId, b: NodeId, n: nat)
        requires
            self.wf(),
            newer.wf(),
            newer.extends(*self),
            self.contains(a),
            self.contains(b),
            self.den(a, n) == self.den(b, n),
        ensures
            newer.den(a, n) == newer.den(b, n),
        decreases n,
    {
        if n > 0 {
            self.lemma_den_res(newer, a, n);
            self.lemma_den_res(newer, b, n);
            let ra = self.res(a);
            let rb = self.res(b);
            self.lemma_resolve_stuck(a);
            self.lemma_resolve_stuck(b);
            assert(self.node_ok(self.node_at(ra)));
            assert(self.node_ok(self.node_at(rb)));
            if self.den(a, n) is None {
                self.lemma_den_none_mono(newer, a, n);
                self.lemma_den_none_mono(newer, b, n);
            } else {
                match (self.node_at(ra), self.node_at(rb)) {
                    (Node::Var(u), Node::Var(w)) => {
                        newer.lemma_den_same_var_res(ra, rb, n);
                    },
                    (Node::Fun(a1, c1), Node::Fun(a2, c2)) => {
                        self.lemma_resolve_id(ra, self.now(), self.binding@.len() + 1);
                        self.lemma_resolve_id(rb, self.now(), self.binding@.len() + 1);
                        newer.lemma_resolve_id(ra, newer.now(), newer.binding@.len() + 1);
                        newer.lemma_resolve_id(rb, newer.now(), newer.binding@.len() + 1);
                        self.lemma_den_eq_mono(newer, a1, a2, (n - 1) as nat);
                        self.lemma_den_eq_mono(newer, c1, c2, (n - 1) as nat);
                    },
                    _ => {
                        newer.lemma_resolve_id(ra, newer.now(), newer.binding@.len() + 1);
                        newer.lemma_resolve_id(rb, newer.now(), newer.binding@.len() + 1);
                    },
                }
            }
        }
    }

    /// Two nodes of one variable read alike, whatever the variable is bound to.
    proof fn lemma_den_same_var_res(&self, a: NodeId, b: NodeId, n: nat)
        requires
            self.wf(),
            self.contains(a),
            self.contains(b),
            self.node_at(a) is Var,
            self.node_at(a) == self.node_at(b),
        ensures
            self.den(a, n) == self.den(b, n),
    {
        assert(self.node_ok(self.node_at(a)));
        match self.node_at(a) {
            Node::Var(v) => match self.binding_at(v) {
                Some(next) => {
                    self.lemma_bound_before_now(v);
                },
                None => {
                    self.lemma_resolve_id(a, self.now(), self.binding@.len() + 1);
                    self.lemma_resolve_id(b, self.now(), self.binding@.len() + 1);
                },
            },
            _ => {},
        }
    }

    /// Binding a variable makes its node read as what it is bound to; the readings of the
    /// two inputs then agree.
    proof fn lemma_bind_sound(
        &self,
        newer: &Store,
        x: NodeId,
        y: NodeId,
        var: VarId,
        n: nat,
    )
        requires
            self.wf(),
            newer.wf(),
            newer.extends(*self),
            self.contains(x),
            self.contains(y),
            self.node_at(self.res(x)) == Node::Var(var),
            newer.binding_at(var) == Some(self.res(y)),
            newer.stuck(self.res(y)),
        ensures
            newer.den(x, n) == newer.den(y, n),
    {
        self.lemma_resolve_stuck(x);
        self.lemma_resolve_stuck(y);
        self.lemma_den_res(newer, x, n);
        self.lemma_den_res(newer, y, n);
        newer.lemma_bound_den(self.res(x), var, self.res(y), n);
    }

    proof fn lemma_den_base(&self, id: NodeId, b: Base, n: nat)
        requires
            self.wf(),
            self.contains(id),
            self.node_at(id) == Node::Base(b),
            n > 0,
        ensures
            self.den(id, n) == Some(Ty::Base(b)),
    {
        self.lemma_resolve_id(id, self.now(), self.binding@.len() + 1);
    }

    /// A read after a write returns what was written, and earlier nodes are untouched.
    proof fn lemma_read_after_push(older: Store, newer: Store, node: Node)
        requires
            newer.nodes@ == older.nodes@.push(node),
        ensures
            newer.nodes@[older.nodes@.len() as int] == node,
            forall|i: int| 0 <= i < older.nodes@.len() ==> newer.nodes@[i] == older.nodes@[i],
    {
    }

    /// Resolving a variable bound before `mark` resolves what it is bound to,
    /// one step later.
    pub proof fn lemma_resolve_bound_var(&self, id: NodeId, mark: Mark, var: VarId, next: NodeId, steps: nat)
        requires
            steps > 0,
            self.node_at(id) == Node::Var(var),
            self.binding_at(var) == Some(next),
            self.bound_at_pos(var) < mark.0 as int,
        ensures
            self.resolve_spec(id, mark, steps) == self.resolve_spec(next, mark, (steps - 1) as nat),
    {
    }

    /// An unbound variable, or a variable bound at or after `mark`, resolves to itself.
    pub proof fn lemma_resolve_unbound_var(&self, id: NodeId, mark: Mark, var: VarId, steps: nat)
        requires
            self.node_at(id) == Node::Var(var),
            self.binding_at(var) is None || self.bound_at_pos(var) >= mark.0 as int,
        ensures
            self.resolve_spec(id, mark, steps) == id,
    {
    }
}

/// Client code, verified against the contracts above: a node read back after
/// it was written, and a fresh variable resolving to itself.
#[cfg(verus_keep_ghost)]
pub fn read_after_write_example(store: &mut Store, b: Base)
    requires
        old(store).wf(),
    ensures
        final(store).wf(),
{
    let id = store.base(b);
    let n = store.node(id);
    assert(n == Node::Base(b));
    let v = store.fresh_var(Sort::Eq);
    let m = store.mark();
    let r = store.resolve_at(v, m);
    assert(r == v);
    let k = store.fun(id, v);
    let n2 = store.node(k);
    assert(n2 == Node::Fun(id, v));
    let again = store.node(id);
    assert(again == n);
}

/// Unifying a fresh variable with `Int` succeeds, and then the variable reads as `Int`.
#[cfg(verus_keep_ghost)]
pub fn unify_var_with_int_example(store: &mut Store)
    requires
        old(store).wf(),
    ensures
        final(store).wf(),
{
    let var = store.fresh_var(Sort::Any);
    let ity = store.base(Base::Int);
    match store.unify(var, ity) {
        Ok(()) => {
            proof {
                store.lemma_den_base(ity, Base::Int, DEFAULT_FUEL as nat);
                let x = store.den(var, DEFAULT_FUEL as nat).unwrap();
                lemma_teq_is_structural_equality(x, Ty::Base(Base::Int));
                assert(store.den(var, DEFAULT_FUEL as nat) == Some(Ty::Base(Base::Int)));
            }
        },
        Err(_) => {},
    }
}

} // verus!

#[cfg(test)]
mod tests;
