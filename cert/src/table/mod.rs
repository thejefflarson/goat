//! The table of types and rows: each node is listed once and names its parts by number. A
//! certificate carries one, and the checker appends the types it makes while verifying. Every
//! answer the checker keeps is about numbers, and stays right as the table grows (`lemma_extends`).

use crate::cert::{CertError, Rule};
use crate::check::fail;
use crate::syntax::*;
#[cfg(verus_keep_ghost)]
use crate::{spec, view::*};
use vstd::prelude::*;

mod conv;
mod equal;
mod groups;
mod kinds;
mod pairmap;
mod rows;
mod subst;

pub use pairmap::PairMap;
#[cfg(verus_keep_ghost)]
pub use rows::{lemma_typs_extends, typs, typs_ok};
#[cfg(verus_keep_ghost)]
pub use subst::{insts, insts_ok, lemma_insts_extends, rinsts, rinsts_ok};

verus! {

/// A number of the table.
pub type Id = u32;

/// A type or a row whose parts are numbers. The first eleven are types, the last four rows.
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq, Hash))]
pub enum Node {
    Int,
    Float,
    Bool,
    Unit,
    String,
    Var(Atom),
    Bvar(u32),
    Arrow(Id, Id),
    Record(Id),
    Mu(Id),
    Grp(Group, Id),
    Empty,
    RowVar(Atom),
    Ext(Label, Id, Id),
    Maybe(Label, Id, Id, Id),
}

impl Clone for Node {
    fn clone(&self) -> (r: Node)
        ensures
            r == *self,
    {
        match self {
            Node::Int => Node::Int,
            Node::Float => Node::Float,
            Node::Bool => Node::Bool,
            Node::Unit => Node::Unit,
            Node::String => Node::String,
            Node::Var(a) => Node::Var(*a),
            Node::Bvar(k) => Node::Bvar(*k),
            Node::Arrow(a, b) => Node::Arrow(*a, *b),
            Node::Record(r) => Node::Record(*r),
            Node::Mu(b) => Node::Mu(*b),
            Node::Grp(w, a) => Node::Grp(std::sync::Arc::clone(w), *a),
            Node::Empty => Node::Empty,
            Node::RowVar(a) => Node::RowVar(*a),
            Node::Ext(l, t, rest) => Node::Ext(*l, *t, *rest),
            Node::Maybe(l, p, t, rest) => Node::Maybe(*l, *p, *t, *rest),
        }
    }
}

pub open spec fn is_row(n: Node) -> bool {
    n is Empty || n is RowVar || n is Ext || n is Maybe
}

pub open spec fn typ_ok(n: Seq<Node>, i: u32) -> bool {
    i < n.len() && !is_row(n[i as int])
}

pub open spec fn row_ok(n: Seq<Node>, i: u32) -> bool {
    i < n.len() && is_row(n[i as int])
}

/// The parts of `node` are numbers of `n`, each of the sort its place asks for.
pub open spec fn parts_ok(n: Seq<Node>, node: Node) -> bool {
    match node {
        Node::Arrow(a, b) => typ_ok(n, a) && typ_ok(n, b),
        Node::Record(r) => row_ok(n, r),
        Node::Mu(b) => typ_ok(n, b),
        Node::Grp(_, a) => typ_ok(n, a),
        Node::Ext(_, t, rest) => typ_ok(n, t) && row_ok(n, rest),
        Node::Maybe(_, p, t, rest) => typ_ok(n, p) && typ_ok(n, t) && row_ok(n, rest),
        _ => true,
    }
}

pub open spec fn wf_nodes(n: Seq<Node>) -> bool {
    forall|i: int| 0 <= i < n.len() ==> parts_ok(n.take(i), #[trigger] n[i])
}

/// The type `node` stands for over the table `n`.
pub open spec fn node_typ(n: Seq<Node>, node: Node) -> spec::STyp {
    match node {
        Node::Int => spec::STyp::Int,
        Node::Float => spec::STyp::Float,
        Node::Bool => spec::STyp::Bool,
        Node::Unit => spec::STyp::Unit,
        Node::String => spec::STyp::String,
        Node::Var(a) => spec::STyp::Var(a as nat),
        Node::Bvar(k) => spec::STyp::Bvar(k as nat),
        Node::Arrow(a, b) => spec::STyp::Arrow(
            Box::new(spec::dec_typ(n, a as nat)),
            Box::new(spec::dec_typ(n, b as nat)),
        ),
        Node::Record(r) => spec::STyp::Record(Box::new(spec::dec_row(n, r as nat))),
        Node::Mu(b) => spec::STyp::Mu(Box::new(spec::dec_typ(n, b as nat))),
        Node::Grp(w, a) => spec::STyp::Grp((*w)@, Box::new(spec::dec_typ(n, a as nat))),
        _ => spec::STyp::Unit,
    }
}

/// The row `node` stands for over the table `n`.
pub open spec fn node_row(n: Seq<Node>, node: Node) -> spec::SRow {
    match node {
        Node::RowVar(a) => spec::SRow::Var(a as nat),
        Node::Ext(l, t, rest) => spec::SRow::Ext(
            l as nat,
            Box::new(spec::dec_typ(n, t as nat)),
            Box::new(spec::dec_row(n, rest as nat)),
        ),
        Node::Maybe(l, p, t, rest) => spec::SRow::Maybe(
            l as nat,
            Box::new(spec::dec_typ(n, p as nat)),
            Box::new(spec::dec_typ(n, t as nat)),
            Box::new(spec::dec_row(n, rest as nat)),
        ),
        _ => spec::SRow::Empty,
    }
}

/// Appending to a table changes the meaning of none of its numbers.
pub open spec fn extends(old: Seq<Node>, new: Seq<Node>) -> bool {
    old.len() <= new.len() && forall|i: int| 0 <= i < old.len() ==> #[trigger] new[i] == old[i]
}

pub proof fn lemma_dec_extends(old: Seq<Node>, new: Seq<Node>, i: nat)
    requires
        extends(old, new),
        i < old.len(),
    ensures
        spec::dec_typ(new, i) == spec::dec_typ(old, i),
        spec::dec_row(new, i) == spec::dec_row(old, i),
    decreases i,
{
    assert(new[i as int] == old[i as int]);
    match old[i as int] {
        Node::Arrow(a, b) => {
            if a < i {
                lemma_dec_extends(old, new, a as nat);
            }
            if b < i {
                lemma_dec_extends(old, new, b as nat);
            }
        },
        Node::Record(a) | Node::Mu(a) | Node::Grp(_, a) => {
            if a < i {
                lemma_dec_extends(old, new, a as nat);
            }
        },
        Node::Ext(_, t, rest) => {
            if t < i {
                lemma_dec_extends(old, new, t as nat);
            }
            if rest < i {
                lemma_dec_extends(old, new, rest as nat);
            }
        },
        Node::Maybe(_, p, t, rest) => {
            if p < i {
                lemma_dec_extends(old, new, p as nat);
            }
            if t < i {
                lemma_dec_extends(old, new, t as nat);
            }
            if rest < i {
                lemma_dec_extends(old, new, rest as nat);
            }
        },
        _ => {},
    }
}

pub proof fn lemma_extends(old: Seq<Node>, new: Seq<Node>)
    requires
        extends(old, new),
    ensures
        forall|i: nat|
            i < old.len() ==> #[trigger] spec::dec_typ(new, i) == spec::dec_typ(old, i),
        forall|i: nat|
            i < old.len() ==> #[trigger] spec::dec_row(new, i) == spec::dec_row(old, i),
{
    assert forall|i: nat| i < old.len() implies #[trigger] spec::dec_typ(new, i) == spec::dec_typ(
        old,
        i,
    ) by {
        lemma_dec_extends(old, new, i);
    }
    assert forall|i: nat| i < old.len() implies #[trigger] spec::dec_row(new, i) == spec::dec_row(
        old,
        i,
    ) by {
        lemma_dec_extends(old, new, i);
    }
}

/// A number of a well-formed table stands for its node's type over the whole table.
pub proof fn lemma_node(n: Seq<Node>, i: u32)
    requires
        wf_nodes(n),
        i < n.len(),
    ensures
        parts_ok(n, n[i as int]),
        !is_row(n[i as int]) ==> spec::dec_typ(n, i as nat) == node_typ(n, n[i as int]),
        is_row(n[i as int]) ==> spec::dec_row(n, i as nat) == node_row(n, n[i as int]),
{
    let pre = n.take(i as int);
    assert(parts_ok(pre, n[i as int]));
    match n[i as int] {
        Node::Arrow(a, b) => {
            assert(pre[a as int] == n[a as int]);
            assert(pre[b as int] == n[b as int]);
        },
        Node::Record(a) | Node::Mu(a) | Node::Grp(_, a) => {
            assert(pre[a as int] == n[a as int]);
        },
        Node::Ext(_, t, rest) => {
            assert(pre[t as int] == n[t as int]);
            assert(pre[rest as int] == n[rest as int]);
        },
        Node::Maybe(_, p, t, rest) => {
            assert(pre[p as int] == n[p as int]);
            assert(pre[t as int] == n[t as int]);
            assert(pre[rest as int] == n[rest as int]);
        },
        _ => {},
    }
}

/// What a number's type holds, so that the operations a part cannot change pass it by.
#[derive(Clone, Copy)]
pub struct Meta {
    /// Every index of the type is bound by this many enclosing `mu`s.
    pub bound: u64,
    /// A type variable occurs.
    pub tv: bool,
    /// A row variable occurs.
    pub rv: bool,
    /// Outside every `mu`, some entry is absent.
    pub absent: bool,
}

pub open spec fn meta_typ(t: spec::STyp, m: Meta) -> bool {
    &&& spec::lct(m.bound as nat, t)
    &&& !m.tv ==> spec::ftv_typ(t) == Set::<nat>::empty()
    &&& !m.rv ==> spec::frv_typ(t) == Set::<nat>::empty()
    &&& !m.absent ==> forall|d: spec::Denv| #[trigger] spec::nf_typ(d, t) == t
}

pub open spec fn meta_row(r: spec::SRow, m: Meta) -> bool {
    &&& spec::lcr(m.bound as nat, r)
    &&& !m.tv ==> spec::ftv_row(r) == Set::<nat>::empty()
    &&& !m.rv ==> spec::frv_row(r) == Set::<nat>::empty()
    &&& !m.absent ==> forall|d: spec::Denv| #[trigger] spec::nf_row(d, r) == r
}

pub open spec fn meta_ok(n: Seq<Node>, i: int, m: Meta) -> bool {
    if is_row(n[i]) {
        meta_row(spec::dec_row(n, i as nat), m)
    } else {
        meta_typ(spec::dec_typ(n, i as nat), m)
    }
}

pub proof fn lemma_lct_weaken(j: nat, k: nat, t: spec::STyp)
    requires
        spec::lct(j, t),
        j <= k,
    ensures
        spec::lct(k, t),
    decreases t,
{
    match t {
        spec::STyp::Arrow(a, b) => {
            lemma_lct_weaken(j, k, *a);
            lemma_lct_weaken(j, k, *b);
        },
        spec::STyp::Record(r) => lemma_lcr_weaken(j, k, *r),
        spec::STyp::Mu(b) => lemma_lct_weaken(j + 1, k + 1, *b),
        spec::STyp::Grp(_, a) => lemma_lct_weaken(j, k, *a),
        _ => {},
    }
}

pub proof fn lemma_lcr_weaken(j: nat, k: nat, r: spec::SRow)
    requires
        spec::lcr(j, r),
        j <= k,
    ensures
        spec::lcr(k, r),
    decreases r,
{
    match r {
        spec::SRow::Ext(_, t, rest) => {
            lemma_lct_weaken(j, k, *t);
            lemma_lcr_weaken(j, k, *rest);
        },
        spec::SRow::Maybe(_, p, t, rest) => {
            lemma_lct_weaken(j, k, *p);
            lemma_lct_weaken(j, k, *t);
            lemma_lcr_weaken(j, k, *rest);
        },
        _ => {},
    }
}

/// `v` is the number of what rewriting number `a` gives, as a type or as a row.
pub open spec fn rewritten(
    n: Seq<Node>,
    a: u32,
    v: u32,
    ft: spec_fn(spec::STyp) -> spec::STyp,
    fr: spec_fn(spec::SRow) -> spec::SRow,
) -> bool {
    &&& a < n.len()
    &&& typ_ok(n, a) ==> typ_ok(n, v) && spec::dec_typ(n, v as nat) == ft(
        spec::dec_typ(n, a as nat),
    )
    &&& row_ok(n, a) ==> row_ok(n, v) && spec::dec_row(n, v as nat) == fr(
        spec::dec_row(n, a as nat),
    )
}

/// Every answer of `m` is right: under the second key `b`, the answer for `a` is `a` rewritten
/// by `ft(b)` or `fr(b)`.
pub open spec fn memo_ok(
    m: PairMap,
    n: Seq<Node>,
    ft: spec_fn(u32, spec::STyp) -> spec::STyp,
    fr: spec_fn(u32, spec::SRow) -> spec::SRow,
) -> bool {
    forall|a: u32, b: u32, v: u32| #[trigger]
        m.has(a, b, v) ==> rewritten(n, a, v, |t: spec::STyp| ft(b, t), |r: spec::SRow| fr(b, r))
}

pub proof fn lemma_memo_extends(
    m: PairMap,
    old: Seq<Node>,
    new: Seq<Node>,
    ft: spec_fn(u32, spec::STyp) -> spec::STyp,
    fr: spec_fn(u32, spec::SRow) -> spec::SRow,
)
    requires
        extends(old, new),
        memo_ok(m, old, ft, fr),
    ensures
        memo_ok(m, new, ft, fr),
{
    broadcast use group_table;

    assert forall|a: u32, b: u32, v: u32| #[trigger] m.has(a, b, v) implies rewritten(
        new,
        a,
        v,
        |t: spec::STyp| ft(b, t),
        |r: spec::SRow| fr(b, r),
    ) by {
        assert(rewritten(old, a, v, |t: spec::STyp| ft(b, t), |r: spec::SRow| fr(b, r)));
        assert(new[a as int] == old[a as int]);
    }
}

pub open spec fn canon_ft() -> spec_fn(u32, spec::STyp) -> spec::STyp {
    |b: u32, t: spec::STyp| spec::canon_typ(t)
}

pub open spec fn canon_fr() -> spec_fn(u32, spec::SRow) -> spec::SRow {
    |b: u32, r: spec::SRow| spec::canon_row(r)
}

/// The kept unrollings: `v` is `mu a` unrolled once.
pub open spec fn unrolled_ok(m: PairMap, n: Seq<Node>) -> bool {
    forall|a: u32, b: u32, v: u32| #[trigger]
        m.has(a, b, v) ==> typ_ok(n, a) && typ_ok(n, v) && spec::dec_typ(n, v as nat)
            == spec::open_typ(
            0,
            spec::STyp::Mu(Box::new(spec::dec_typ(n, a as nat))),
            spec::dec_typ(n, a as nat),
        )
}

pub broadcast proof fn lemma_kept_typ(old: Seq<Node>, new: Seq<Node>, i: nat)
    requires
        #[trigger] extends(old, new),
        i < old.len(),
    ensures
        #[trigger] spec::dec_typ(new, i) == spec::dec_typ(old, i),
{
    lemma_dec_extends(old, new, i);
}

pub broadcast proof fn lemma_kept_row(old: Seq<Node>, new: Seq<Node>, i: nat)
    requires
        #[trigger] extends(old, new),
        i < old.len(),
    ensures
        #[trigger] spec::dec_row(new, i) == spec::dec_row(old, i),
{
    lemma_dec_extends(old, new, i);
}

pub broadcast group group_table {
    lemma_kept_typ,
    lemma_kept_row,
}

#[cfg_attr(not(verus_keep_ghost), derive(Default))]
pub struct Table {
    pub nodes: Vec<Node>,
    pub metas: Vec<Meta>,
    /// Where to look for a node already listed. It is checked against the node found, so
    /// nothing is assumed of it.
    pub index: PairMap,
    pub canon: PairMap,
    pub unrolled: PairMap,
    pub groups: groups::Groups,
}

fn mix(a: u32, b: u32) -> u32 {
    assert(a as u64 * 0x9E37_79B1 <= 0xFFFF_FFFF * 0x9E37_79B1) by (nonlinear_arith)
        requires
            a <= 0xFFFF_FFFFu32,
    ;
    ((a as u64 * 0x9E37_79B1 + b as u64) % 0x1_0000_0000) as u32
}

fn key(node: &Node) -> (u32, u32) {
    match node {
        Node::Int => (0, 0),
        Node::Float => (1, 0),
        Node::Bool => (2, 0),
        Node::Unit => (3, 0),
        Node::String => (4, 0),
        Node::Var(a) => (5, *a),
        Node::Bvar(k) => (6, *k),
        Node::Arrow(a, b) => (mix(7, *a), *b),
        Node::Record(r) => (8, *r),
        Node::Mu(b) => (9, *b),
        Node::Grp(w, a) => (mix(10, w.name), *a),
        Node::Empty => (11, 0),
        Node::RowVar(a) => (12, *a),
        Node::Ext(l, t, rest) => (mix(mix(13, *l), *t), *rest),
        Node::Maybe(l, p, t, rest) => (mix(mix(14, *l), *p), mix(*t, *rest)),
    }
}

/// Whether `a` and `b` stand for the same type or row wherever their parts do.
fn node_eq(a: &Node, b: &Node) -> (r: bool)
    ensures
        r ==> is_row(*a) == is_row(*b) && forall|n: Seq<Node>|
            #[trigger] node_typ(n, *a) == node_typ(n, *b) && node_row(n, *a) == node_row(n, *b),
{
    match (a, b) {
        (Node::Int, Node::Int) | (Node::Float, Node::Float) | (Node::Bool, Node::Bool) | (
            Node::Unit,
            Node::Unit,
        ) | (Node::String, Node::String) | (Node::Empty, Node::Empty) => true,
        (Node::Var(x), Node::Var(y)) => *x == *y,
        (Node::Bvar(x), Node::Bvar(y)) => *x == *y,
        (Node::RowVar(x), Node::RowVar(y)) => *x == *y,
        (Node::Arrow(x, y), Node::Arrow(u, v)) => *x == *u && *y == *v,
        (Node::Record(x), Node::Record(y)) => *x == *y,
        (Node::Mu(x), Node::Mu(y)) => *x == *y,
        (Node::Grp(w, x), Node::Grp(v, y)) => *x == *y && w.same(v),
        (Node::Ext(l, x, y), Node::Ext(m, u, v)) => *l == *m && *x == *u && *y == *v,
        (Node::Maybe(l, x, y, z), Node::Maybe(m, u, v, w)) => *l == *m && *x == *u && *y == *v
            && *z == *w,
        _ => false,
    }
}

fn join(a: Meta, b: Meta) -> (r: Meta)
    ensures
        r.bound >= a.bound,
        r.bound >= b.bound,
        r.tv == (a.tv || b.tv),
        r.rv == (a.rv || b.rv),
        r.absent == (a.absent || b.absent),
{
    Meta {
        bound: if a.bound >= b.bound {
            a.bound
        } else {
            b.bound
        },
        tv: a.tv || b.tv,
        rv: a.rv || b.rv,
        absent: a.absent || b.absent,
    }
}

const NONE: Meta = Meta { bound: 0, tv: false, rv: false, absent: false };

impl Table {
    pub open spec fn wf(&self) -> bool {
        &&& wf_nodes(self.nodes@)
        &&& self.metas@.len() == self.nodes@.len()
        &&& forall|i: int|
            0 <= i < self.nodes@.len() ==> meta_ok(self.nodes@, i, #[trigger] self.metas@[i])
        &&& memo_ok(self.canon, self.nodes@, canon_ft(), canon_fr())
        &&& unrolled_ok(self.unrolled, self.nodes@)
        &&& self.groups.ok(self.nodes@)
    }

    pub open spec fn typ(&self, i: u32) -> spec::STyp {
        spec::dec_typ(self.nodes@, i as nat)
    }

    pub open spec fn row(&self, i: u32) -> spec::SRow {
        spec::dec_row(self.nodes@, i as nat)
    }

    pub open spec fn is_typ(&self, i: u32) -> bool {
        typ_ok(self.nodes@, i)
    }

    pub open spec fn is_row(&self, i: u32) -> bool {
        row_ok(self.nodes@, i)
    }

    /// `self` holds every number of `old`, with its meaning.
    pub open spec fn grows(&self, old: &Table) -> bool {
        extends(old.nodes@, self.nodes@)
    }

    pub fn new() -> (r: Table)
        ensures
            r.wf(),
            r.nodes@ == Seq::<Node>::empty(),
    {
        Table {
            nodes: Vec::new(),
            metas: Vec::new(),
            index: PairMap::new(),
            canon: PairMap::new(),
            unrolled: PairMap::new(),
            groups: groups::Groups::new(),
        }
    }

    pub fn node(&self, i: Id) -> (r: &Node)
        requires
            self.wf(),
            i < self.nodes@.len(),
        ensures
            *r == self.nodes@[i as int],
            parts_ok(self.nodes@, *r),
            parts_ok(self.nodes@.take(i as int), *r),
            !is_row(*r) ==> self.typ(i) == node_typ(self.nodes@, *r),
            is_row(*r) ==> self.row(i) == node_row(self.nodes@, *r),
    {
        proof {
            lemma_node(self.nodes@, i);
        }
        &self.nodes[i as usize]
    }

    /// Whether `i` has no parts, so that no answer about it is worth keeping.
    pub fn is_leaf(&self, i: Id) -> (r: bool) {
        (i as usize) >= self.nodes.len() || matches!(
            self.nodes[i as usize],
            Node::Int | Node::Float | Node::Bool | Node::Unit | Node::String | Node::Var(_)
                | Node::Bvar(_) | Node::Empty | Node::RowVar(_)
        )
    }

    pub fn meta(&self, i: Id) -> (m: Meta)
        requires
            self.wf(),
            i < self.nodes@.len(),
        ensures
            self.is_typ(i) ==> meta_typ(self.typ(i), m),
            self.is_row(i) ==> meta_row(self.row(i), m),
    {
        assert(meta_ok(self.nodes@, i as int, self.metas@[i as int]));
        self.metas[i as usize]
    }

    fn meta_of(&self, node: &Node) -> (m: Meta)
        requires
            self.wf(),
            parts_ok(self.nodes@, *node),
        ensures
            !is_row(*node) ==> meta_typ(node_typ(self.nodes@, *node), m),
            is_row(*node) ==> meta_row(node_row(self.nodes@, *node), m),
    {
        let ghost n = self.nodes@;
        match node {
            Node::Var(_) => Meta { bound: 0, tv: true, rv: false, absent: false },
            Node::RowVar(_) => Meta { bound: 0, tv: false, rv: true, absent: false },
            Node::Bvar(k) => Meta { bound: *k as u64 + 1, tv: false, rv: false, absent: false },
            Node::Int | Node::Float | Node::Bool | Node::Unit | Node::String | Node::Empty => NONE,
            Node::Arrow(a, b) => {
                let x = self.meta(*a);
                let y = self.meta(*b);
                let m = join(x, y);
                proof {
                    lemma_lct_weaken(x.bound as nat, m.bound as nat, self.typ(*a));
                    lemma_lct_weaken(y.bound as nat, m.bound as nat, self.typ(*b));
                    let t = node_typ(n, *node);
                    if !m.tv {
                        assert(spec::ftv_typ(t) =~= Set::<nat>::empty());
                    }
                    if !m.rv {
                        assert(spec::frv_typ(t) =~= Set::<nat>::empty());
                    }
                    if !m.absent {
                        assert forall|d: spec::Denv| #[trigger] spec::nf_typ(d, t) == t by {
                            assert(spec::nf_typ(d, self.typ(*a)) == self.typ(*a));
                            assert(spec::nf_typ(d, self.typ(*b)) == self.typ(*b));
                        }
                    }
                }
                m
            },
            Node::Record(r) => {
                let m = self.meta(*r);
                proof {
                    let t = node_typ(n, *node);
                    if !m.absent {
                        assert forall|d: spec::Denv| #[trigger] spec::nf_typ(d, t) == t by {
                            assert(spec::nf_row(d, self.row(*r)) == self.row(*r));
                        }
                    }
                }
                m
            },
            Node::Grp(_, a) => {
                let m = self.meta(*a);
                proof {
                    let t = node_typ(n, *node);
                    if !m.absent {
                        assert forall|d: spec::Denv| #[trigger] spec::nf_typ(d, t) == t by {
                            assert(spec::nf_typ(d, self.typ(*a)) == self.typ(*a));
                        }
                    }
                }
                m
            },
            Node::Mu(b) => {
                let x = self.meta(*b);
                let m = Meta {
                    bound: if x.bound > 0 {
                        x.bound - 1
                    } else {
                        0
                    },
                    tv: x.tv,
                    rv: x.rv,
                    absent: false,
                };
                proof {
                    lemma_lct_weaken(x.bound as nat, m.bound as nat + 1, self.typ(*b));
                }
                m
            },
            Node::Ext(_, t, rest) => {
                let x = self.meta(*t);
                let y = self.meta(*rest);
                let m = join(x, y);
                proof {
                    lemma_lct_weaken(x.bound as nat, m.bound as nat, self.typ(*t));
                    lemma_lcr_weaken(y.bound as nat, m.bound as nat, self.row(*rest));
                    let r = node_row(n, *node);
                    if !m.tv {
                        assert(spec::ftv_row(r) =~= Set::<nat>::empty());
                    }
                    if !m.rv {
                        assert(spec::frv_row(r) =~= Set::<nat>::empty());
                    }
                    if !m.absent {
                        assert forall|d: spec::Denv| #[trigger] spec::nf_row(d, r) == r by {
                            assert(spec::nf_typ(d, self.typ(*t)) == self.typ(*t));
                            assert(spec::nf_row(d, self.row(*rest)) == self.row(*rest));
                        }
                    }
                }
                m
            },
            Node::Maybe(_, p, t, rest) => {
                let q = self.meta(*p);
                let x = self.meta(*t);
                let y = self.meta(*rest);
                let presence_is_absent = matches!(self.node(*p), Node::Bool);
                let joined = join(q, join(x, y));
                let m = Meta { absent: joined.absent || presence_is_absent, ..joined };
                proof {
                    lemma_lct_weaken(q.bound as nat, m.bound as nat, self.typ(*p));
                    lemma_lct_weaken(x.bound as nat, m.bound as nat, self.typ(*t));
                    lemma_lcr_weaken(y.bound as nat, m.bound as nat, self.row(*rest));
                    let r = node_row(n, *node);
                    if !m.tv {
                        assert(spec::ftv_row(r) =~= Set::<nat>::empty());
                    }
                    if !m.rv {
                        assert(spec::frv_row(r) =~= Set::<nat>::empty());
                    }
                    if !m.absent {
                        lemma_node(n, *p);
                        assert(!spec::is_abs(self.typ(*p)));
                        assert forall|d: spec::Denv| #[trigger] spec::nf_row(d, r) == r by {
                            assert(spec::nf_typ(d, self.typ(*p)) == self.typ(*p));
                            assert(spec::nf_typ(d, self.typ(*t)) == self.typ(*t));
                            assert(spec::nf_row(d, self.row(*rest)) == self.row(*rest));
                        }
                    }
                }
                m
            },
        }
    }

    /// Lists `node` at the next number.
    fn append(&mut self, node: Node) -> (r: Res<Id>)
        requires
            old(self).wf(),
            parts_ok(old(self).nodes@, node),
        ensures
            final(self).wf(),
            r is Err ==> final(self).nodes@ == old(self).nodes@,
            r is Ok ==> {
                &&& r->Ok_0 == old(self).nodes@.len()
                &&& final(self).nodes@ == old(self).nodes@.push(node)
                &&& final(self).grows(old(self))
                &&& r->Ok_0 < final(self).nodes@.len()
                &&& !is_row(node) ==> final(self).is_typ(r->Ok_0) && final(self).typ(r->Ok_0)
                    == node_typ(old(self).nodes@, node)
                &&& is_row(node) ==> final(self).is_row(r->Ok_0) && final(self).row(r->Ok_0)
                    == node_row(old(self).nodes@, node)
            },
    {
        if self.nodes.len() >= u32::MAX as usize {
            return full();
        }
        let id = self.nodes.len() as u32;
        let ghost before = self.nodes@;
        let meta = self.meta_of(&node);
        let k = key(&node);
        self.nodes.push(node);
        self.metas.push(meta);
        self.index.put(k.0, k.1, id);
        proof {
            let after = self.nodes@;
            assert(after == before.push(node));
            assert(after.take(id as int) =~= before);
            assert(wf_nodes(after)) by {
                assert forall|i: int| 0 <= i < after.len() implies parts_ok(
                    after.take(i),
                    #[trigger] after[i],
                ) by {
                    if i < before.len() {
                        assert(after.take(i) =~= before.take(i));
                        assert(after[i] == before[i]);
                    }
                }
            }
            lemma_extends(before, after);
            lemma_node(after, id);
            lemma_parts_extends(before, after, node);
            assert forall|i: int| 0 <= i < after.len() implies meta_ok(
                after,
                i,
                #[trigger] self.metas@[i],
            ) by {
                if i < before.len() {
                    assert(after[i] == before[i]);
                    assert(meta_ok(before, i, old(self).metas@[i]));
                    lemma_dec_extends(before, after, i as nat);
                }
            }
            lemma_memos_extend(*old(self), before, after);
        }
        Ok(id)
    }

    /// The number of `node`: the one it has, or the next.
    pub fn intern(&mut self, node: Node) -> (r: Res<Id>)
        requires
            old(self).wf(),
            parts_ok(old(self).nodes@, node),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok ==> {
                &&& r->Ok_0 < final(self).nodes@.len()
                &&& !is_row(node) ==> final(self).is_typ(r->Ok_0) && final(self).typ(r->Ok_0)
                    == node_typ(old(self).nodes@, node)
                &&& is_row(node) ==> final(self).is_row(r->Ok_0) && final(self).row(r->Ok_0)
                    == node_row(old(self).nodes@, node)
            },
    {
        let k = key(&node);
        match self.index.get(k.0, k.1) {
            Some(found) if (found as usize) < self.nodes.len() && node_eq(
                &self.nodes[found as usize],
                &node,
            ) => {
                proof {
                    lemma_node(self.nodes@, found);
                }
                Ok(found)
            },
            _ => self.append(node),
        }
    }

    /// The table a certificate carries, or an error when a node's part is not an earlier one of
    /// the sort its place asks for.
    pub fn load(nodes: &Vec<Node>) -> (r: Res<Table>)
        ensures
            r is Ok ==> r->Ok_0.wf() && r->Ok_0.nodes@ == nodes@,
    {
        let mut table = Table::new();
        let mut i = 0;
        while i < nodes.len()
            invariant
                i <= nodes.len(),
                table.wf(),
                table.nodes@ == nodes@.take(i as int),
            decreases nodes.len() - i,
        {
            if !table.parts_fit(&nodes[i]) {
                return fail(Rule::Vtyping, "a node of the type table names no earlier node of its sort");
            }
            table.append(nodes[i].clone())?;
            proof {
                assert(nodes@.take(i as int + 1) =~= nodes@.take(i as int).push(nodes@[i as int]));
            }
            i += 1;
        }
        proof {
            assert(nodes@.take(nodes@.len() as int) =~= nodes@);
        }
        Ok(table)
    }

    pub fn has_typ(&self, i: Id) -> (r: bool)
        ensures
            r == self.is_typ(i),
    {
        (i as usize) < self.nodes.len() && !is_row_tag(&self.nodes[i as usize])
    }

    pub fn has_row(&self, i: Id) -> (r: bool)
        ensures
            r == self.is_row(i),
    {
        (i as usize) < self.nodes.len() && is_row_tag(&self.nodes[i as usize])
    }

    fn parts_fit(&self, node: &Node) -> (r: bool)
        ensures
            r == parts_ok(self.nodes@, *node),
    {
        match node {
            Node::Arrow(a, b) => self.has_typ(*a) && self.has_typ(*b),
            Node::Record(r) => self.has_row(*r),
            Node::Mu(b) => self.has_typ(*b),
            Node::Grp(_, a) => self.has_typ(*a),
            Node::Ext(_, t, rest) => self.has_typ(*t) && self.has_row(*rest),
            Node::Maybe(_, p, t, rest) => self.has_typ(*p) && self.has_typ(*t) && self.has_row(*rest),
            _ => true,
        }
    }

    /// The number of the type `t`.
    pub fn of_typ(&mut self, t: &Typ) -> (r: Res<Id>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok ==> final(self).is_typ(r->Ok_0) && final(self).typ(r->Ok_0) == t@,
        decreases t,
    {
        match t {
            Typ::Int => self.intern(Node::Int),
            Typ::Float => self.intern(Node::Float),
            Typ::Bool => self.intern(Node::Bool),
            Typ::Unit => self.intern(Node::Unit),
            Typ::String => self.intern(Node::String),
            Typ::Var(a) => self.intern(Node::Var(*a)),
            Typ::Bvar(k) => self.intern(Node::Bvar(*k)),
            Typ::Arrow(a, b) => {
                let x = self.of_typ(a)?;
                let ghost mid = self.nodes@;
                let y = self.of_typ(b)?;
                proof {
                    lemma_extends(mid, self.nodes@);
                }
                self.intern(Node::Arrow(x, y))
            },
            Typ::Record(r) => {
                let x = self.of_row(r)?;
                self.intern(Node::Record(x))
            },
            Typ::Mu(b) => {
                let x = self.of_typ(b)?;
                self.intern(Node::Mu(x))
            },
            Typ::Grp(w, a) => {
                let x = self.of_typ(a)?;
                self.intern(Node::Grp(std::sync::Arc::clone(w), x))
            },
        }
    }

    /// The number of the row `r`.
    pub fn of_row(&mut self, row: &Row) -> (r: Res<Id>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok ==> final(self).is_row(r->Ok_0) && final(self).row(r->Ok_0) == row@,
        decreases row,
    {
        match row {
            Row::Empty => self.intern(Node::Empty),
            Row::Var(a) => self.intern(Node::RowVar(*a)),
            Row::Ext(l, t, rest) => {
                let x = self.of_typ(t)?;
                let ghost mid = self.nodes@;
                let y = self.of_row(rest)?;
                proof {
                    lemma_extends(mid, self.nodes@);
                }
                self.intern(Node::Ext(*l, x, y))
            },
            Row::Maybe(l, p, t, rest) => {
                let q = self.of_typ(p)?;
                let ghost first = self.nodes@;
                let x = self.of_typ(t)?;
                let ghost mid = self.nodes@;
                let y = self.of_row(rest)?;
                proof {
                    lemma_extends(first, mid);
                    lemma_extends(mid, self.nodes@);
                }
                self.intern(Node::Maybe(*l, q, x, y))
            },
        }
    }
}

fn is_row_tag(n: &Node) -> (r: bool)
    ensures
        r == is_row(*n),
{
    matches!(n, Node::Empty | Node::RowVar(_) | Node::Ext(..) | Node::Maybe(..))
}

pub proof fn lemma_parts_extends(old: Seq<Node>, new: Seq<Node>, node: Node)
    requires
        extends(old, new),
        parts_ok(old, node),
    ensures
        parts_ok(new, node),
        node_typ(new, node) == node_typ(old, node),
        node_row(new, node) == node_row(old, node),
{
    lemma_extends(old, new);
    match node {
        Node::Arrow(a, b) => {
            assert(new[a as int] == old[a as int]);
            assert(new[b as int] == old[b as int]);
        },
        Node::Record(a) | Node::Mu(a) | Node::Grp(_, a) => {
            assert(new[a as int] == old[a as int]);
        },
        Node::Ext(_, t, rest) => {
            assert(new[t as int] == old[t as int]);
            assert(new[rest as int] == old[rest as int]);
        },
        Node::Maybe(_, p, t, rest) => {
            assert(new[p as int] == old[p as int]);
            assert(new[t as int] == old[t as int]);
            assert(new[rest as int] == old[rest as int]);
        },
        _ => {},
    }
}

proof fn lemma_memos_extend(table: Table, old: Seq<Node>, new: Seq<Node>)
    requires
        extends(old, new),
        memo_ok(table.canon, old, canon_ft(), canon_fr()),
        unrolled_ok(table.unrolled, old),
        table.groups.ok(old),
    ensures
        memo_ok(table.canon, new, canon_ft(), canon_fr()),
        unrolled_ok(table.unrolled, new),
        table.groups.ok(new),
{
    broadcast use group_table;

    groups::lemma_groups_extend(table.groups, old, new);
    lemma_memo_extends(table.canon, old, new, canon_ft(), canon_fr());
    assert forall|a: u32, b: u32, v: u32| #[trigger] table.unrolled.has(a, b, v) implies typ_ok(
        new,
        a,
    ) && typ_ok(new, v) && spec::dec_typ(new, v as nat) == spec::open_typ(
        0,
        spec::STyp::Mu(Box::new(spec::dec_typ(new, a as nat))),
        spec::dec_typ(new, a as nat),
    ) by {
        assert(new[a as int] == old[a as int]);
        assert(new[v as int] == old[v as int]);
    }
}

pub type Res<T> = Result<T, CertError>;

fn full<T>() -> (r: Res<T>)
    ensures
        r is Err,
{
    fail(Rule::Vtyping, "the type table is full")
}

} // verus!
