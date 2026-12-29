//! Opening, instantiation and free variables, over numbers. A part an operation
//! cannot change is passed by, and each part is visited once.

#[cfg(verus_keep_ghost)]
use super::conv::lemma_kept;
use super::*;
use crate::check::{first_row, first_typ};
use crate::trusted::*;
use std::collections::BTreeSet;

verus! {

pub open spec fn open_ft(u: spec::STyp) -> spec_fn(u32, spec::STyp) -> spec::STyp {
    |k: u32, t: spec::STyp| spec::open_typ(k as nat, u, t)
}

pub open spec fn open_fr(u: spec::STyp) -> spec_fn(u32, spec::SRow) -> spec::SRow {
    |k: u32, r: spec::SRow| spec::open_row(k as nat, u, r)
}

/// Frame `k` of the walk down an arrow's results: a node, the substitution of its argument, and
/// as its result the next frame's node, or `at` under the last.
spec fn arrow(
    tab: Table,
    sc: Seq<(nat, spec::STyp)>,
    sr: Seq<(nat, spec::SRow)>,
    frames: Seq<(u32, u32)>,
    at: u32,
    k: int,
) -> bool {
    let (node, x) = frames[k];
    let next = if k + 1 < frames.len() {
        frames[k + 1].0
    } else {
        at
    };
    &&& tab.is_typ(node)
    &&& tab.is_typ(x)
    &&& tab.nodes@[node as int] matches Node::Arrow(a, b) && b == next && tab.typ(x) == spec::ap_typ(
        sc,
        sr,
        tab.typ(a),
    )
}

spec fn arrows(
    tab: Table,
    sc: Seq<(nat, spec::STyp)>,
    sr: Seq<(nat, spec::SRow)>,
    frames: Seq<(u32, u32)>,
    at: u32,
) -> bool {
    forall|k: int| 0 <= k < frames.len() ==> #[trigger] arrow(tab, sc, sr, frames, at, k)
}

proof fn lemma_arrows_grown(
    old: Table,
    new: Table,
    sc: Seq<(nat, spec::STyp)>,
    sr: Seq<(nat, spec::SRow)>,
    frames: Seq<(u32, u32)>,
    at: u32,
)
    requires
        old.wf(),
        new.wf(),
        new.grows(&old),
        arrows(old, sc, sr, frames, at),
    ensures
        arrows(new, sc, sr, frames, at),
{
    broadcast use group_table;

    assert forall|k: int| 0 <= k < frames.len() implies #[trigger] arrow(new, sc, sr, frames, at, k) by {
        assert(arrow(old, sc, sr, frames, at, k));
        let (node, x) = frames[k];
        lemma_node(old.nodes@, node);
        assert(new.nodes@[node as int] == old.nodes@[node as int]);
        assert(new.nodes@[x as int] == old.nodes@[x as int]);
    }
}

proof fn lemma_arrows_push(
    tab: Table,
    sc: Seq<(nat, spec::STyp)>,
    sr: Seq<(nat, spec::SRow)>,
    frames: Seq<(u32, u32)>,
    at: u32,
    x: u32,
    b: u32,
)
    requires
        arrows(tab, sc, sr, frames, at),
        tab.is_typ(at),
        tab.is_typ(x),
        tab.nodes@[at as int] matches Node::Arrow(a, c) && c == b && tab.typ(x) == spec::ap_typ(
            sc,
            sr,
            tab.typ(a),
        ),
    ensures
        arrows(tab, sc, sr, frames.push((at, x)), b),
{
    let more = frames.push((at, x));
    assert forall|k: int| 0 <= k < more.len() implies #[trigger] arrow(tab, sc, sr, more, b, k) by {
        if k < frames.len() {
            assert(arrow(tab, sc, sr, frames, at, k));
        }
    }
}

proof fn lemma_arrows_pop(
    tab: Table,
    sc: Seq<(nat, spec::STyp)>,
    sr: Seq<(nat, spec::SRow)>,
    frames: Seq<(u32, u32)>,
    at: u32,
)
    requires
        frames.len() > 0,
        arrows(tab, sc, sr, frames, at),
    ensures
        arrows(tab, sc, sr, frames.drop_last(), frames.last().0),
{
    let fewer = frames.drop_last();
    assert forall|k: int| 0 <= k < fewer.len() implies #[trigger] arrow(
        tab,
        sc,
        sr,
        fewer,
        frames.last().0,
        k,
    ) by {
        assert(arrow(tab, sc, sr, frames, at, k));
    }
}

/// Frame `k` of the walk down a row: a node, its substituted presence and type, and as its rest
/// the next frame's node, or `at` under the last. An entry without a presence has its type twice.
spec fn entry(
    tab: Table,
    sc: Seq<(nat, spec::STyp)>,
    sr: Seq<(nat, spec::SRow)>,
    frames: Seq<(u32, u32, u32)>,
    at: u32,
    k: int,
) -> bool {
    let (node, q, x) = frames[k];
    let next = if k + 1 < frames.len() {
        frames[k + 1].0
    } else {
        at
    };
    &&& tab.is_row(node)
    &&& tab.is_typ(q)
    &&& tab.is_typ(x)
    &&& match tab.nodes@[node as int] {
        Node::Ext(_, t, rest) => rest == next && tab.typ(x) == spec::ap_typ(sc, sr, tab.typ(t)),
        Node::Maybe(_, p, t, rest) => {
            &&& rest == next
            &&& tab.typ(q) == spec::ap_typ(sc, sr, tab.typ(p))
            &&& tab.typ(x) == spec::ap_typ(sc, sr, tab.typ(t))
        },
        _ => false,
    }
}

spec fn entries(
    tab: Table,
    sc: Seq<(nat, spec::STyp)>,
    sr: Seq<(nat, spec::SRow)>,
    frames: Seq<(u32, u32, u32)>,
    at: u32,
) -> bool {
    forall|k: int| 0 <= k < frames.len() ==> #[trigger] entry(tab, sc, sr, frames, at, k)
}

proof fn lemma_entries_grown(
    old: Table,
    new: Table,
    sc: Seq<(nat, spec::STyp)>,
    sr: Seq<(nat, spec::SRow)>,
    frames: Seq<(u32, u32, u32)>,
    at: u32,
)
    requires
        old.wf(),
        new.wf(),
        new.grows(&old),
        entries(old, sc, sr, frames, at),
    ensures
        entries(new, sc, sr, frames, at),
{
    broadcast use group_table;

    assert forall|k: int| 0 <= k < frames.len() implies #[trigger] entry(new, sc, sr, frames, at, k) by {
        assert(entry(old, sc, sr, frames, at, k));
        let (node, q, x) = frames[k];
        lemma_node(old.nodes@, node);
        assert(new.nodes@[node as int] == old.nodes@[node as int]);
        assert(new.nodes@[q as int] == old.nodes@[q as int]);
        assert(new.nodes@[x as int] == old.nodes@[x as int]);
    }
}

proof fn lemma_entries_push(
    tab: Table,
    sc: Seq<(nat, spec::STyp)>,
    sr: Seq<(nat, spec::SRow)>,
    frames: Seq<(u32, u32, u32)>,
    at: u32,
    q: u32,
    x: u32,
    next: u32,
)
    requires
        entries(tab, sc, sr, frames, at),
        entry(tab, sc, sr, seq![(at, q, x)], next, 0),
    ensures
        entries(tab, sc, sr, frames.push((at, q, x)), next),
{
    let more = frames.push((at, q, x));
    assert forall|k: int| 0 <= k < more.len() implies #[trigger] entry(tab, sc, sr, more, next, k) by {
        if k < frames.len() {
            assert(entry(tab, sc, sr, frames, at, k));
        }
    }
}

proof fn lemma_entries_pop(
    tab: Table,
    sc: Seq<(nat, spec::STyp)>,
    sr: Seq<(nat, spec::SRow)>,
    frames: Seq<(u32, u32, u32)>,
    at: u32,
)
    requires
        frames.len() > 0,
        entries(tab, sc, sr, frames, at),
    ensures
        entries(tab, sc, sr, frames.drop_last(), frames.last().0),
{
    let fewer = frames.drop_last();
    assert forall|k: int| 0 <= k < fewer.len() implies #[trigger] entry(
        tab,
        sc,
        sr,
        fewer,
        frames.last().0,
        k,
    ) by {
        assert(entry(tab, sc, sr, frames, at, k));
    }
}

/// The variables under number `i`, a type or a row.
spec fn under(tab: Table, rows: bool, i: u32) -> Set<nat> {
    if tab.is_typ(i) {
        vars(rows, tab.typ(i))
    } else {
        row_vars(rows, tab.row(i))
    }
}

/// A node whose last part may be as deep as it is long: an arrow's result, a row's rest.
spec fn is_spine(node: Node) -> bool {
    node is Arrow || node is Ext || node is Maybe
}

spec fn next_of(node: Node) -> u32 {
    match node {
        Node::Arrow(_, b) => b,
        Node::Ext(_, _, rest) => rest,
        Node::Maybe(_, _, _, rest) => rest,
        _ => 0,
    }
}

/// The variables under a spine node's other parts.
spec fn sides(tab: Table, rows: bool, i: u32) -> Set<nat> {
    match tab.nodes@[i as int] {
        Node::Arrow(a, _) => under(tab, rows, a),
        Node::Ext(_, t, _) => under(tab, rows, t),
        Node::Maybe(_, p, t, _) => under(tab, rows, p).union(under(tab, rows, t)),
        _ => Set::empty(),
    }
}

proof fn lemma_typ_or_row(tab: Table, rows: bool, i: u32)
    requires
        tab.wf(),
        i < tab.nodes@.len(),
    ensures
        tab.is_typ(i) || tab.is_row(i),
        tab.is_typ(i) ==> under(tab, rows, i) == vars(rows, tab.typ(i)),
        tab.is_row(i) ==> under(tab, rows, i) == row_vars(rows, tab.row(i)),
{
}

proof fn lemma_spine(tab: Table, rows: bool, i: u32)
    requires
        tab.wf(),
        i < tab.nodes@.len(),
        is_spine(tab.nodes@[i as int]),
    ensures
        next_of(tab.nodes@[i as int]) < i,
        under(tab, rows, i) == sides(tab, rows, i).union(
            under(tab, rows, next_of(tab.nodes@[i as int])),
        ),
{
    lemma_node(tab.nodes@, i);
    assert(under(tab, rows, i) =~= sides(tab, rows, i).union(
        under(tab, rows, next_of(tab.nodes@[i as int])),
    ));
}

/// Frame `k` of the walk down a spine: its other parts are done, and it leads to the next frame's
/// node, or `at` under the last.
spec fn descent(
    tab: Table,
    rows: bool,
    frames: Seq<u32>,
    at: u32,
    done: Set<nat>,
    k: int,
) -> bool {
    let node = frames[k];
    &&& node < tab.nodes@.len()
    &&& is_spine(tab.nodes@[node as int])
    &&& next_of(tab.nodes@[node as int]) == if k + 1 < frames.len() {
        frames[k + 1]
    } else {
        at
    }
    &&& sides(tab, rows, node).subset_of(done)
}

spec fn descends(tab: Table, rows: bool, frames: Seq<u32>, at: u32, done: Set<nat>) -> bool {
    forall|k: int| 0 <= k < frames.len() ==> #[trigger] descent(tab, rows, frames, at, done, k)
}

proof fn lemma_descends_grown(
    tab: Table,
    rows: bool,
    frames: Seq<u32>,
    at: u32,
    done: Set<nat>,
    more: Set<nat>,
)
    requires
        descends(tab, rows, frames, at, done),
        done.subset_of(more),
    ensures
        descends(tab, rows, frames, at, more),
{
    assert forall|k: int| 0 <= k < frames.len() implies #[trigger] descent(
        tab,
        rows,
        frames,
        at,
        more,
        k,
    ) by {
        assert(descent(tab, rows, frames, at, done, k));
    }
}

proof fn lemma_descends_push(
    tab: Table,
    rows: bool,
    frames: Seq<u32>,
    at: u32,
    next: u32,
    done: Set<nat>,
    more: Set<nat>,
)
    requires
        descends(tab, rows, frames, at, done),
        done.subset_of(more),
        at < tab.nodes@.len(),
        is_spine(tab.nodes@[at as int]),
        next_of(tab.nodes@[at as int]) == next,
        sides(tab, rows, at).subset_of(more),
    ensures
        descends(tab, rows, frames.push(at), next, more),
{
    let longer = frames.push(at);
    assert forall|k: int| 0 <= k < longer.len() implies #[trigger] descent(
        tab,
        rows,
        longer,
        next,
        more,
        k,
    ) by {
        if k < frames.len() {
            assert(descent(tab, rows, frames, at, done, k));
        }
    }
}

proof fn lemma_descends_pop(tab: Table, rows: bool, frames: Seq<u32>, at: u32, done: Set<nat>)
    requires
        frames.len() > 0,
        descends(tab, rows, frames, at, done),
    ensures
        descends(tab, rows, frames.drop_last(), frames.last(), done),
{
    let shorter = frames.drop_last();
    assert forall|k: int| 0 <= k < shorter.len() implies #[trigger] descent(
        tab,
        rows,
        shorter,
        frames.last(),
        done,
        k,
    ) by {
        assert(descent(tab, rows, frames, at, done, k));
    }
}

/// The instantiation `cs` of numbers, read over the table `n`.
pub open spec fn insts(n: Seq<Node>, cs: Seq<(u32, u32)>) -> Seq<(nat, spec::STyp)> {
    Seq::new(cs.len(), |i: int| (cs[i].0 as nat, spec::dec_typ(n, cs[i].1 as nat)))
}

pub open spec fn rinsts(n: Seq<Node>, cr: Seq<(u32, u32)>) -> Seq<(nat, spec::SRow)> {
    Seq::new(cr.len(), |i: int| (cr[i].0 as nat, spec::dec_row(n, cr[i].1 as nat)))
}

pub open spec fn insts_ok(n: Seq<Node>, cs: Seq<(u32, u32)>) -> bool {
    forall|i: int| 0 <= i < cs.len() ==> typ_ok(n, #[trigger] cs[i].1)
}

pub open spec fn rinsts_ok(n: Seq<Node>, cr: Seq<(u32, u32)>) -> bool {
    forall|i: int| 0 <= i < cr.len() ==> row_ok(n, #[trigger] cr[i].1)
}

pub proof fn lemma_insts_extends(
    old: Seq<Node>,
    new: Seq<Node>,
    cs: Seq<(u32, u32)>,
    cr: Seq<(u32, u32)>,
)
    requires
        extends(old, new),
        insts_ok(old, cs),
        rinsts_ok(old, cr),
    ensures
        insts_ok(new, cs),
        rinsts_ok(new, cr),
        insts(new, cs) == insts(old, cs),
        rinsts(new, cr) == rinsts(old, cr),
{
    broadcast use group_table;

    assert forall|i: int| 0 <= i < cs.len() implies typ_ok(new, #[trigger] cs[i].1) by {
        assert(typ_ok(old, cs[i].1));
        assert(new[cs[i].1 as int] == old[cs[i].1 as int]);
    }
    assert forall|i: int| 0 <= i < cr.len() implies row_ok(new, #[trigger] cr[i].1) by {
        assert(row_ok(old, cr[i].1));
        assert(new[cr[i].1 as int] == old[cr[i].1 as int]);
    }
    assert(insts(new, cs) =~= insts(old, cs)) by {
        assert forall|i: int| 0 <= i < cs.len() implies insts(new, cs)[i] == insts(old, cs)[i] by {
            assert(typ_ok(old, cs[i].1));
        }
    }
    assert(rinsts(new, cr) =~= rinsts(old, cr)) by {
        assert forall|i: int| 0 <= i < cr.len() implies rinsts(new, cr)[i] == rinsts(old, cr)[i] by {
            assert(row_ok(old, cr[i].1));
        }
    }
}

/// Opening a type with no index from `k` on changes nothing.
pub proof fn lemma_open_closed(k: nat, u: spec::STyp, t: spec::STyp)
    requires
        spec::lct(k, t),
    ensures
        spec::open_typ(k, u, t) == t,
    decreases t,
{
    match t {
        spec::STyp::Arrow(a, b) => {
            lemma_open_closed(k, u, *a);
            lemma_open_closed(k, u, *b);
        },
        spec::STyp::Record(r) => lemma_open_row_closed(k, u, *r),
        spec::STyp::Mu(b) => lemma_open_closed(k + 1, u, *b),
        spec::STyp::Grp(_, a) => lemma_open_closed(k, u, *a),
        _ => {},
    }
}

pub proof fn lemma_open_row_closed(k: nat, u: spec::STyp, r: spec::SRow)
    requires
        spec::lcr(k, r),
    ensures
        spec::open_row(k, u, r) == r,
    decreases r,
{
    match r {
        spec::SRow::Ext(_, t, rest) => {
            lemma_open_closed(k, u, *t);
            lemma_open_row_closed(k, u, *rest);
        },
        spec::SRow::Maybe(_, p, t, rest) => {
            lemma_open_closed(k, u, *p);
            lemma_open_closed(k, u, *t);
            lemma_open_row_closed(k, u, *rest);
        },
        _ => {},
    }
}

proof fn lemma_union_empty(a: Set<nat>, b: Set<nat>)
    requires
        a.union(b) == Set::<nat>::empty(),
    ensures
        a == Set::<nat>::empty(),
        b == Set::<nat>::empty(),
{
    assert forall|x: nat| !a.contains(x) && !b.contains(x) by {
        assert(!a.union(b).contains(x));
    }
    assert(a =~= Set::<nat>::empty());
    assert(b =~= Set::<nat>::empty());
}

/// Instantiating a type with no variable changes nothing.
pub proof fn lemma_ap_ground(cs: Seq<(nat, spec::STyp)>, cr: Seq<(nat, spec::SRow)>, t: spec::STyp)
    requires
        spec::ftv_typ(t) == Set::<nat>::empty(),
        spec::frv_typ(t) == Set::<nat>::empty(),
    ensures
        spec::ap_typ(cs, cr, t) == t,
    decreases t,
{
    match t {
        spec::STyp::Arrow(a, b) => {
            lemma_union_empty(spec::ftv_typ(*a), spec::ftv_typ(*b));
            lemma_union_empty(spec::frv_typ(*a), spec::frv_typ(*b));
            lemma_ap_ground(cs, cr, *a);
            lemma_ap_ground(cs, cr, *b);
        },
        spec::STyp::Record(r) => lemma_ap_row_ground(cs, cr, *r),
        spec::STyp::Var(a) => {
            assert(Set::<nat>::empty().insert(a).contains(a));
        },
        spec::STyp::Mu(b) => lemma_ap_ground(cs, cr, *b),
        spec::STyp::Grp(_, a) => lemma_ap_ground(cs, cr, *a),
        _ => {},
    }
}

pub proof fn lemma_ap_row_ground(
    cs: Seq<(nat, spec::STyp)>,
    cr: Seq<(nat, spec::SRow)>,
    r: spec::SRow,
)
    requires
        spec::ftv_row(r) == Set::<nat>::empty(),
        spec::frv_row(r) == Set::<nat>::empty(),
    ensures
        spec::ap_row(cs, cr, r) == r,
    decreases r,
{
    match r {
        spec::SRow::Var(s) => {
            assert(Set::<nat>::empty().insert(s).contains(s));
        },
        spec::SRow::Ext(_, t, rest) => {
            lemma_union_empty(spec::ftv_typ(*t), spec::ftv_row(*rest));
            lemma_union_empty(spec::frv_typ(*t), spec::frv_row(*rest));
            lemma_ap_ground(cs, cr, *t);
            lemma_ap_row_ground(cs, cr, *rest);
        },
        spec::SRow::Maybe(_, p, t, rest) => {
            lemma_union_empty(spec::ftv_typ(*p).union(spec::ftv_typ(*t)), spec::ftv_row(*rest));
            lemma_union_empty(spec::ftv_typ(*p), spec::ftv_typ(*t));
            lemma_union_empty(spec::frv_typ(*p).union(spec::frv_typ(*t)), spec::frv_row(*rest));
            lemma_union_empty(spec::frv_typ(*p), spec::frv_typ(*t));
            lemma_ap_ground(cs, cr, *p);
            lemma_ap_ground(cs, cr, *t);
            lemma_ap_row_ground(cs, cr, *rest);
        },
        _ => {},
    }
}

/// Instantiating no variable changes nothing.
proof fn lemma_ap_none(t: spec::STyp)
    ensures
        spec::ap_typ(Seq::empty(), Seq::empty(), t) == t,
    decreases t,
{
    match t {
        spec::STyp::Arrow(a, b) => {
            lemma_ap_none(*a);
            lemma_ap_none(*b);
        },
        spec::STyp::Record(r) => lemma_ap_row_none(*r),
        spec::STyp::Mu(b) => lemma_ap_none(*b),
        spec::STyp::Grp(_, a) => lemma_ap_none(*a),
        _ => {},
    }
}

proof fn lemma_ap_row_none(r: spec::SRow)
    ensures
        spec::ap_row(Seq::empty(), Seq::empty(), r) == r,
    decreases r,
{
    match r {
        spec::SRow::Ext(_, t, rest) => {
            lemma_ap_none(*t);
            lemma_ap_row_none(*rest);
        },
        spec::SRow::Maybe(_, p, t, rest) => {
            lemma_ap_none(*p);
            lemma_ap_none(*t);
            lemma_ap_row_none(*rest);
        },
        _ => {},
    }
}

/// The type or row variables of a type or of a row.
pub open spec fn vars(rows: bool, t: spec::STyp) -> Set<nat> {
    if rows {
        spec::frv_typ(t)
    } else {
        spec::ftv_typ(t)
    }
}

pub open spec fn row_vars(rows: bool, r: spec::SRow) -> Set<nat> {
    if rows {
        spec::frv_row(r)
    } else {
        spec::ftv_row(r)
    }
}

/// The variables of every number a walk has finished are in `out`.
pub open spec fn covered(seen: PairMap, n: Seq<Node>, rows: bool, out: Set<nat>) -> bool {
    forall|a: u32, b: u32, v: u32| #[trigger]
        seen.has(a, b, v) ==> a < n.len() && (typ_ok(n, a) ==> vars(
            rows,
            spec::dec_typ(n, a as nat),
        ).subset_of(out)) && (row_ok(n, a) ==> row_vars(
            rows,
            spec::dec_row(n, a as nat),
        ).subset_of(out))
}

impl Table {
    /// `mu` unrolled once.
    pub fn unroll(&mut self, mu: Id) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_typ(mu),
            old(self).typ(mu) is Mu,
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok ==> final(self).is_typ(r->Ok_0) && final(self).typ(r->Ok_0) == spec::open_typ(
                0,
                old(self).typ(mu),
                *old(self).typ(mu)->Mu_0,
            ),
    {
        broadcast use group_table;

        let body = match self.node(mu) {
            Node::Mu(b) => *b,
            _ => {
                return full();
            },
        };
        if let Some(known) = self.unrolled.get(body, 0) {
            return Ok(known);
        }
        let ghost u = self.typ(mu);
        let ghost before = self.nodes@;
        let mut memo = PairMap::new();
        let r = self.open(mu, 0, body, &mut memo)?;
        proof {
            assert(self.nodes@[body as int] == before[body as int]);
        }
        self.unrolled.put(body, 0, r);
        proof {
            let n = self.nodes@;
            assert forall|a: u32, b: u32, v: u32| #[trigger] self.unrolled.has(a, b, v) implies typ_ok(
                n,
                a,
            ) && typ_ok(n, v) && spec::dec_typ(n, v as nat) == spec::open_typ(
                0,
                spec::STyp::Mu(Box::new(spec::dec_typ(n, a as nat))),
                spec::dec_typ(n, a as nat),
            ) by {}
        }
        Ok(r)
    }

    /// `open_typ k u`, where `mu` is the number of `u`.
    fn open(
        &mut self,
        mu: Id,
        k: u32,
        i: Id,
        memo: &mut PairMap,
    ) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_typ(mu),
            old(self).is_typ(i),
            memo_ok(*old(memo), old(self).nodes@, open_ft(old(self).typ(mu)), open_fr(old(self).typ(mu))),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            memo_ok(*final(memo), final(self).nodes@, open_ft(old(self).typ(mu)), open_fr(old(self).typ(mu))),
            r is Ok ==> final(self).is_typ(r->Ok_0) && final(self).typ(r->Ok_0) == spec::open_typ(
                k as nat,
                old(self).typ(mu),
                old(self).typ(i),
            ),
        decreases i,
    {
        let ghost u = self.typ(mu);
        broadcast use group_table;

        let meta = self.meta(i);
        if meta.bound <= k as u64 {
            proof {
                lemma_lct_weaken(meta.bound as nat, k as nat, self.typ(i));
                lemma_open_closed(k as nat, u, self.typ(i));
                lemma_memo_extends(*memo, self.nodes@, self.nodes@, open_ft(u), open_fr(u));
            }
            return Ok(i);
        }
        if let Some(known) = memo.get(i, k) {
            proof {
                assert(rewritten(
                    self.nodes@,
                    i,
                    known,
                    |t: spec::STyp| open_ft(u)(k, t),
                    |r: spec::SRow| open_fr(u)(k, r),
                ));
            }
            return Ok(known);
        }
        let ghost before = self.nodes@;
        let r = match self.node(i).clone() {
            Node::Bvar(n) => if n < k {
                i
            } else if n == k {
                mu
            } else {
                self.intern(Node::Bvar(n - 1))?
            },
            Node::Arrow(a, b) => {
                let x = self.open(mu, k, a, memo)?;
                let y = self.open(mu, k, b, memo)?;
                self.intern(Node::Arrow(x, y))?
            },
            Node::Record(a) => {
                let x = self.open_row(mu, k, a, memo)?;
                self.intern(Node::Record(x))?
            },
            Node::Mu(a) => {
                if k == u32::MAX {
                    return full();
                }
                let x = self.open(mu, k + 1, a, memo)?;
                self.intern(Node::Mu(x))?
            },
            Node::Grp(w, a) => {
                let x = self.open(mu, k, a, memo)?;
                self.intern(Node::Grp(w, x))?
            },
            _ => i,
        };
        proof {
            assert(self.nodes@[i as int] == before[i as int]);
            assert(self.nodes@[mu as int] == old(self).nodes@[mu as int]);
        }
        if !self.is_leaf(i) {
            let ghost prior = *memo;
            memo.put(i, k, r);
            proof {
                lemma_kept(prior, *memo, self.nodes@, i, k, r, open_ft(u), open_fr(u));
            }
        }
        Ok(r)
    }

    fn open_row(
        &mut self,
        mu: Id,
        k: u32,
        i: Id,
        memo: &mut PairMap,
    ) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_typ(mu),
            old(self).is_row(i),
            memo_ok(*old(memo), old(self).nodes@, open_ft(old(self).typ(mu)), open_fr(old(self).typ(mu))),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            memo_ok(*final(memo), final(self).nodes@, open_ft(old(self).typ(mu)), open_fr(old(self).typ(mu))),
            r is Ok ==> final(self).is_row(r->Ok_0) && final(self).row(r->Ok_0) == spec::open_row(
                k as nat,
                old(self).typ(mu),
                old(self).row(i),
            ),
        decreases i,
    {
        let ghost u = self.typ(mu);
        broadcast use group_table;

        let meta = self.meta(i);
        if meta.bound <= k as u64 {
            proof {
                lemma_lcr_weaken(meta.bound as nat, k as nat, self.row(i));
                lemma_open_row_closed(k as nat, u, self.row(i));
                lemma_memo_extends(*memo, self.nodes@, self.nodes@, open_ft(u), open_fr(u));
            }
            return Ok(i);
        }
        if let Some(known) = memo.get(i, k) {
            proof {
                assert(rewritten(
                    self.nodes@,
                    i,
                    known,
                    |t: spec::STyp| open_ft(u)(k, t),
                    |r: spec::SRow| open_fr(u)(k, r),
                ));
            }
            return Ok(known);
        }
        let ghost before = self.nodes@;
        let r = match self.node(i).clone() {
            Node::Ext(l, t, rest) => {
                let x = self.open(mu, k, t, memo)?;
                let y = self.open_row(mu, k, rest, memo)?;
                self.intern(Node::Ext(l, x, y))?
            },
            Node::Maybe(l, p, t, rest) => {
                let q = self.open(mu, k, p, memo)?;
                let x = self.open(mu, k, t, memo)?;
                let y = self.open_row(mu, k, rest, memo)?;
                self.intern(Node::Maybe(l, q, x, y))?
            },
            _ => i,
        };
        proof {
            assert(self.nodes@[i as int] == before[i as int]);
            assert(self.nodes@[mu as int] == old(self).nodes@[mu as int]);
        }
        if !self.is_leaf(i) {
            let ghost prior = *memo;
            memo.put(i, k, r);
            proof {
                lemma_kept(prior, *memo, self.nodes@, i, k, r, open_ft(u), open_fr(u));
            }
        }
        Ok(r)
    }

    /// Simultaneous substitution of the instantiation `cs`, `cr` (the first entry for a variable
    /// wins; other variables stay).
    pub fn ap(&mut self, cs: &Vec<(Atom, Id)>, cr: &Vec<(Atom, Id)>, i: Id) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_typ(i),
            insts_ok(old(self).nodes@, cs@),
            rinsts_ok(old(self).nodes@, cr@),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok ==> final(self).is_typ(r->Ok_0) && final(self).typ(r->Ok_0) == spec::ap_typ(
                insts(old(self).nodes@, cs@),
                rinsts(old(self).nodes@, cr@),
                old(self).typ(i),
            ),
    {
        broadcast use group_table;

        // A member's use of its own group instantiates nothing, and the walk below would read the
        // whole group's row to find that out.
        if cs.is_empty() && cr.is_empty() {
            proof {
                assert(insts(self.nodes@, cs@) =~= Seq::empty());
                assert(rinsts(self.nodes@, cr@) =~= Seq::empty());
                lemma_ap_none(self.typ(i));
            }
            return Ok(i);
        }
        let mut memo = PairMap::new();
        self.ap_in(cs, cr, i, &mut memo)
    }

    fn ap_in(
        &mut self,
        cs: &Vec<(Atom, Id)>,
        cr: &Vec<(Atom, Id)>,
        i: Id,
        memo: &mut PairMap,
    ) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_typ(i),
            insts_ok(old(self).nodes@, cs@),
            rinsts_ok(old(self).nodes@, cr@),
            memo_ok(*old(memo), old(self).nodes@, ap_ft(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@)), ap_fr(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@))),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            memo_ok(*final(memo), final(self).nodes@, ap_ft(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@)), ap_fr(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@))),
            insts_ok(final(self).nodes@, cs@),
            rinsts_ok(final(self).nodes@, cr@),
            insts(final(self).nodes@, cs@) == insts(old(self).nodes@, cs@),
            rinsts(final(self).nodes@, cr@) == rinsts(old(self).nodes@, cr@),
            r is Ok ==> final(self).is_typ(r->Ok_0) && final(self).typ(r->Ok_0) == spec::ap_typ(
                insts(old(self).nodes@, cs@),
                rinsts(old(self).nodes@, cr@),
                old(self).typ(i),
            ),
        decreases i, 1nat,
    {
        let ghost sc = insts(self.nodes@, cs@);
        let ghost sr = rinsts(self.nodes@, cr@);
        broadcast use group_table;

        let meta = self.meta(i);
        if !meta.tv && !meta.rv {
            proof {
                lemma_ap_ground(sc, sr, self.typ(i));
                lemma_memo_extends(*memo, self.nodes@, self.nodes@, ap_ft(sc, sr), ap_fr(sc, sr));
            }
            return Ok(i);
        }
        if let Some(known) = memo.get(i, 0) {
            proof {
                assert(rewritten(
                    self.nodes@,
                    i,
                    known,
                    |t: spec::STyp| ap_ft(sc, sr)(0, t),
                    |r: spec::SRow| ap_fr(sc, sr)(0, r),
                ));
            }
            return Ok(known);
        }
        let ghost before = self.nodes@;
        let r = match self.node(i).clone() {
            Node::Var(a) => match first_typ(cs, a, Ghost(self.nodes@)) {
                Some(t) => t,
                None => i,
            },
            Node::Arrow(..) => return self.ap_arrows(cs, cr, i, memo),
            Node::Record(a) => {
                let x = self.ap_row_in(cs, cr, a, memo)?;
                self.intern(Node::Record(x))?
            },
            Node::Mu(a) => {
                let x = self.ap_in(cs, cr, a, memo)?;
                self.intern(Node::Mu(x))?
            },
            Node::Grp(w, a) => {
                let x = self.ap_in(cs, cr, a, memo)?;
                self.intern(Node::Grp(w, x))?
            },
            _ => i,
        };
        proof {
            assert(self.nodes@[i as int] == before[i as int]);
            lemma_insts_extends(old(self).nodes@, self.nodes@, cs@, cr@);
        }
        if !self.is_leaf(i) {
            let ghost prior = *memo;
            memo.put(i, 0, r);
            proof {
                lemma_kept(prior, *memo, self.nodes@, i, 0, r, ap_ft(sc, sr), ap_fr(sc, sr));
            }
        }
        Ok(r)
    }

    /// `ap_in` for an arrow. A function of many parameters is an arrow as deep as they are many,
    /// so the walk loops down the results and keeps each node with its substituted argument.
    fn ap_arrows(
        &mut self,
        cs: &Vec<(Atom, Id)>,
        cr: &Vec<(Atom, Id)>,
        i: Id,
        memo: &mut PairMap,
    ) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_typ(i),
            old(self).nodes@[i as int] is Arrow,
            insts_ok(old(self).nodes@, cs@),
            rinsts_ok(old(self).nodes@, cr@),
            memo_ok(*old(memo), old(self).nodes@, ap_ft(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@)), ap_fr(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@))),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            memo_ok(*final(memo), final(self).nodes@, ap_ft(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@)), ap_fr(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@))),
            insts_ok(final(self).nodes@, cs@),
            rinsts_ok(final(self).nodes@, cr@),
            insts(final(self).nodes@, cs@) == insts(old(self).nodes@, cs@),
            rinsts(final(self).nodes@, cr@) == rinsts(old(self).nodes@, cr@),
            r is Ok ==> final(self).is_typ(r->Ok_0) && final(self).typ(r->Ok_0) == spec::ap_typ(
                insts(old(self).nodes@, cs@),
                rinsts(old(self).nodes@, cr@),
                old(self).typ(i),
            ),
        decreases i, 0nat,
    {
        let ghost sc = insts(self.nodes@, cs@);
        let ghost sr = rinsts(self.nodes@, cr@);
        broadcast use group_table;

        let mut frames: Vec<(Id, Id)> = Vec::new();
        let mut at = i;
        loop
            invariant
                self.wf(),
                self.grows(old(self)),
                memo_ok(*memo, self.nodes@, ap_ft(sc, sr), ap_fr(sc, sr)),
                insts_ok(self.nodes@, cs@),
                rinsts_ok(self.nodes@, cr@),
                insts(self.nodes@, cs@) == sc,
                rinsts(self.nodes@, cr@) == sr,
                sc == insts(old(self).nodes@, cs@),
                sr == rinsts(old(self).nodes@, cr@),
                self.is_typ(at),
                at <= i,
                frames.len() == 0 ==> at == i && self.nodes@[at as int] is Arrow,
                frames.len() > 0 ==> at < i && frames@[0].0 == i,
                arrows(*self, sc, sr, frames@, at),
            ensures
                frames.len() > 0,
            decreases at,
        {
            broadcast use group_table;

            let ghost before = *self;
            let ghost held = frames@;
            if !frames.is_empty() {
                let meta = self.meta(at);
                if !meta.tv && !meta.rv || memo.get(at, 0).is_some() {
                    break;
                }
            }
            let &Node::Arrow(a, b) = self.node(at) else {
                break;
            };
            let x = self.ap_in(cs, cr, a, memo)?;
            proof {
                broadcast use group_table;

                assert(self.typ(a) == before.typ(a));
                lemma_insts_extends(before.nodes@, self.nodes@, cs@, cr@);
                lemma_arrows_grown(before, *self, sc, sr, held, at);
                lemma_node(before.nodes@, at);
                assert(self.nodes@[at as int] == before.nodes@[at as int]);
                assert(self.nodes@[a as int] == before.nodes@[a as int]);
                lemma_arrows_push(*self, sc, sr, held, at, x, b);
            }
            frames.push((at, x));
            at = b;
        }
        let ghost before = *self;
        let ghost held = frames@;
        let mut out = self.ap_in(cs, cr, at, memo)?;
        let ghost mut under = at;
        proof {
            lemma_insts_extends(before.nodes@, self.nodes@, cs@, cr@);
            lemma_arrows_grown(before, *self, sc, sr, held, at);
        }
        while !frames.is_empty()
            invariant
                self.wf(),
                self.grows(old(self)),
                memo_ok(*memo, self.nodes@, ap_ft(sc, sr), ap_fr(sc, sr)),
                insts_ok(self.nodes@, cs@),
                rinsts_ok(self.nodes@, cr@),
                insts(self.nodes@, cs@) == sc,
                rinsts(self.nodes@, cr@) == sr,
                sc == insts(old(self).nodes@, cs@),
                sr == rinsts(old(self).nodes@, cr@),
                self.is_typ(under),
                self.is_typ(out),
                self.typ(out) == spec::ap_typ(sc, sr, self.typ(under)),
                arrows(*self, sc, sr, frames@, under),
                frames.len() > 0 ==> frames@[0].0 == i,
                frames.len() == 0 ==> under == i,
            ensures
                frames.len() == 0,
            decreases frames.len(),
        {
            broadcast use group_table;

            let ghost before = *self;
            let ghost held = frames@;
            let Some((node, x)) = frames.pop() else {
                break;
            };
            proof {
                assert(arrow(before, sc, sr, held, under, held.len() - 1));
                lemma_node(before.nodes@, node);
            }
            proof {
                lemma_memo_extends(*memo, before.nodes@, before.nodes@, ap_ft(sc, sr), ap_fr(sc, sr));
            }
            let joined = self.intern(Node::Arrow(x, out));
            proof {
                lemma_memo_extends(*memo, before.nodes@, self.nodes@, ap_ft(sc, sr), ap_fr(sc, sr));
                lemma_insts_extends(before.nodes@, self.nodes@, cs@, cr@);
            }
            let joined = joined?;
            proof {
                lemma_insts_extends(before.nodes@, self.nodes@, cs@, cr@);
                lemma_arrows_grown(before, *self, sc, sr, held, under);
                lemma_arrows_pop(*self, sc, sr, held, under);
                assert(self.nodes@[node as int] == before.nodes@[node as int]);
                assert(self.nodes@[under as int] == before.nodes@[under as int]);
                assert(self.nodes@[x as int] == before.nodes@[x as int]);
                assert(self.nodes@[out as int] == before.nodes@[out as int]);
                lemma_node(self.nodes@, node);
                assert(self.typ(joined) == spec::ap_typ(sc, sr, self.typ(node)));
            }
            if !self.is_leaf(node) {
                let ghost prior = *memo;
                memo.put(node, 0, joined);
                proof {
                    lemma_kept(prior, *memo, self.nodes@, node, 0, joined, ap_ft(sc, sr), ap_fr(sc, sr));
                }
            }
            out = joined;
            proof {
                under = node;
            }
        }
        Ok(out)
    }

    /// What the walk down a row makes of `at` when it goes no further.
    fn ap_row_end(
        &self,
        cr: &Vec<(Atom, Id)>,
        at: Id,
        memo: &PairMap,
        Ghost(cs): Ghost<Seq<(u32, u32)>>,
    ) -> (r: Option<Id>)
        requires
            self.wf(),
            self.is_row(at),
            rinsts_ok(self.nodes@, cr@),
            memo_ok(*memo, self.nodes@, ap_ft(insts(self.nodes@, cs), rinsts(self.nodes@, cr@)), ap_fr(insts(self.nodes@, cs), rinsts(self.nodes@, cr@))),
        ensures
            match r {
                Some(end) => self.is_row(end) && self.row(end) == spec::ap_row(
                    insts(self.nodes@, cs),
                    rinsts(self.nodes@, cr@),
                    self.row(at),
                ),
                None => self.nodes@[at as int] is Ext || self.nodes@[at as int] is Maybe,
            },
    {
        let ghost sc = insts(self.nodes@, cs);
        let ghost sr = rinsts(self.nodes@, cr@);
        broadcast use group_table;

        let meta = self.meta(at);
        if !meta.tv && !meta.rv {
            proof {
                lemma_ap_row_ground(sc, sr, self.row(at));
            }
            return Some(at);
        }
        if let Some(known) = memo.get(at, 0) {
            proof {
                assert(rewritten(
                    self.nodes@,
                    at,
                    known,
                    |t: spec::STyp| ap_ft(sc, sr)(0, t),
                    |r: spec::SRow| ap_fr(sc, sr)(0, r),
                ));
            }
            return Some(known);
        }
        proof {
            lemma_node(self.nodes@, at);
        }
        match *self.node(at) {
            Node::Ext(..) | Node::Maybe(..) => None,
            Node::RowVar(a) => match first_row(cr, a, Ghost(self.nodes@)) {
                Some(row) => Some(row),
                None => Some(at),
            },
            _ => Some(at),
        }
    }

    /// `ap_in` for a row. A group of functions is a row with an entry for each, so the walk
    /// loops down the rests and keeps each node with its substituted parts.
    fn ap_row_in(
        &mut self,
        cs: &Vec<(Atom, Id)>,
        cr: &Vec<(Atom, Id)>,
        i: Id,
        memo: &mut PairMap,
    ) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_row(i),
            insts_ok(old(self).nodes@, cs@),
            rinsts_ok(old(self).nodes@, cr@),
            memo_ok(*old(memo), old(self).nodes@, ap_ft(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@)), ap_fr(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@))),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            memo_ok(*final(memo), final(self).nodes@, ap_ft(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@)), ap_fr(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@))),
            insts_ok(final(self).nodes@, cs@),
            rinsts_ok(final(self).nodes@, cr@),
            insts(final(self).nodes@, cs@) == insts(old(self).nodes@, cs@),
            rinsts(final(self).nodes@, cr@) == rinsts(old(self).nodes@, cr@),
            r is Ok ==> final(self).is_row(r->Ok_0) && final(self).row(r->Ok_0) == spec::ap_row(
                insts(old(self).nodes@, cs@),
                rinsts(old(self).nodes@, cr@),
                old(self).row(i),
            ),
        decreases i, 1nat,
    {
        let ghost sc = insts(self.nodes@, cs@);
        let ghost sr = rinsts(self.nodes@, cr@);
        broadcast use group_table;

        let mut frames: Vec<(Id, Id, Id)> = Vec::new();
        let mut at = i;
        let mut end = self.ap_row_end(cr, at, memo, Ghost(cs@));
        while end.is_none()
            invariant
                self.wf(),
                self.grows(old(self)),
                memo_ok(*memo, self.nodes@, ap_ft(sc, sr), ap_fr(sc, sr)),
                insts_ok(self.nodes@, cs@),
                rinsts_ok(self.nodes@, cr@),
                insts(self.nodes@, cs@) == sc,
                rinsts(self.nodes@, cr@) == sr,
                sc == insts(old(self).nodes@, cs@),
                sr == rinsts(old(self).nodes@, cr@),
                self.is_row(at),
                entries(*self, sc, sr, frames@, at),
                at <= i,
                frames.len() == 0 ==> at == i,
                frames.len() > 0 ==> frames@[0].0 == i,
                match end {
                    Some(e) => self.is_row(e) && self.row(e) == spec::ap_row(sc, sr, self.row(at)),
                    None => self.nodes@[at as int] is Ext || self.nodes@[at as int] is Maybe,
                },
            decreases at, (if end is None { 1nat } else { 0nat }),
        {
            broadcast use group_table;

            let ghost before = *self;
            let ghost held = frames@;
            proof {
                lemma_node(self.nodes@, at);
            }
            let (q, x, rest) = match *self.node(at) {
                Node::Ext(_, t, rest) => {
                    let x = self.ap_in(cs, cr, t, memo)?;
                    (x, x, rest)
                },
                Node::Maybe(_, p, t, rest) => {
                    let q = self.ap_in(cs, cr, p, memo)?;
                    let ghost mid = *self;
                    let x = self.ap_in(cs, cr, t, memo)?;
                    proof {
                        assert(self.nodes@[q as int] == mid.nodes@[q as int]);
                        assert(before.nodes@[t as int] == mid.nodes@[t as int]);
                    }
                    (q, x, rest)
                },
                _ => return full(),
            };
            proof {
                lemma_insts_extends(before.nodes@, self.nodes@, cs@, cr@);
                lemma_entries_grown(before, *self, sc, sr, held, at);
                assert(self.nodes@[at as int] == before.nodes@[at as int]);
                lemma_entries_push(*self, sc, sr, held, at, q, x, rest);
            }
            frames.push((at, q, x));
            at = rest;
            end = self.ap_row_end(cr, at, memo, Ghost(cs@));
        }
        let Some(mut out) = end else {
            return full();
        };
        let ghost mut under = at;
        while !frames.is_empty()
            invariant
                self.wf(),
                self.grows(old(self)),
                memo_ok(*memo, self.nodes@, ap_ft(sc, sr), ap_fr(sc, sr)),
                insts_ok(self.nodes@, cs@),
                rinsts_ok(self.nodes@, cr@),
                insts(self.nodes@, cs@) == sc,
                rinsts(self.nodes@, cr@) == sr,
                sc == insts(old(self).nodes@, cs@),
                sr == rinsts(old(self).nodes@, cr@),
                self.is_row(under),
                self.is_row(out),
                self.row(out) == spec::ap_row(sc, sr, self.row(under)),
                entries(*self, sc, sr, frames@, under),
                frames.len() > 0 ==> frames@[0].0 == i,
                frames.len() == 0 ==> under == i,
            ensures
                frames.len() == 0,
            decreases frames.len(),
        {
            broadcast use group_table;

            let ghost before = *self;
            let ghost held = frames@;
            let Some((node, q, x)) = frames.pop() else {
                break;
            };
            proof {
                assert(before.is_row(out));
                assert(entry(before, sc, sr, held, under, held.len() - 1));
                lemma_node(before.nodes@, node);
                lemma_memo_extends(*memo, before.nodes@, before.nodes@, ap_ft(sc, sr), ap_fr(sc, sr));
            }
            let joined = match self.node(node).clone() {
                Node::Ext(l, _, _) => self.intern(Node::Ext(l, x, out)),
                Node::Maybe(l, _, _, _) => self.intern(Node::Maybe(l, q, x, out)),
                _ => full(),
            };
            proof {
                lemma_memo_extends(*memo, before.nodes@, self.nodes@, ap_ft(sc, sr), ap_fr(sc, sr));
                lemma_insts_extends(before.nodes@, self.nodes@, cs@, cr@);
            }
            let joined = joined?;
            proof {
                lemma_entries_grown(before, *self, sc, sr, held, under);
                lemma_entries_pop(*self, sc, sr, held, under);
                assert(self.nodes@[node as int] == before.nodes@[node as int]);
                assert(self.nodes@[under as int] == before.nodes@[under as int]);
                assert(self.nodes@[q as int] == before.nodes@[q as int]);
                assert(self.nodes@[x as int] == before.nodes@[x as int]);
                assert(self.nodes@[out as int] == before.nodes@[out as int]);
                lemma_node(self.nodes@, node);
                assert(self.row(joined) == spec::ap_row(sc, sr, self.row(node)));
            }
            if !self.is_leaf(node) {
                let ghost prior = *memo;
                memo.put(node, 0, joined);
                proof {
                    lemma_kept(prior, *memo, self.nodes@, node, 0, joined, ap_ft(sc, sr), ap_fr(sc, sr));
                }
            }
            out = joined;
            proof {
                under = node;
            }
        }
        Ok(out)
    }

    /// The type variables of `i`, or its row variables when `rows`, put into `out`.
    pub fn free(&self, rows: bool, i: Id, out: &mut BTreeSet<Atom>, seen: &mut PairMap)
        requires
            self.wf(),
            i < self.nodes@.len(),
            covered(*old(seen), self.nodes@, rows, nat_set(old(out)@)),
        ensures
            covered(*final(seen), self.nodes@, rows, nat_set(final(out)@)),
            self.is_typ(i) ==> nat_set(final(out)@) == nat_set(old(out)@).union(
                vars(rows, self.typ(i)),
            ),
            self.is_row(i) ==> nat_set(final(out)@) == nat_set(old(out)@).union(
                row_vars(rows, self.row(i)),
            ),
        decreases i, 1nat,
    {
        let ghost start = nat_set(out@);
        let meta = self.meta(i);
        let none = if rows {
            !meta.rv
        } else {
            !meta.tv
        };
        if none || seen.get(i, 0).is_some() {
            proof {
                if self.is_typ(i) {
                    assert(start.union(vars(rows, self.typ(i))) =~= start);
                }
                if self.is_row(i) {
                    assert(start.union(row_vars(rows, self.row(i))) =~= start);
                }
            }
            return;
        }
        let ghost want = if self.is_typ(i) {
            vars(rows, self.typ(i))
        } else {
            row_vars(rows, self.row(i))
        };
        match self.node(i) {
            Node::Var(a) => {
                if !rows {
                    let ghost prior = out@;
                    set_insert(out, *a);
                    proof {
                        lemma_nat_set_insert(prior, *a);
                    }
                }
            },
            Node::RowVar(a) => {
                if rows {
                    let ghost prior = out@;
                    set_insert(out, *a);
                    proof {
                        lemma_nat_set_insert(prior, *a);
                    }
                }
            },
            Node::Arrow(..) | Node::Ext(..) | Node::Maybe(..) => {
                self.free_spine(rows, i, out, seen);
                return;
            },
            Node::Record(a) => self.free(rows, *a, out, seen),
            Node::Mu(a) => self.free(rows, *a, out, seen),
            Node::Grp(_, a) => self.free(rows, *a, out, seen),
            _ => {},
        }
        assert(nat_set(out@) =~= start.union(want));
        self.mark(Ghost(rows), i, Ghost(out@), seen);
    }

    /// Records that the variables under `i` are all in `out`.
    fn mark(
        &self,
        Ghost(rows): Ghost<bool>,
        i: Id,
        Ghost(out): Ghost<Set<u32>>,
        seen: &mut PairMap,
    )
        requires
            self.wf(),
            i < self.nodes@.len(),
            covered(*old(seen), self.nodes@, rows, nat_set(out)),
            under(*self, rows, i).subset_of(nat_set(out)),
        ensures
            covered(*final(seen), self.nodes@, rows, nat_set(out)),
    {
        if !self.is_leaf(i) {
            let ghost prior = *seen;
            seen.put(i, 0, 0);
            proof {
                let n = self.nodes@;
                let have = nat_set(out);
                assert forall|a: u32, b: u32, v: u32| #[trigger] seen.has(a, b, v) implies a < n.len()
                    && (typ_ok(n, a) ==> vars(rows, spec::dec_typ(n, a as nat)).subset_of(have)) && (
                row_ok(n, a) ==> row_vars(rows, spec::dec_row(n, a as nat)).subset_of(have)) by {
                    if prior.has(a, b, v) {
                    } else {
                        assert(a == i);
                    }
                }
            }
        }
    }

    /// `free` for an arrow or a row entry. A function of many parameters and a group of many
    /// functions are as deep as they are many, so the walk loops down the results and the rest of
    /// the row, and marks each node once it has been through.
    fn free_spine(&self, rows: bool, i: Id, out: &mut BTreeSet<Atom>, seen: &mut PairMap)
        requires
            self.wf(),
            i < self.nodes@.len(),
            covered(*old(seen), self.nodes@, rows, nat_set(old(out)@)),
            is_spine(self.nodes@[i as int]),
        ensures
            covered(*final(seen), self.nodes@, rows, nat_set(final(out)@)),
            nat_set(final(out)@) == nat_set(old(out)@).union(under(*self, rows, i)),
        decreases i, 0nat,
    {
        let ghost start = nat_set(out@);
        let mut frames: Vec<Id> = Vec::new();
        let mut at = i;
        loop
            invariant
                self.wf(),
                at <= i,
                i < self.nodes@.len(),
                covered(*seen, self.nodes@, rows, nat_set(out@)),
                frames.len() == 0 ==> at == i && is_spine(self.nodes@[at as int]),
                frames.len() > 0 ==> at < i && frames@[0] == i,
                nat_set(out@).union(under(*self, rows, at)) == start.union(under(*self, rows, i)),
                start.subset_of(nat_set(out@)),
                descends(*self, rows, frames@, at, nat_set(out@)),
            ensures
                frames.len() > 0,
            decreases at,
        {
            let ghost held = frames@;
            let ghost had = nat_set(out@);
            let ghost here = at;
            if !frames.is_empty() {
                let meta = self.meta(at);
                let none = if rows {
                    !meta.rv
                } else {
                    !meta.tv
                };
                if none || seen.get(at, 0).is_some() {
                    break;
                }
            }
            proof {
                if is_spine(self.nodes@[at as int]) {
                    lemma_spine(*self, rows, at);
                }
            }
            let next = match self.node(at) {
                Node::Arrow(a, b) => {
                    self.free(rows, *a, out, seen);
                    *b
                },
                Node::Ext(_, t, rest) => {
                    self.free(rows, *t, out, seen);
                    *rest
                },
                Node::Maybe(_, p, t, rest) => {
                    self.free(rows, *p, out, seen);
                    self.free(rows, *t, out, seen);
                    *rest
                },
                _ => break,
            };
            proof {
                assert(under(*self, rows, here) == sides(*self, rows, here).union(
                    under(*self, rows, next),
                ));
                assert(nat_set(out@) =~= had.union(sides(*self, rows, here)));
                assert(nat_set(out@).union(under(*self, rows, next)) =~= had.union(
                    under(*self, rows, here),
                ));
                lemma_descends_push(*self, rows, held, here, next, had, nat_set(out@));
            }
            frames.push(at);
            at = next;
        }
        let ghost had = nat_set(out@);
        let ghost held = frames@;
        self.free(rows, at, out, seen);
        proof {
            lemma_typ_or_row(*self, rows, at);
            assert(nat_set(out@) =~= had.union(under(*self, rows, at)));
            lemma_descends_grown(*self, rows, held, at, had, nat_set(out@));
        }
        let ghost all = nat_set(out@);
        let ghost mut last = at;
        while !frames.is_empty()
            invariant
                self.wf(),
                nat_set(out@) == all,
                covered(*seen, self.nodes@, rows, all),
                under(*self, rows, last).subset_of(all),
                descends(*self, rows, frames@, last, all),
                frames.len() > 0 ==> frames@[0] == i,
                frames.len() == 0 ==> last == i,
            ensures
                frames.len() == 0,
            decreases frames.len(),
        {
            let ghost held = frames@;
            let Some(node) = frames.pop() else {
                break;
            };
            proof {
                assert(descent(*self, rows, held, last, all, held.len() - 1));
                lemma_descends_pop(*self, rows, held, last, all);
                assert(under(*self, rows, node) =~= sides(*self, rows, node).union(
                    under(*self, rows, last),
                ));
            }
            self.mark(Ghost(rows), node, Ghost(out@), seen);
            proof {
                last = node;
            }
        }
        proof {
            assert(all =~= start.union(under(*self, rows, i)));
        }
    }
}

pub open spec fn ap_ft(sc: Seq<(nat, spec::STyp)>, sr: Seq<(nat, spec::SRow)>) -> spec_fn(
    u32,
    spec::STyp,
) -> spec::STyp {
    |b: u32, t: spec::STyp| spec::ap_typ(sc, sr, t)
}

pub open spec fn ap_fr(sc: Seq<(nat, spec::STyp)>, sr: Seq<(nat, spec::SRow)>) -> spec_fn(
    u32,
    spec::SRow,
) -> spec::SRow {
    |b: u32, r: spec::SRow| spec::ap_row(sc, sr, r)
}

} // verus!
