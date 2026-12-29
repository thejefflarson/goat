//! Two rows of the same fields in different orders, decided in time linear in the nodes the second
//! one adds. A group of functions is projected from once for each member, each time with that
//! member first, and the canonical form would sort every one of those rows from the start.
//!
//! The first row has its labels in ascending order. Each node of the second holds every field of
//! the first but those of one run of positions, which an entry at either end of the run shortens.
//! Rows built so that all but one field are shared do that, and the run is all a node needs kept.

use super::*;

verus! {

/// Each entry of a closed row of fields, first to last.
pub open spec fn entries(r: spec::SRow) -> Seq<(nat, spec::STyp)>
    decreases r,
{
    match r {
        spec::SRow::Ext(l, t, rest) => seq![(l, *t)] + entries(*rest),
        _ => Seq::empty(),
    }
}

/// `r` is a closed row of fields that has exactly the fields of `m`, each once.
pub open spec fn keyed(r: spec::SRow, m: Map<nat, spec::STyp>) -> bool
    decreases r,
{
    match r {
        spec::SRow::Empty => m == Map::<nat, spec::STyp>::empty(),
        spec::SRow::Ext(l, t, rest) => m.contains_key(l) && m[l] == *t && keyed(*rest, m.remove(l)),
        _ => false,
    }
}

spec fn ascending(es: Seq<(nat, spec::STyp)>) -> bool {
    forall|i: int, j: int| 0 <= i < j < es.len() ==> #[trigger] es[i].0 < #[trigger] es[j].0
}

/// The fields of `es`.
spec fn fields(es: Seq<(nat, spec::STyp)>) -> Map<nat, spec::STyp>
    decreases es.len(),
{
    if es.len() == 0 {
        Map::empty()
    } else {
        fields(es.drop_first()).insert(es[0].0, es[0].1)
    }
}

/// The fields of `es` outside the run of positions from `x` to `y`.
spec fn outside(es: Seq<(nat, spec::STyp)>, x: int, y: int) -> Map<nat, spec::STyp> {
    fields(es.take(x) + es.skip(y))
}

proof fn lemma_fields_has(es: Seq<(nat, spec::STyp)>, l: nat)
    ensures
        fields(es).contains_key(l) <==> exists|i: int| 0 <= i < es.len() && #[trigger] es[i].0 == l,
    decreases es.len(),
{
    if es.len() > 0 {
        let more = es.drop_first();
        lemma_fields_has(more, l);
        if exists|i: int| 0 <= i < more.len() && #[trigger] more[i].0 == l {
            let i = choose|i: int| 0 <= i < more.len() && #[trigger] more[i].0 == l;
            assert(es[i + 1].0 == l);
        }
        if exists|i: int| 0 <= i < es.len() && #[trigger] es[i].0 == l {
            let i = choose|i: int| 0 <= i < es.len() && #[trigger] es[i].0 == l;
            if i > 0 {
                assert(more[i - 1].0 == l);
            }
        }
    }
}

/// Adding the field at `p` to the fields of `es` without it, wherever among them it goes.
proof fn lemma_fields_insert(es: Seq<(nat, spec::STyp)>, p: int)
    requires
        ascending(es),
        0 <= p < es.len(),
    ensures
        fields(es) == fields(es.remove(p)).insert(es[p].0, es[p].1),
        !fields(es.remove(p)).contains_key(es[p].0),
    decreases es.len(),
{
    let l = es[p].0;
    lemma_fields_has(es.remove(p), l);
    assert forall|i: int| 0 <= i < es.remove(p).len() implies #[trigger] es.remove(p)[i].0 != l by {
        if i < p {
            assert(es.remove(p)[i] == es[i]);
        } else {
            assert(es.remove(p)[i] == es[i + 1]);
        }
    }
    if p == 0 {
        assert(es.remove(0) =~= es.drop_first());
    } else {
        let more = es.drop_first();
        assert(ascending(more)) by {
            assert forall|i: int, j: int| 0 <= i < j < more.len() implies #[trigger] more[i].0
                < #[trigger] more[j].0 by {
                assert(es[i + 1].0 < es[j + 1].0);
            }
        }
        lemma_fields_insert(more, p - 1);
        assert(es.remove(p).drop_first() =~= more.remove(p - 1));
        assert(es.remove(p)[0] == es[0]);
        assert(es[0].0 < es[p].0);
        assert(fields(es) =~= fields(es.remove(p)).insert(es[p].0, es[p].1));
    }
}

/// Shortening the run by the position at one end of it adds that entry's field.
proof fn lemma_outside_shorten(es: Seq<(nat, spec::STyp)>, x: int, y: int, p: int)
    requires
        ascending(es),
        0 <= x < y <= es.len(),
        p == x || p == y - 1,
    ensures
        ({
            let out = if p == x {
                outside(es, x + 1, y)
            } else {
                outside(es, x, y - 1)
            };
            &&& out.contains_key(es[p].0)
            &&& out[es[p].0] == es[p].1
            &&& out.remove(es[p].0) == outside(es, x, y)
        }),
{
    let nx = if p == x {
        x + 1
    } else {
        x
    };
    let ny = if p == x {
        y
    } else {
        y - 1
    };
    let before = es.take(x) + es.skip(y);
    let after = es.take(nx) + es.skip(ny);
    assert(after.remove(x) =~= before);
    assert(after[x] == es[p]);
    assert(ascending(after)) by {
        assert forall|i: int, j: int| 0 <= i < j < after.len() implies #[trigger] after[i].0
            < #[trigger] after[j].0 by {
            let hole = ny - nx;
            let ii = if i < nx {
                i
            } else {
                i + hole
            };
            let jj = if j < nx {
                j
            } else {
                j + hole
            };
            assert(after[i] == es[ii]);
            assert(after[j] == es[jj]);
            assert(es[ii].0 < es[jj].0);
        }
    }
    lemma_fields_insert(after, x);
    assert(fields(after).remove(es[p].0) =~= fields(before));
}

/// A closed row whose entries ascend has the fields its entries list.
proof fn lemma_ascending_keyed(r: spec::SRow)
    requires
        closed_fields(r),
        ascending(entries(r)),
    ensures
        keyed(r, fields(entries(r))),
    decreases r,
{
    if let spec::SRow::Ext(l, t, rest) = r {
        let es = entries(r);
        let more = entries(*rest);
        assert(es.drop_first() =~= more);
        assert(es.remove(0) =~= more);
        assert(ascending(more)) by {
            assert forall|i: int, j: int| 0 <= i < j < more.len() implies #[trigger] more[i].0
                < #[trigger] more[j].0 by {
                assert(es[i + 1].0 < es[j + 1].0);
            }
        }
        lemma_ascending_keyed(*rest);
        lemma_fields_insert(es, 0);
        assert(fields(es).remove(l) =~= fields(more));
    }
}

/// A row that is `Ext` down to `Empty`.
pub open spec fn closed_fields(r: spec::SRow) -> bool
    decreases r,
{
    match r {
        spec::SRow::Empty => true,
        spec::SRow::Ext(_, _, rest) => closed_fields(*rest),
        _ => false,
    }
}

/// The labels of `r` ascend.
spec fn sorted(r: spec::SRow) -> bool
    decreases r,
{
    match r {
        spec::SRow::Ext(l, _, rest) => sorted(*rest) && match *rest {
            spec::SRow::Ext(l2, _, _) => l < l2,
            _ => true,
        },
        _ => true,
    }
}

proof fn lemma_sorted_head(r: spec::SRow, m: Map<nat, spec::STyp>, k: nat)
    requires
        sorted(r),
        keyed(r, m),
        m.contains_key(k),
    ensures
        r matches spec::SRow::Ext(l, _, _) && l <= k,
    decreases r,
{
    if let spec::SRow::Ext(l, t, rest) = r {
        if k != l {
            lemma_sorted_head(*rest, m.remove(l), k);
        }
    } else {
        assert(m == Map::<nat, spec::STyp>::empty());
    }
}

/// One sorted row has any given fields.
proof fn lemma_sorted_unique(r: spec::SRow, s: spec::SRow, m: Map<nat, spec::STyp>)
    requires
        sorted(r),
        sorted(s),
        keyed(r, m),
        keyed(s, m),
    ensures
        r == s,
    decreases r,
{
    match (r, s) {
        (spec::SRow::Ext(l, t, rest), spec::SRow::Ext(k, u, more)) => {
            lemma_sorted_head(r, m, k);
            lemma_sorted_head(s, m, l);
            lemma_sorted_unique(*rest, *more, m.remove(l));
        },
        (spec::SRow::Ext(l, _, _), _) => {
            assert(m.contains_key(l));
            lemma_sorted_head(s, m, l);
        },
        (_, spec::SRow::Ext(k, _, _)) => {
            assert(m.contains_key(k));
            lemma_sorted_head(r, m, k);
        },
        _ => {},
    }
}

proof fn lemma_ins(l: nat, t: spec::STyp, r: spec::SRow, m: Map<nat, spec::STyp>)
    requires
        sorted(r),
        keyed(r, m),
        !m.contains_key(l),
    ensures
        ({
            let out = spec::ins(spec::Entry::Ext(l, t), r);
            &&& sorted(out)
            &&& keyed(out, m.insert(l, t))
            &&& out matches spec::SRow::Ext(h, _, _) && (h == l || (r matches spec::SRow::Ext(
                k,
                _,
                _,
            ) && h == k))
        }),
    decreases r,
{
    let e = spec::Entry::Ext(l, t);
    assert(m.insert(l, t).remove(l) =~= m);
    if let spec::SRow::Ext(k, u, rest) = r {
        if k < l {
            lemma_ins(l, t, *rest, m.remove(k));
            assert(m.insert(l, t).remove(k) =~= m.remove(k).insert(l, t));
        }
    }
}

proof fn lemma_canon_keyed(r: spec::SRow, m: Map<nat, spec::STyp>)
    requires
        keyed(r, m),
    ensures
        sorted(spec::canon_row(r)),
        keyed(spec::canon_row(r), m.map_values(|t: spec::STyp| spec::canon_typ(t))),
    decreases r,
{
    let f = |t: spec::STyp| spec::canon_typ(t);
    match r {
        spec::SRow::Ext(l, t, rest) => {
            lemma_canon_keyed(*rest, m.remove(l));
            let held = m.remove(l).map_values(f);
            lemma_ins(l, spec::canon_typ(*t), spec::canon_row(*rest), held);
            assert(held.insert(l, spec::canon_typ(*t)) =~= m.map_values(f));
        },
        _ => {
            assert(m.map_values(f) =~= Map::<nat, spec::STyp>::empty());
        },
    }
}

proof fn lemma_nf_keyed(d: spec::Denv, r: spec::SRow, m: Map<nat, spec::STyp>)
    requires
        keyed(r, m),
    ensures
        keyed(spec::nf_row(d, r), m.map_values(|t: spec::STyp| spec::nf_typ(d, t))),
    decreases r,
{
    let f = |t: spec::STyp| spec::nf_typ(d, t);
    match r {
        spec::SRow::Ext(l, t, rest) => {
            lemma_nf_keyed(d, *rest, m.remove(l));
            assert(m.remove(l).map_values(f) =~= m.map_values(f).remove(l));
        },
        _ => {
            assert(m.map_values(f) =~= Map::<nat, spec::STyp>::empty());
        },
    }
}

/// Records of two rows with the same fields are `teqD`.
pub proof fn lemma_keyed_teq(
    d: spec::Denv,
    r: spec::SRow,
    s: spec::SRow,
    m: Map<nat, spec::STyp>,
)
    requires
        keyed(r, m),
        keyed(s, m),
    ensures
        spec::teq_d(
            d,
            spec::STyp::Record(Box::new(r)),
            spec::STyp::Record(Box::new(s)),
        ),
{
    let held = m.map_values(|t: spec::STyp| spec::nf_typ(d, t));
    lemma_nf_keyed(d, r, m);
    lemma_nf_keyed(d, s, m);
    let x = spec::nf_row(d, r);
    let y = spec::nf_row(d, s);
    lemma_canon_keyed(x, held);
    lemma_canon_keyed(y, held);
    lemma_sorted_unique(
        spec::canon_row(x),
        spec::canon_row(y),
        held.map_values(|t: spec::STyp| spec::canon_typ(t)),
    );
}

/// What has been read of each ascending row `a`, and of the rows compared with it.
#[cfg_attr(not(verus_keep_ghost), derive(Default))]
pub struct Groups {
    /// `(a, label)` to the label's position in `a`.
    position: PairMap,
    /// `(a, position)` to the type there.
    at: PairMap,
    /// `(a, 0)` to the number of entries of `a`, once all of them are read and ascend.
    len: PairMap,
    /// `(a, row)` to the number in `runs` of the run `row` leaves out of `a`.
    run: PairMap,
    runs: Vec<(u32, u32)>,
}

impl Groups {
    pub closed spec fn ok(&self, n: Seq<Node>) -> bool {
        &&& forall|a: u32, l: u32, i: u32| #[trigger]
            self.position.has(a, l, i) ==> a < n.len() && i < entries(row_of(n, a)).len()
                && entries(row_of(n, a))[i as int].0 == l
        &&& forall|a: u32, i: u32, t: u32| #[trigger]
            self.at.has(a, i, t) ==> a < n.len() && typ_ok(n, t) && i < entries(row_of(n, a)).len()
                && entries(row_of(n, a))[i as int].1 == spec::dec_typ(n, t as nat)
        &&& forall|a: u32, z: u32, count: u32| #[trigger]
            self.len.has(a, z, count) ==> a < n.len() && closed_fields(row_of(n, a)) && ascending(
                entries(row_of(n, a)),
            ) && entries(row_of(n, a)).len() == count
        &&& forall|a: u32, row: u32, k: u32| #[trigger]
            self.run.has(a, row, k) ==> a < n.len() && row < n.len() && k < self.runs@.len() && {
                let (x, y) = self.runs@[k as int];
                let es = entries(row_of(n, a));
                x <= y <= es.len() && keyed(row_of(n, row), outside(es, x as int, y as int))
            }
    }

    pub fn new() -> (r: Groups)
        ensures
            forall|n: Seq<Node>| #[trigger] r.ok(n),
    {
        Groups {
            position: PairMap::new(),
            at: PairMap::new(),
            len: PairMap::new(),
            run: PairMap::new(),
            runs: Vec::new(),
        }
    }
}

pub open spec fn row_of(n: Seq<Node>, i: u32) -> spec::SRow {
    spec::dec_row(n, i as nat)
}

pub proof fn lemma_groups_extend(groups: Groups, old: Seq<Node>, new: Seq<Node>)
    requires
        extends(old, new),
        groups.ok(old),
    ensures
        groups.ok(new),
{
    broadcast use group_table;

    lemma_extends(old, new);
    assert forall|i: u32| i < old.len() implies #[trigger] row_of(new, i) == row_of(old, i) by {
        assert(spec::dec_row(new, i as nat) == spec::dec_row(old, i as nat));
    }
}

/// Frame `i` of a walk down a row: a field, whose rest is the next frame's row, or `under`
/// below the last.
spec fn step(n: Seq<Node>, walk: Seq<u32>, under: u32, i: int) -> bool {
    &&& row_ok(n, walk[i])
    &&& n[walk[i] as int] matches Node::Ext(_, _, rest) && rest == if i + 1 < walk.len() {
        walk[i + 1]
    } else {
        under
    }
}

spec fn walked(n: Seq<Node>, walk: Seq<u32>, under: u32) -> bool {
    forall|i: int| 0 <= i < walk.len() ==> #[trigger] step(n, walk, under, i)
}

proof fn lemma_walked_push(n: Seq<Node>, walk: Seq<u32>, at: u32, rest: u32)
    requires
        walked(n, walk, at),
        row_ok(n, at),
        n[at as int] matches Node::Ext(_, _, next) && next == rest,
    ensures
        walked(n, walk.push(at), rest),
{
    assert forall|i: int| 0 <= i < walk.push(at).len() implies #[trigger] step(
        n,
        walk.push(at),
        rest,
        i,
    ) by {
        if i < walk.len() {
            assert(step(n, walk, at, i));
        }
    }
}

proof fn lemma_walked_pop(n: Seq<Node>, walk: Seq<u32>, under: u32)
    requires
        walk.len() > 0,
        walked(n, walk, under),
    ensures
        walked(n, walk.drop_last(), walk.last()),
        row_ok(n, walk.last()),
        n[walk.last() as int] matches Node::Ext(_, _, rest) && rest == under,
{
    assert(step(n, walk, under, walk.len() - 1));
    assert forall|i: int| 0 <= i < walk.drop_last().len() implies #[trigger] step(
        n,
        walk.drop_last(),
        walk.last(),
        i,
    ) by {
        assert(step(n, walk, under, i));
    }
}

impl Table {
    /// The number of entries of the row `a`, having read each, when they ascend to `Empty`.
    fn read_ascending(&mut self, a: Id) -> (r: Option<u32>)
        requires
            old(self).wf(),
            old(self).is_row(a),
        ensures
            final(self).wf(),
            final(self).nodes@ == old(self).nodes@,
            r is Some ==> ({
                let es = entries(old(self).row(a));
                &&& closed_fields(old(self).row(a))
                &&& ascending(es)
                &&& es.len() == r->Some_0
            }),
    {
        broadcast use group_table;

        let ghost whole = self.row(a);
        if let Some(count) = self.groups.len.get(a, 0) {
            return Some(count);
        }
        let mut row = a;
        let mut count: u32 = 0;
        let mut last: u32 = 0;
        let ghost mut read = Seq::<(nat, spec::STyp)>::empty();
        loop
            invariant
                self.wf(),
                self.nodes@ == old(self).nodes@,
                whole == old(self).row(a),
                a < self.nodes@.len(),
                self.is_row(row),
                row <= a,
                count <= a - row,
                read.len() == count,
                entries(whole) == read + entries(self.row(row)),
                closed_fields(self.row(row)) ==> closed_fields(whole),
                ascending(read),
                count > 0 ==> read[count - 1].0 == last,
            decreases row,
        {
            broadcast use group_table;

            proof {
                lemma_node(self.nodes@, row);
            }
            match *self.node(row) {
                Node::Empty => {
                    proof {
                        assert(entries(whole) =~= read);
                    }
                    let ghost before = *self;
                    self.groups.len.put(a, 0, count);
                    proof {
                        assert forall|x: u32, z: u32, c: u32| #[trigger]
                            self.groups.len.has(x, z, c) implies x < self.nodes@.len()
                            && closed_fields(row_of(self.nodes@, x)) && ascending(
                            entries(row_of(self.nodes@, x)),
                        ) && entries(row_of(self.nodes@, x)).len() == c by {
                            if !before.groups.len.has(x, z, c) {
                                assert(x == a && c == count);
                            }
                        }
                    }
                    return Some(count);
                },
                Node::Ext(l, t, rest) => {
                    if count > 0 && l <= last {
                        return None;
                    }
                    let ghost here = (l as nat, self.typ(t));
                    proof {
                        let tail = entries(self.row(rest));
                        assert(entries(self.row(row)) =~= seq![here] + tail);
                        assert(entries(whole) =~= read.push(here) + tail);
                        assert(entries(whole)[count as int] == here);
                        assert forall|i: int, j: int|
                            0 <= i < j < read.push(here).len() implies #[trigger] read.push(here)[i].0
                            < #[trigger] read.push(here)[j].0 by {
                            if j == count && i < count - 1 {
                                assert(read[i].0 < read[count - 1].0);
                            }
                        }
                    }
                    let ghost before = *self;
                    self.groups.position.put(a, l, count);
                    self.groups.at.put(a, count, t);
                    proof {
                        assert forall|x: u32, y: u32, i: u32| #[trigger]
                            self.groups.position.has(x, y, i) implies x < self.nodes@.len() && i
                            < entries(row_of(self.nodes@, x)).len() && entries(
                            row_of(self.nodes@, x),
                        )[i as int].0 == y by {
                            if !before.groups.position.has(x, y, i) {
                                assert(x == a && y == l && i == count);
                            }
                        }
                        assert forall|x: u32, i: u32, u: u32| #[trigger]
                            self.groups.at.has(x, i, u) implies x < self.nodes@.len() && typ_ok(
                            self.nodes@,
                            u,
                        ) && i < entries(row_of(self.nodes@, x)).len()
                            && entries(row_of(self.nodes@, x))[i as int].1 == spec::dec_typ(
                            self.nodes@,
                            u as nat,
                        ) by {
                            if !before.groups.at.has(x, i, u) {
                                assert(x == a && i == count && u == t);
                            }
                        }
                        read = read.push(here);
                    }
                    last = l;
                    count += 1;
                    row = rest;
                },
                _ => return None,
            }
        }
    }

    /// Keeps that `row` leaves out of `a` the run from `x` to `y`.
    fn keep_run(&mut self, a: Id, row: Id, x: u32, y: u32)
        requires
            old(self).wf(),
            old(self).is_row(a),
            old(self).is_row(row),
            x <= y <= entries(old(self).row(a)).len(),
            keyed(old(self).row(row), outside(entries(old(self).row(a)), x as int, y as int)),
        ensures
            final(self).wf(),
            final(self).nodes@ == old(self).nodes@,
    {
        if self.groups.runs.len() >= u32::MAX as usize {
            return;
        }
        let k = self.groups.runs.len() as u32;
        let ghost before = *self;
        self.groups.runs.push((x, y));
        self.groups.run.put(a, row, k);
        proof {
            let n = self.nodes@;
            assert forall|b: u32, c: u32, j: u32| #[trigger] self.groups.run.has(b, c, j) implies b
                < n.len() && c < n.len() && j < self.groups.runs@.len() && {
                let (x, y) = self.groups.runs@[j as int];
                let es = entries(row_of(n, b));
                x <= y <= es.len() && keyed(row_of(n, c), outside(es, x as int, y as int))
            } by {
                if before.groups.run.has(b, c, j) {
                    assert(self.groups.runs@[j as int] == before.groups.runs@[j as int]);
                } else {
                    assert(b == a && c == row && j == k);
                }
            }
        }
    }

    /// The run `row` leaves out of `a`, when it is kept.
    fn kept_run(&self, a: Id, row: Id) -> (r: Option<(u32, u32)>)
        requires
            self.wf(),
        ensures
            r is Some ==> ({
                let (x, y) = r->Some_0;
                let es = entries(self.row(a));
                x <= y <= es.len() && keyed(self.row(row), outside(es, x as int, y as int))
            }),
    {
        match self.groups.run.get(a, row) {
            Some(k) => Some(self.groups.runs[k as usize]),
            None => None,
        }
    }

    /// The run `node` leaves out of `a`, given the run its rest leaves out: its entry is the one
    /// at either end of that run, which it shortens.
    fn shorten_run(&mut self, a: Id, node: Id, x: u32, y: u32) -> (r: Option<(u32, u32)>)
        requires
            old(self).wf(),
            old(self).is_row(a),
            old(self).is_row(node),
            ascending(entries(old(self).row(a))),
            x <= y <= entries(old(self).row(a)).len(),
            old(self).nodes@[node as int] matches Node::Ext(_, _, rest) && keyed(
                old(self).row(rest),
                outside(entries(old(self).row(a)), x as int, y as int),
            ),
        ensures
            final(self).wf(),
            final(self).nodes@ == old(self).nodes@,
            r is Some ==> ({
                let (x, y) = r->Some_0;
                let es = entries(old(self).row(a));
                x <= y <= es.len() && keyed(old(self).row(node), outside(es, x as int, y as int))
            }),
    {
        broadcast use group_table;

        let ghost es = entries(self.row(a));
        proof {
            lemma_node(self.nodes@, node);
        }
        let Node::Ext(l, t, _) = *self.node(node) else {
            return None;
        };
        let p = self.groups.position.get(a, l)?;
        let u = self.groups.at.get(a, p)?;
        proof {
            assert(self.groups.position.has(a, l, p));
            assert(self.groups.at.has(a, p, u));
        }
        if !self.same(t, u) || x >= y || (p != x && p != y - 1) {
            return None;
        }
        let (nx, ny) = if p == x {
            (x + 1, y)
        } else {
            (x, y - 1)
        };
        proof {
            lemma_outside_shorten(es, x as int, y as int, p as int);
        }
        self.keep_run(a, node, nx, ny);
        Some((nx, ny))
    }

    /// The run `row` leaves out of `a`, when it and each of its rests leave out one run of the
    /// `count` entries of `a`.
    fn run_left_out(&mut self, a: Id, count: u32, row: Id) -> (r: Option<(u32, u32)>)
        requires
            old(self).wf(),
            old(self).is_row(a),
            old(self).is_row(row),
            count == entries(old(self).row(a)).len(),
            ascending(entries(old(self).row(a))),
        ensures
            final(self).wf(),
            final(self).nodes@ == old(self).nodes@,
            r is Some ==> ({
                let (x, y) = r->Some_0;
                let es = entries(old(self).row(a));
                x <= y <= es.len() && keyed(old(self).row(row), outside(es, x as int, y as int))
            }),
    {
        broadcast use group_table;

        let ghost es = entries(self.row(a));
        let mut walk: Vec<Id> = Vec::new();
        let mut under = row;
        let mut found = self.kept_run(a, under);
        while found.is_none()
            invariant
                self.wf(),
                self.nodes@ == old(self).nodes@,
                es == entries(old(self).row(a)),
                count == es.len(),
                self.is_row(a),
                self.is_row(under),
                walk@.len() == 0 ==> under == row,
                walk@.len() > 0 ==> walk@[0] == row,
                walked(self.nodes@, walk@, under),
                found is Some ==> ({
                    let (x, y) = found->Some_0;
                    x <= y <= es.len() && keyed(self.row(under), outside(es, x as int, y as int))
                }),
            decreases under, (if found is None { 1nat } else { 0nat }),
        {
            broadcast use group_table;

            proof {
                lemma_node(self.nodes@, under);
            }
            match *self.node(under) {
                Node::Empty => {
                    proof {
                        assert(es.take(0) + es.skip(count as int) =~= Seq::empty());
                        assert(outside(es, 0, count as int) =~= Map::<nat, spec::STyp>::empty());
                    }
                    found = Some((0, count));
                },
                Node::Ext(_, _, rest) => {
                    proof {
                        lemma_walked_push(self.nodes@, walk@, under, rest);
                    }
                    walk.push(under);
                    under = rest;
                    found = self.kept_run(a, under);
                },
                _ => return None,
            }
        }
        let Some((mut x, mut y)) = found else {
            return None;
        };
        // The row whose run is `(x, y)`.
        let ghost mut done = under;
        while !walk.is_empty()
            invariant
                self.wf(),
                self.nodes@ == old(self).nodes@,
                es == entries(old(self).row(a)),
                ascending(es),
                self.is_row(a),
                self.is_row(done),
                x <= y <= es.len(),
                keyed(self.row(done), outside(es, x as int, y as int)),
                walk@.len() == 0 ==> done == row,
                walk@.len() > 0 ==> walk@[0] == row,
                walked(self.nodes@, walk@, done),
            decreases walk@.len(),
        {
            broadcast use group_table;

            let ghost held = walk@;
            let Some(node) = walk.pop() else {
                return None;
            };
            proof {
                lemma_walked_pop(self.nodes@, held, done);
            }
            let (nx, ny) = self.shorten_run(a, node, x, y)?;
            x = nx;
            y = ny;
            proof {
                done = node;
            }
        }
        Some((x, y))
    }

    /// Whether the rows `a` and `b` are seen to have the same fields. `false` says nothing.
    pub(super) fn same_fields(&mut self, a: Id, b: Id) -> (r: bool)
        requires
            old(self).wf(),
            old(self).is_row(a),
            old(self).is_row(b),
        ensures
            final(self).wf(),
            final(self).nodes@ == old(self).nodes@,
            r ==> exists|m: Map<nat, spec::STyp>|
                #[trigger] keyed(old(self).row(a), m) && keyed(old(self).row(b), m),
    {
        broadcast use group_table;

        let Some(count) = self.read_ascending(a) else {
            return false;
        };
        let Some((x, y)) = self.run_left_out(a, count, b) else {
            return false;
        };
        if x != y {
            return false;
        }
        proof {
            let es = entries(self.row(a));
            assert(es.take(x as int) + es.skip(y as int) =~= es);
            lemma_ascending_keyed(self.row(a));
            assert(keyed(self.row(a), fields(es)) && keyed(self.row(b), fields(es)));
        }
        true
    }
}

} // verus!
