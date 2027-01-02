//! The decidable side conditions that read a type: `sat`, `rlacksD`, `rkok` and `bin_sig`.

use super::*;
use crate::env::*;

verus! {

pub open spec fn sort_key(k: Sort) -> u32 {
    match k {
        Sort::Any => 0,
        Sort::Eq => 1,
        Sort::Numeric => 2,
        Sort::Literal => 3,
        Sort::Quot => 4,
    }
}

fn key_of(k: Sort) -> (r: u32)
    ensures
        r == sort_key(k),
{
    match k {
        Sort::Any => 0,
        Sort::Eq => 1,
        Sort::Numeric => 2,
        Sort::Literal => 3,
        Sort::Quot => 4,
    }
}

/// Every number a walk has found of a sort is of it.
pub open spec fn sorted(seen: PairMap, n: Seq<Node>, d: spec::Denv) -> bool {
    forall|a: u32, b: u32, v: u32| #[trigger]
        seen.has(a, b, v) ==> a < n.len() && forall|k: Sort|
            #![trigger sort_key(k)]
            sort_key(k) == b ==> (typ_ok(n, a) ==> spec::sat(d, k@, spec::dec_typ(n, a as nat)))
                && (row_ok(n, a) ==> spec::rsat(d, k@, spec::dec_row(n, a as nat)))
}

pub proof fn lemma_sat_any(d: spec::Denv, t: spec::STyp)
    ensures
        spec::sat(d, spec::Sort::Any, t),
{
}

pub proof fn lemma_rsat_any(d: spec::Denv, r: spec::SRow)
    ensures
        spec::rsat(d, spec::Sort::Any, r),
    decreases r,
{
    match r {
        spec::SRow::Ext(_, t, rest) => {
            lemma_sat_any(d, *t);
            lemma_rsat_any(d, *rest);
        },
        spec::SRow::Maybe(_, p, t, rest) => {
            lemma_sat_any(d, *t);
            lemma_rsat_any(d, *rest);
        },
        _ => {},
    }
}

proof fn lemma_sorted(
    old: PairMap,
    new: PairMap,
    n: Seq<Node>,
    d: spec::Denv,
    k: Sort,
    i: u32,
    key: u32,
)
    requires
        sorted(old, n, d),
        key == sort_key(k),
        forall|x: u32, y: u32, z: u32| #[trigger]
            new.has(x, y, z) <==> old.has(x, y, z) || (x == i && y == key && z == 0),
        i < n.len(),
        typ_ok(n, i) ==> spec::sat(d, k@, spec::dec_typ(n, i as nat)),
        row_ok(n, i) ==> spec::rsat(d, k@, spec::dec_row(n, i as nat)),
    ensures
        sorted(new, n, d),
{
    assert forall|a: u32, b: u32, v: u32| #[trigger] new.has(a, b, v) implies a < n.len()
        && forall|k2: Sort|
        #![trigger sort_key(k2)]
        sort_key(k2) == b ==> (typ_ok(n, a) ==> spec::sat(d, k2@, spec::dec_typ(n, a as nat))) && (
        row_ok(n, a) ==> spec::rsat(d, k2@, spec::dec_row(n, a as nat))) by {
        if !old.has(a, b, v) {
            assert(a == i && b == key);
            assert forall|k2: Sort| #![trigger sort_key(k2)] sort_key(k2) == b implies k2 == k by {}
        }
    }
}

/// Does some tag of the group use the slot code `code`?
fn tags_use(tags: &Vec<Vec<u32>>, code: u32) -> (r: bool)
    ensures
        r == exists|i: int| 0 <= i < tags@.len() && #[trigger] slots_view(tags@[i]@).contains(code as nat),
{
    let mut i = 0;
    while i < tags.len()
        invariant
            i <= tags.len(),
            forall|j: int| 0 <= j < i ==> !slots_view(#[trigger] tags@[j]@).contains(code as nat),
        decreases tags.len() - i,
    {
        let mut m = 0;
        while m < tags[i].len()
            invariant
                i < tags.len(),
                m <= tags@[i as int]@.len(),
                forall|n: int| 0 <= n < m ==> tags@[i as int]@[n] != code,
            decreases tags@[i as int]@.len() - m,
        {
            if tags[i][m] == code {
                proof {
                    let sv = slots_view(tags@[i as int]@);
                    assert(sv[m as int] == code as nat);
                    assert(sv.contains(code as nat));
                    assert(0 <= i < tags@.len() && slots_view(tags@[i as int]@).contains(code as nat));
                }
                return true;
            }
            m += 1;
        }
        proof {
            assert(!slots_view(tags@[i as int]@).contains(code as nat)) by {
                if slots_view(tags@[i as int]@).contains(code as nat) {
                    let n = choose|n: int| 0 <= n < slots_view(tags@[i as int]@).len() && slots_view(tags@[i as int]@)[n] == code as nat;
                    assert(tags@[i as int]@[n] == code);
                }
            }
        }
        i += 1;
    }
    false
}

impl Table {
    /// `sat D k T`: `T` may stand where a variable of sort `k` stands.
    pub fn sat(&self, d: &Denv, k: Sort, i: Id) -> (r: bool)
        requires
            self.wf(),
            self.is_typ(i),
        ensures
            r ==> spec::sat(d@, k@, self.typ(i)),
    {
        let mut seen = PairMap::new();
        self.sat_in(d, k, i, &mut seen)
    }

    fn sat_in(&self, d: &Denv, k: Sort, i: Id, seen: &mut PairMap) -> (r: bool)
        requires
            self.wf(),
            self.is_typ(i),
            sorted(*old(seen), self.nodes@, d@),
        ensures
            sorted(*final(seen), self.nodes@, d@),
            r ==> spec::sat(d@, k@, self.typ(i)),
        decreases i,
    {
        if k.is(Sort::Any) {
            proof {
                lemma_sat_any(d@, self.typ(i));
            }
            return true;
        }
        let key = key_of(k);
        if seen.get(i, key).is_some() {
            return true;
        }
        let ok = match self.node(i) {
            Node::Int => !k.is(Sort::Quot),
            Node::Float => true,
            Node::Var(a) => finer(d.sort(*a), k),
            Node::Record(r) => match k {
                Sort::Any => true,
                Sort::Eq | Sort::Numeric | Sort::Quot => self.rsat_in(d, k, *r, seen),
                Sort::Literal => false,
            },
            Node::String | Node::Bool | Node::Unit | Node::Bvar(_) => k.is(Sort::Any) || k.is(
                Sort::Eq,
            ),
            Node::Mu(b) => match k {
                Sort::Any => true,
                Sort::Eq => self.sat_in(d, Sort::Eq, *b, seen),
                _ => false,
            },
            Node::Grp(w, a) => match k {
                Sort::Any => true,
                Sort::Eq => self.spine_sat(d, w, 0, *a, seen),
                _ => false,
            },
            _ => k.is(Sort::Any),
        };
        if !ok {
            return false;
        }
        let key = key_of(k);
        if !self.is_leaf(i) {
            let ghost prior = *seen;
            seen.put(i, key, 0);
            proof {
                lemma_sorted(prior, *seen, self.nodes@, d@, k, i, key);
            }
        }
        true
    }

    fn rsat_in(&self, d: &Denv, k: Sort, i: Id, seen: &mut PairMap) -> (r: bool)
        requires
            self.wf(),
            self.is_row(i),
            sorted(*old(seen), self.nodes@, d@),
        ensures
            sorted(*final(seen), self.nodes@, d@),
            r ==> spec::rsat(d@, k@, self.row(i)),
        decreases i,
    {
        if k.is(Sort::Any) {
            proof {
                lemma_rsat_any(d@, self.row(i));
            }
            return true;
        }
        let key = key_of(k);
        if seen.get(i, key).is_some() {
            return true;
        }
        let ok = match self.node(i) {
            Node::Ext(_, t, rest) => self.sat_in(d, k, *t, seen) && self.rsat_in(d, k, *rest, seen),
            Node::RowVar(v) => finer(d.rk_sort(*v), k),
            Node::Maybe(_, p, t, rest) => {
                proof {
                    lemma_node(self.nodes@, *p);
                }
                (matches!(self.node(*p), Node::Bool) || self.sat_in(d, k, *t, seen))
                    && self.rsat_in(d, k, *rest, seen)
            },
            _ => true,
        };
        if !ok {
            return false;
        }
        let key = key_of(k);
        if !self.is_leaf(i) {
            let ghost prior = *seen;
            seen.put(i, key, 0);
            proof {
                lemma_sorted(prior, *seen, self.nodes@, d@, k, i, key);
            }
        }
        true
    }

    fn spine_sat(&self, d: &Denv, w: &Gdecl, j: u32, i: Id, seen: &mut PairMap) -> (r: bool)
        requires
            self.wf(),
            self.is_typ(i),
            sorted(*old(seen), self.nodes@, d@),
        ensures
            sorted(*final(seen), self.nodes@, d@),
            r ==> spec::spine_sat(d@, w@, j as nat, self.typ(i)),
        decreases i,
    {
        match self.node(i) {
            Node::Arrow(t, rest) => {
                if j > u32::MAX - 7 {
                    return false;
                }
                let used = tags_use(&w.tags, 6 + j);
                proof {
                    assert(used == exists|x: int|
                        0 <= x < w@.tags.len() && #[trigger] w@.tags[x].contains((6 + j) as nat)) by {
                        if used {
                            let x = choose|x: int|
                                0 <= x < w.tags@.len() && #[trigger] slots_view(w.tags@[x]@).contains(
                                    (6 + j) as nat,
                                );
                            assert(w@.tags[x].contains((6 + j) as nat));
                        }
                        if exists|x: int|
                            0 <= x < w@.tags.len() && #[trigger] w@.tags[x].contains((6 + j) as nat) {
                            let x = choose|x: int|
                                0 <= x < w@.tags.len() && #[trigger] w@.tags[x].contains(
                                    (6 + j) as nat,
                                );
                            assert(slots_view(w.tags@[x]@).contains((6 + j) as nat));
                        }
                    }
                }
                (!used || self.sat_in(d, Sort::Eq, *t, seen)) && self.spine_sat(
                    d,
                    w,
                    j + 1,
                    *rest,
                    seen,
                )
            },
            Node::Unit => true,
            _ => false,
        }
    }

    /// `rlacksD D l R`: the row has no field labeled `l`; a row variable lacks what `D` says, and
    /// an absent entry is no field.
    pub fn rlacks_d(&self, d: &Denv, l: Label, i: Id) -> (x: bool)
        requires
            self.wf(),
            self.is_row(i),
        ensures
            x == spec::rlacks_d(d@, l as nat, self.row(i)),
        decreases i,
    {
        match self.node(i) {
            Node::RowVar(v) => d.rk_lacks(*v, l),
            Node::Ext(l2, _, rest) => l != *l2 && self.rlacks_d(d, l, *rest),
            Node::Maybe(l2, p, _, rest) => {
                proof {
                    lemma_node(self.nodes@, *p);
                }
                if l == *l2 {
                    matches!(self.node(*p), Node::Bool) && self.rlacks_d(d, l, *rest)
                } else {
                    self.rlacks_d(d, l, *rest)
                }
            },
            _ => true,
        }
    }

    /// A row has a kind in `D`: it satisfies the sort and lacks the labels.
    pub fn rkok(&self, d: &Denv, k: &RKind, i: Id) -> (x: bool)
        requires
            self.wf(),
            self.is_row(i),
        ensures
            x ==> spec::rkok(d@, k@, self.row(i)),
    {
        let mut seen = PairMap::new();
        if !self.rsat_in(d, k.sort, i, &mut seen) {
            return false;
        }
        let mut j = 0;
        while j < k.lacks.len()
            invariant
                j <= k.lacks.len(),
                self.wf(),
                self.is_row(i),
                forall|m: int| 0 <= m < j ==> spec::rlacks_d(d@, k.lacks@[m] as nat, self.row(i)),
            decreases k.lacks.len() - j,
        {
            if !self.rlacks_d(d, k.lacks[j], i) {
                return false;
            }
            j += 1;
        }
        proof {
            assert forall|l: nat| #[trigger] spec::rk_lacks(k@, l) implies spec::rlacks_d(
                d@,
                l,
                self.row(i),
            ) by {
                let m = choose|m: int|
                    0 <= m < slots_view(k.lacks@).len() && slots_view(k.lacks@)[m] == l;
                assert(k.lacks@[m] as nat == l);
            }
        }
        true
    }

    /// `bin_sig D o A B R`: the operator's signature at these operand types.
    pub fn bin_sig(&mut self, d: &Denv, o: Bop, a: Id, b: Id) -> (r: Res<Option<Id>>)
        requires
            old(self).wf(),
            old(self).is_typ(a),
            old(self).is_typ(b),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            match r {
                Ok(Some(t)) => final(self).is_typ(t) && spec::bin_sig(
                    d@,
                    o@,
                    old(self).typ(a),
                    old(self).typ(b),
                    final(self).typ(t),
                ),
                _ => true,
            },
    {
        broadcast use group_table;

        match o {
            Bop::Add | Bop::Sub | Bop::Mul | Bop::FDiv | Bop::Rem => if self.same(a, b)
                && self.sat(d, Sort::Numeric, a) {
                Ok(Some(a))
            } else {
                Ok(None)
            },
            Bop::Div => if self.same(a, b) && self.sat(d, Sort::Quot, a) {
                Ok(Some(a))
            } else {
                Ok(None)
            },
            Bop::Lt | Bop::Lte | Bop::Gt | Bop::Gte | Bop::Eq | Bop::Ne => if self.same(a, b)
                && self.sat(d, Sort::Eq, b) {
                let t = self.intern(Node::Bool)?;
                Ok(Some(t))
            } else {
                Ok(None)
            },
        }
    }
}

} // verus!
