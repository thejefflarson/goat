//! The typing context: an ordered stack of schemes with cached free variables. A scheme's body is a
//! number of the type table, so what the context stands for is read over a table (`gamma`).

use super::*;

verus! {

/// A scheme over a number of the table.
pub struct Poly {
    pub tq: BTreeSet<Atom>,
    pub rq: BTreeSet<Atom>,
    pub body: Id,
    pub sk: CSort,
    pub rk: CRKind,
}

impl Poly {
    pub open spec fn read(&self, n: Seq<Node>) -> spec::SScheme {
        spec::SScheme {
            tq: nat_set(self.tq@),
            rq: nat_set(self.rq@),
            body: spec::dec_typ(n, self.body as nat),
            sk: csort_view(self.sk@),
            rk: crkind_view(self.rk@),
        }
    }

    pub fn mono(body: Id) -> (s: Poly)
        ensures
            s.body == body,
            forall|n: Seq<Node>| #[trigger] s.read(n) == spec::sch_mono(spec::dec_typ(n, body as nat)),
    {
        let s = Poly { tq: set_new(), rq: set_new(), body, sk: Vec::new(), rk: Vec::new() };
        proof {
            lemma_nat_set_empty();
            assert forall|n: Seq<Node>| #[trigger] s.read(n) == spec::sch_mono(
                spec::dec_typ(n, body as nat),
            ) by {
                assert(s.read(n).sk =~= spec::sch_mono(spec::dec_typ(n, body as nat)).sk);
                assert(s.read(n).rk =~= spec::sch_mono(spec::dec_typ(n, body as nat)).rk);
            }
        }
        s
    }
}

/// The typing context. Every extension checks that the name is new, so it stays `uniq`: the
/// newest entry is last. `index` finds a name's position, and `ftvs[i]`, `frvs[i]` are the
/// variables free in the schemes of `entries[0..=i]`, so lookups and generalization do not
/// scan the context.
#[cfg_attr(not(verus_keep_ghost), derive(Default))]
pub struct Ctx {
    entries: Vec<(Atom, Arc<Poly>)>,
    index: AtomMap,
    ftvs: Vec<BTreeSet<Atom>>,
    frvs: Vec<BTreeSet<Atom>>,
}

pub(super) open spec fn entries_view(es: Seq<(u32, Arc<Poly>)>, n: Seq<Node>) -> spec::Ctx {
    Seq::new(
        es.len(),
        |i: int| (es[es.len() - 1 - i].0 as nat, (*es[es.len() - 1 - i].1).read(n)),
    )
}

#[allow(non_shorthand_field_patterns)]
impl Ctx {
    /// What the context stands for over the table `n`.
    pub closed spec fn gamma(&self, n: Seq<Node>) -> spec::Ctx {
        entries_view(self.entries@, n)
    }

    pub closed spec fn wf(&self, n: Seq<Node>) -> bool {
        let len = self.entries.len();
        &&& self.ftvs.len() == len
        &&& self.frvs.len() == len
        &&& forall|i: int|
            0 <= i < len ==> #[trigger] self.index.map().contains_key(self.entries@[i].0)
                && self.index.map()[self.entries@[i].0] == i
        &&& forall|a: u32|
            #[trigger] self.index.map().contains_key(a) ==> self.index.map()[a] < len
                && self.entries@[self.index.map()[a] as int].0 == a
        &&& forall|i: int| 0 <= i < len ==> typ_ok(n, (#[trigger] self.entries@[i]).1.body)
        &&& forall|i: int|
            0 <= i < len ==> nat_set(#[trigger] self.ftvs@[i]@) == spec::ftv_ctx(
                self.gamma(n).skip(len - 1 - i),
            )
        &&& forall|i: int|
            0 <= i < len ==> nat_set(#[trigger] self.frvs@[i]@) == spec::frv_ctx(
                self.gamma(n).skip(len - 1 - i),
            )
    }

    /// A table that has grown reads the context as before.
    pub proof fn lemma_grown(&self, old: Seq<Node>, new: Seq<Node>)
        requires
            self.wf(old),
            extends(old, new),
        ensures
            self.wf(new),
            self.gamma(new) == self.gamma(old),
    {
        broadcast use group_table;

        assert forall|i: int| 0 <= i < self.entries.len() implies typ_ok(
            new,
            (#[trigger] self.entries@[i]).1.body,
        ) && (*self.entries@[i].1).read(new) == (*self.entries@[i].1).read(old) by {
            let b = self.entries@[i].1.body;
            assert(typ_ok(old, b));
            assert(new[b as int] == old[b as int]);
        }
        assert(self.gamma(new) =~= self.gamma(old)) by {
            assert forall|i: int| 0 <= i < self.entries.len() implies self.gamma(new)[i]
                == self.gamma(old)[i] by {
                let j = self.entries.len() - 1 - i;
                assert(typ_ok(new, self.entries@[j].1.body));
            }
        }
    }

    pub fn new() -> (c: Ctx)
        ensures
            forall|n: Seq<Node>| #[trigger] c.gamma(n) == Seq::<(nat, spec::SScheme)>::empty(),
            forall|n: Seq<Node>| #[trigger] c.wf(n),
    {
        let c = Ctx {
            entries: Vec::new(),
            index: AtomMap::new(),
            ftvs: Vec::new(),
            frvs: Vec::new(),
        };
        proof {
            assert forall|n: Seq<Node>| #[trigger] c.gamma(n) == Seq::<
                (nat, spec::SScheme),
            >::empty() by {
                assert(c.gamma(n) =~= Seq::<(nat, spec::SScheme)>::empty());
            }
        }
        c
    }

    pub fn has(&self, x: Atom, Ghost(n): Ghost<Seq<Node>>) -> (r: bool)
        requires
            self.wf(n),
        ensures
            r == spec::dom(self.gamma(n)).contains(x as nat),
    {
        proof {
            lemma_dom_contains(self.gamma(n), x as nat);
        }
        let found = self.index.get(x);
        proof {
            if let Some(i) = found {
                let k = self.entries.len() - 1 - i;
                assert(self.gamma(n)[k as int].0 == x as nat);
            }
            if spec::dom(self.gamma(n)).contains(x as nat) {
                let k = choose|k: int|
                    0 <= k < self.gamma(n).len() && (#[trigger] self.gamma(n)[k]).0 == x as nat;
                let i = self.entries.len() - 1 - k;
                assert(self.entries@[i as int].0 == x);
            }
        }
        found.is_some()
    }

    pub fn push(&mut self, x: Atom, s: Poly, tab: &Table) -> (r: bool)
        requires
            old(self).wf(tab.nodes@),
            tab.wf(),
            tab.is_typ(s.body),
        ensures
            final(self).wf(tab.nodes@),
            r ==> final(self).gamma(tab.nodes@) == spec::cons_ctx(
                x as nat,
                s.read(tab.nodes@),
                old(self).gamma(tab.nodes@),
            ),
            r ==> !spec::dom(old(self).gamma(tab.nodes@)).contains(x as nat),
            !r ==> final(self).gamma(tab.nodes@) == old(self).gamma(tab.nodes@),
    {
        let ghost n = tab.nodes@;
        if self.has(x, Ghost(n)) {
            return false;
        }
        let len = self.entries.len();
        let ghost old_view = self.gamma(n);
        proof {
            lemma_nat_set_empty();
            assert(len > 0 ==> old_view.skip(0) =~= old_view);
            assert(len == 0 ==> old_view =~= Seq::<(nat, spec::SScheme)>::empty());
            if len > 0 {
                assert(nat_set(self.ftvs@[len as int - 1]@) == spec::ftv_ctx(old_view));
                assert(nat_set(self.frvs@[len as int - 1]@) == spec::frv_ctx(old_view));
            } else {
                assert(spec::ftv_ctx(old_view) == Set::<nat>::empty());
                assert(spec::frv_ctx(old_view) == Set::<nat>::empty());
            }
        }
        let mut vt = if len == 0 {
            set_new()
        } else {
            set_clone(&self.ftvs[len - 1])
        };
        let mut vr = if len == 0 {
            set_new()
        } else {
            set_clone(&self.frvs[len - 1])
        };
        let ghost vt0 = vt@;
        let ghost vr0 = vr@;
        let mut free_t = set_new();
        let mut seen = PairMap::new();
        proof {
            lemma_nat_set_empty();
        }
        tab.free(false, s.body, &mut free_t, &mut seen);
        set_add_minus(&mut vt, &free_t, &s.tq);
        let mut free_r = set_new();
        let mut seen = PairMap::new();
        tab.free(true, s.body, &mut free_r, &mut seen);
        set_add_minus(&mut vr, &free_r, &s.rq);
        proof {
            lemma_nat_set_union(vt0, free_t@.difference(s.tq@));
            lemma_nat_set_union(vr0, free_r@.difference(s.rq@));
            lemma_nat_set_difference(free_t@, s.tq@);
            lemma_nat_set_difference(free_r@, s.rq@);
            assert(nat_set(free_t@) =~= spec::ftv_typ(tab.typ(s.body)));
            assert(nat_set(free_r@) =~= spec::frv_typ(tab.typ(s.body)));
        }
        let ghost sv = s.read(n);
        let ghost body = s.body;
        let ghost new_view = spec::cons_ctx(x as nat, sv, old_view);
        proof {
            assert(new_view.drop_first() =~= old_view);
            assert(new_view.len() > 0 && new_view[0] == (x as nat, sv));
            assert(nat_set(vt@) =~= spec::ftv_ctx(new_view));
            assert(nat_set(vr@) =~= spec::frv_ctx(new_view));
        }
        let old = replace(self, Ctx::new());
        let ghost es0 = old.entries@;
        let ghost idx0 = old.index.map();
        let ghost ft0 = old.ftvs@;
        let ghost fr0 = old.frvs@;
        let Ctx { mut entries, mut index, mut ftvs, mut frvs } = old;
        entries.push((x, Arc::new(s)));
        ftvs.push(vt);
        frvs.push(vr);
        index.insert(x, len);
        proof {
            lemma_nat_set_empty();
            lemma_dom_contains(old_view, x as nat);
            assert(entries_view(entries@, n) =~= new_view);
            assert forall|i: int| 0 <= i < len + 1 implies typ_ok(n, (#[trigger] entries@[i]).1.body) by {
                if i < len {
                    assert(entries@[i] == es0[i]);
                }
            }
            assert forall|i: int| 0 <= i < len + 1 implies #[trigger] index.map().contains_key(
                entries@[i].0,
            ) && index.map()[entries@[i].0] == i by {
                if i < len {
                    assert(entries@[i] == es0[i]);
                    let k = len - 1 - i;
                    assert(old_view[k as int].0 == es0[i].0 as nat);
                }
            }
            assert forall|a: u32| #[trigger] index.map().contains_key(a) implies index.map()[a]
                < len + 1 && entries@[index.map()[a] as int].0 == a by {
                if a != x {
                    assert(idx0.contains_key(a));
                }
            }
            assert forall|i: int| 0 <= i < len + 1 implies nat_set(#[trigger] ftvs@[i]@)
                == spec::ftv_ctx(new_view.skip(len as int - i)) by {
                if i < len {
                    assert(new_view.skip(len as int - i) =~= old_view.skip(len as int - 1 - i));
                } else {
                    assert(new_view.skip(0) =~= new_view);
                    if len > 0 {
                        assert(old_view.skip(0) =~= old_view);
                    } else {
                        assert(old_view =~= Seq::<(nat, spec::SScheme)>::empty());
                    }
                }
            }
            assert forall|i: int| 0 <= i < len + 1 implies nat_set(#[trigger] frvs@[i]@)
                == spec::frv_ctx(new_view.skip(len as int - i)) by {
                if i < len {
                    assert(new_view.skip(len as int - i) =~= old_view.skip(len as int - 1 - i));
                } else {
                    assert(new_view.skip(0) =~= new_view);
                    if len > 0 {
                        assert(old_view.skip(0) =~= old_view);
                    } else {
                        assert(old_view =~= Seq::<(nat, spec::SScheme)>::empty());
                    }
                }
            }
        }
        *self = Ctx { entries, index, ftvs, frvs };
        true
    }

    /// The type variables free in some scheme of the context.
    pub fn ftv(&self, Ghost(n): Ghost<Seq<Node>>) -> (out: BTreeSet<Atom>)
        requires
            self.wf(n),
        ensures
            nat_set(out@) == spec::ftv_ctx(self.gamma(n)),
    {
        proof {
            lemma_nat_set_empty();
        }
        let len = self.entries.len();
        if len == 0 {
            proof {
                assert(self.gamma(n) =~= Seq::<(nat, spec::SScheme)>::empty());
            }
            set_new()
        } else {
            proof {
                assert(self.gamma(n).skip(0) =~= self.gamma(n));
            }
            set_clone(&self.ftvs[len - 1])
        }
    }

    /// The row variables free in some scheme of the context.
    pub fn frv(&self, Ghost(n): Ghost<Seq<Node>>) -> (out: BTreeSet<Atom>)
        requires
            self.wf(n),
        ensures
            nat_set(out@) == spec::frv_ctx(self.gamma(n)),
    {
        proof {
            lemma_nat_set_empty();
        }
        let len = self.entries.len();
        if len == 0 {
            proof {
                assert(self.gamma(n) =~= Seq::<(nat, spec::SScheme)>::empty());
            }
            set_new()
        } else {
            proof {
                assert(self.gamma(n).skip(0) =~= self.gamma(n));
            }
            set_clone(&self.frvs[len - 1])
        }
    }

    pub fn pop(&mut self, Ghost(n): Ghost<Seq<Node>>)
        requires
            old(self).wf(n),
            old(self).gamma(n).len() > 0,
        ensures
            final(self).wf(n),
            final(self).gamma(n) == old(self).gamma(n).drop_first(),
    {
        let old = replace(self, Ctx::new());
        let ghost old_view = old.gamma(n);
        let ghost es0 = old.entries@;
        let ghost idx0 = old.index.map();
        let ghost index0 = old.index;
        let Ctx { mut entries, mut index, mut ftvs, mut frvs } = old;
        let ghost len = entries@.len();
        let last = entries.pop();
        let _ = ftvs.pop();
        let _ = frvs.pop();
        let Some((x, _)) = last else {
            return;
        };
        index.remove(x);
        proof {
            let new_view = old_view.drop_first();
            assert(entries_view(entries@, n) =~= new_view);
            assert(x == es0[len as int - 1].0);
            assert forall|i: int| 0 <= i < len - 1 implies #[trigger] index.map().contains_key(
                entries@[i].0,
            ) && index.map()[entries@[i].0] == i by {
                assert(entries@[i] == es0[i]);
                assert(index0.map().contains_key(es0[i].0));
                assert(index0.map().contains_key(es0[len as int - 1].0));
                assert(idx0[es0[i].0] == i);
                assert(idx0[x] == len - 1);
            }
            assert forall|a: u32| #[trigger] index.map().contains_key(a) implies index.map()[a]
                < len - 1 && entries@[index.map()[a] as int].0 == a by {
                assert(idx0.contains_key(a));
            }
            assert forall|i: int| 0 <= i < len - 1 implies typ_ok(n, (#[trigger] entries@[i]).1.body) by {
                assert(entries@[i] == es0[i]);
            }
            assert forall|i: int| 0 <= i < len - 1 implies nat_set(#[trigger] ftvs@[i]@)
                == spec::ftv_ctx(new_view.skip(len as int - 2 - i)) by {
                assert(new_view.skip(len as int - 2 - i) =~= old_view.skip(len as int - 1 - i));
            }
            assert forall|i: int| 0 <= i < len - 1 implies nat_set(#[trigger] frvs@[i]@)
                == spec::frv_ctx(new_view.skip(len as int - 2 - i)) by {
                assert(new_view.skip(len as int - 2 - i) =~= old_view.skip(len as int - 1 - i));
            }
        }
        *self = Ctx { entries, index, ftvs, frvs };
    }

    pub fn get(&self, x: Atom, Ghost(n): Ghost<Seq<Node>>) -> (r: Option<Arc<Poly>>)
        requires
            self.wf(n),
        ensures
            match r {
                Some(s) => spec::binds(x as nat, (*s).read(n), self.gamma(n)) && typ_ok(n, s.body),
                None => !spec::dom(self.gamma(n)).contains(x as nat),
            },
    {
        proof {
            lemma_dom_contains(self.gamma(n), x as nat);
        }
        match self.index.get(x) {
            Some(i) => {
                proof {
                    let k = self.entries.len() - 1 - i;
                    assert(self.gamma(n)[k as int] == (x as nat, (*self.entries@[i as int].1).read(n)));
                }
                Some(Arc::clone(&self.entries[i].1))
            },
            None => {
                proof {
                    if spec::dom(self.gamma(n)).contains(x as nat) {
                        let k = choose|k: int|
                            0 <= k < self.gamma(n).len() && (#[trigger] self.gamma(n)[k]).0 == x as nat;
                        assert(self.entries@[self.entries.len() - 1 - k].0 == x);
                    }
                }
                None
            },
        }
    }
}

} // verus!
