//! The typing context: an ordered stack of schemes with cached free variables.

use super::*;

verus! {

/// The typing context. Every extension checks that the name is new, so it stays `uniq`: the
/// newest entry is last. `index` finds a name's position, and `ftvs[i]`, `frvs[i]` are the
/// variables free in the schemes of `entries[0..=i]`, so lookups and generalization do not
/// scan the context.
#[cfg_attr(not(verus_keep_ghost), derive(Default))]
pub struct Ctx {
    entries: Vec<(Atom, Arc<Scheme>)>,
    index: AtomMap,
    ftvs: Vec<BTreeSet<Atom>>,
    frvs: Vec<BTreeSet<Atom>>,
}

pub(super) open spec fn entries_view(es: Seq<(u32, Arc<Scheme>)>) -> spec::Ctx {
    Seq::new(es.len(), |i: int| (es[es.len() - 1 - i].0 as nat, (*es[es.len() - 1 - i].1)@))
}

#[cfg(verus_keep_ghost)]
impl View for Ctx {
    type V = spec::Ctx;

    closed spec fn view(&self) -> spec::Ctx {
        entries_view(self.entries@)
    }
}

#[allow(non_shorthand_field_patterns)]
impl Ctx {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        let n = self.entries.len();
        &&& self.ftvs.len() == n
        &&& self.frvs.len() == n
        &&& forall|i: int|
            0 <= i < n ==> #[trigger] self.index.map().contains_key(self.entries@[i].0)
                && self.index.map()[self.entries@[i].0] == i
        &&& forall|a: u32|
            #[trigger] self.index.map().contains_key(a) ==> self.index.map()[a] < n
                && self.entries@[self.index.map()[a] as int].0 == a
        &&& forall|i: int|
            0 <= i < n ==> nat_set(#[trigger] self.ftvs@[i]@) == spec::ftv_ctx(
                self@.skip(n - 1 - i),
            )
        &&& forall|i: int|
            0 <= i < n ==> nat_set(#[trigger] self.frvs@[i]@) == spec::frv_ctx(
                self@.skip(n - 1 - i),
            )
    }

    pub fn new() -> (c: Ctx)
        ensures
            c@ == Seq::<(nat, spec::SScheme)>::empty(),
    {
        let c = Ctx {
            entries: Vec::new(),
            index: AtomMap::new(),
            ftvs: Vec::new(),
            frvs: Vec::new(),
        };
        proof {
            assert(c@ =~= Seq::<(nat, spec::SScheme)>::empty());
        }
        c
    }

    pub fn has(&self, x: Atom) -> (r: bool)
        ensures
            r == spec::dom(self@).contains(x as nat),
    {
        proof {
            use_type_invariant(self);
            lemma_dom_contains(self@, x as nat);
        }
        let found = self.index.get(x);
        proof {
            if let Some(i) = found {
                let k = self.entries.len() - 1 - i;
                assert(self@[k as int].0 == x as nat);
            }
            if spec::dom(self@).contains(x as nat) {
                let k = choose|k: int| 0 <= k < self@.len() && (#[trigger] self@[k]).0 == x as nat;
                let i = self.entries.len() - 1 - k;
                assert(self.entries@[i as int].0 == x);
            }
        }
        found.is_some()
    }

    pub fn push(&mut self, x: Atom, s: Scheme) -> (r: bool)
        ensures
            r ==> final(self)@ == spec::cons_ctx(x as nat, s@, old(self)@),
            r ==> !spec::dom(old(self)@).contains(x as nat),
            !r ==> final(self)@ == old(self)@,
    {
        proof {
            use_type_invariant(&*self);
        }
        if self.has(x) {
            return false;
        }
        let len = self.entries.len();
        let ghost old_view = self@;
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
        s.ftv(&mut vt);
        s.frv(&mut vr);
        let ghost new_view = spec::cons_ctx(x as nat, s@, old_view);
        proof {
            assert(new_view.drop_first() =~= old_view);
            assert(new_view.len() > 0 && new_view[0] == (x as nat, s@));
            assert(nat_set(vt@) =~= spec::ftv_ctx(new_view));
            assert(nat_set(vr@) =~= spec::frv_ctx(new_view));
        }
        let old = replace(self, Ctx::new());
        proof {
            use_type_invariant(&old);
        }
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
            assert(entries_view(entries@) =~= new_view);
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
    pub fn ftv(&self) -> (out: BTreeSet<Atom>)
        ensures
            nat_set(out@) == spec::ftv_ctx(self@),
    {
        proof {
            use_type_invariant(self);
            lemma_nat_set_empty();
        }
        let len = self.entries.len();
        if len == 0 {
            proof {
                assert(self@ =~= Seq::<(nat, spec::SScheme)>::empty());
            }
            set_new()
        } else {
            proof {
                assert(self@.skip(0) =~= self@);
            }
            set_clone(&self.ftvs[len - 1])
        }
    }

    /// The row variables free in some scheme of the context.
    pub fn frv(&self) -> (out: BTreeSet<Atom>)
        ensures
            nat_set(out@) == spec::frv_ctx(self@),
    {
        proof {
            use_type_invariant(self);
            lemma_nat_set_empty();
        }
        let len = self.entries.len();
        if len == 0 {
            proof {
                assert(self@ =~= Seq::<(nat, spec::SScheme)>::empty());
            }
            set_new()
        } else {
            proof {
                assert(self@.skip(0) =~= self@);
            }
            set_clone(&self.frvs[len - 1])
        }
    }

    pub fn pop(&mut self)
        requires
            old(self)@.len() > 0,
        ensures
            final(self)@ == old(self)@.drop_first(),
    {
        let old = replace(self, Ctx::new());
        proof {
            use_type_invariant(&old);
        }
        let ghost old_view = old@;
        let ghost es0 = old.entries@;
        let ghost idx0 = old.index.map();
        let Ctx { mut entries, mut index, mut ftvs, mut frvs } = old;
        let ghost n = entries@.len();
        let last = entries.pop();
        let _ = ftvs.pop();
        let _ = frvs.pop();
        let Some((x, _)) = last else {
            return;
        };
        index.remove(x);
        proof {
            let new_view = old_view.drop_first();
            assert(entries_view(entries@) =~= new_view);
            assert(x == es0[n as int - 1].0);
            assert forall|i: int| 0 <= i < n - 1 implies #[trigger] index.map().contains_key(
                entries@[i].0,
            ) && index.map()[entries@[i].0] == i by {
                assert(entries@[i] == es0[i]);
                assert(old.index.map().contains_key(old.entries@[i].0));
                assert(old.index.map().contains_key(old.entries@[n as int - 1].0));
                assert(idx0[es0[i].0] == i);
                assert(idx0[x] == n - 1);
            }
            assert forall|a: u32| #[trigger] index.map().contains_key(a) implies index.map()[a]
                < n - 1 && entries@[index.map()[a] as int].0 == a by {
                assert(idx0.contains_key(a));
            }
            assert forall|i: int| 0 <= i < n - 1 implies nat_set(#[trigger] ftvs@[i]@)
                == spec::ftv_ctx(new_view.skip(n as int - 2 - i)) by {
                assert(new_view.skip(n as int - 2 - i) =~= old_view.skip(n as int - 1 - i));
            }
            assert forall|i: int| 0 <= i < n - 1 implies nat_set(#[trigger] frvs@[i]@)
                == spec::frv_ctx(new_view.skip(n as int - 2 - i)) by {
                assert(new_view.skip(n as int - 2 - i) =~= old_view.skip(n as int - 1 - i));
            }
        }
        *self = Ctx { entries, index, ftvs, frvs };
    }

    pub fn get(&self, x: Atom) -> (r: Option<Arc<Scheme>>)
        ensures
            match r {
                Some(s) => spec::binds(x as nat, (*s)@, self@),
                None => !spec::dom(self@).contains(x as nat),
            },
    {
        proof {
            use_type_invariant(self);
            lemma_dom_contains(self@, x as nat);
        }
        match self.index.get(x) {
            Some(i) => {
                proof {
                    let k = self.entries.len() - 1 - i;
                    assert(self@[k as int] == (x as nat, (*self.entries@[i as int].1)@));
                }
                Some(Arc::clone(&self.entries[i].1))
            },
            None => {
                proof {
                    if spec::dom(self@).contains(x as nat) {
                        let k = choose|k: int| 0 <= k < self@.len() && (#[trigger] self@[k]).0 == x as nat;
                        assert(self.entries@[self.entries.len() - 1 - k].0 == x);
                    }
                }
                None
            },
        }
    }
}

} // verus!
