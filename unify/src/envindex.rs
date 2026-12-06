//! The checker's index of which environment symbols mention which variables, so that
//! generalizing looks a handful of variables up instead of scanning the environment. Inside the
//! `verus!` block, verified by `proofs/verus/run.sh`.
//!
//! The index is two tables that must agree: the variables each indexed symbol mentions
//! (`vars`), and the symbols mentioning each variable (`users`). The checker decides what a
//! symbol mentions; this module proves the two tables stay inverse to each other, and that a
//! lookup answers from them.

use std::collections::BTreeSet;
use vstd::prelude::*;

verus! {

/// The index. A symbol and a variable are both ids; a row past the end is empty.
pub struct EnvIndex {
    /// The variables each indexed symbol mentions, by symbol.
    pub vars: Vec<Vec<u32>>,
    /// The symbols mentioning each variable, by variable.
    pub users: Vec<BTreeSet<u32>>,
}

/// What the environment says about a symbol that the index lists for a variable.
pub trait Env {
    /// The symbol is in the environment and does not quantify the variable itself.
    spec fn counts(&self, symbol: u32, var: u32) -> bool;

    fn counts_exec(&self, symbol: u32, var: u32) -> (r: bool)
        ensures
            r == self.counts(symbol, var),
    ;
}

/// Adds `x` to the set of row `i`.
#[verifier::external_body]
#[allow(clippy::ptr_arg)]
fn users_add(users: &mut Vec<BTreeSet<u32>>, i: usize, x: u32)
    requires
        i < old(users)@.len(),
    ensures
        final(users)@.len() == old(users)@.len(),
        final(users)@[i as int]@ == old(users)@[i as int]@.insert(x),
        forall|j: int| 0 <= j < old(users)@.len() && j != i ==> final(users)@[j] == old(users)@[j],
{
    users[i].insert(x);
}

/// Removes `x` from the set of row `i`.
#[verifier::external_body]
#[allow(clippy::ptr_arg)]
fn users_remove(users: &mut Vec<BTreeSet<u32>>, i: usize, x: u32)
    requires
        i < old(users)@.len(),
    ensures
        final(users)@.len() == old(users)@.len(),
        final(users)@[i as int]@ == old(users)@[i as int]@.remove(x),
        forall|j: int| 0 <= j < old(users)@.len() && j != i ==> final(users)@[j] == old(users)@[j],
{
    users[i].remove(&x);
}

/// The members of the set of row `i`.
#[verifier::external_body]
fn users_vec(users: &[BTreeSet<u32>], i: usize) -> (r: Vec<u32>)
    requires
        i < users@.len(),
    ensures
        r@.to_set() == users@[i as int]@,
{
    users[i].iter().copied().collect()
}

/// Whether some member of the set of row `i` counts for `var`.
#[verifier::external_body]
fn users_any<E: Env>(users: &[BTreeSet<u32>], i: usize, env: &E, var: u32) -> (r: bool)
    requires
        i < users@.len(),
    ensures
        r == exists|s: u32| users@[i as int]@.contains(s) && env.counts(s, var),
{
    users[i].iter().any(|s| env.counts_exec(*s, var))
}

/// Adds empty rows until row `i` exists.
fn grow_users(users: &mut Vec<BTreeSet<u32>>, i: usize)
    ensures
        final(users)@.len() > i,
        old(users)@.len() <= final(users)@.len(),
        forall|j: int| 0 <= j < old(users)@.len() ==> final(users)@[j] == old(users)@[j],
        forall|j: int| old(users)@.len() <= j < final(users)@.len() ==> final(users)@[j]@ == Set::<
            u32,
        >::empty(),
{
    while users.len() <= i
        invariant
            forall|j: int| 0 <= j < old(users)@.len() ==> users@[j] == old(users)@[j],
            old(users)@.len() <= users@.len(),
            forall|j: int| old(users)@.len() <= j < users@.len() ==> users@[j]@ == Set::<
                u32,
            >::empty(),
        decreases i + 1 - users.len(),
    {
        users.push(new_set());
    }
}

/// An empty set.
#[verifier::external_body]
fn new_set() -> (s: BTreeSet<u32>)
    ensures
        s@ == Set::<u32>::empty(),
{
    BTreeSet::new()
}

/// Adds empty rows until row `i` exists.
fn grow_vars(vars: &mut Vec<Vec<u32>>, i: usize)
    ensures
        final(vars)@.len() > i,
        old(vars)@.len() <= final(vars)@.len(),
        forall|j: int| 0 <= j < old(vars)@.len() ==> final(vars)@[j] == old(vars)@[j],
        forall|j: int| old(vars)@.len() <= j < final(vars)@.len() ==> final(vars)@[j]@
            == Seq::<u32>::empty(),
{
    while vars.len() <= i
        invariant
            forall|j: int| 0 <= j < old(vars)@.len() ==> vars@[j] == old(vars)@[j],
            old(vars)@.len() <= vars@.len(),
            forall|j: int| old(vars)@.len() <= j < vars@.len() ==> vars@[j]@ == Seq::<u32>::empty(),
        decreases i + 1 - vars.len(),
    {
        vars.push(Vec::new());
    }
}

impl EnvIndex {
    pub open spec fn vars_of(&self, s: u32) -> Seq<u32> {
        if s < self.vars@.len() {
            self.vars@[s as int]@
        } else {
            Seq::empty()
        }
    }

    pub open spec fn users_of(&self, v: u32) -> Set<u32> {
        if v < self.users@.len() {
            self.users@[v as int]@
        } else {
            Set::empty()
        }
    }

    /// The tables are inverse: a symbol lists a variable exactly when the variable lists the
    /// symbol.
    pub open spec fn wf(&self) -> bool {
        forall|v: u32, s: u32|
            #[trigger] self.users_of(v).contains(s) <==> #[trigger] self.vars_of(s).contains(v)
    }

    pub fn new() -> (i: EnvIndex)
        ensures
            i.wf(),
            forall|s: u32| i.vars_of(s) == Seq::<u32>::empty(),
            forall|v: u32| i.users_of(v) == Set::<u32>::empty(),
    {
        EnvIndex { vars: Vec::new(), users: Vec::new() }
    }

    /// Forgets what `sym` mentions.
    pub fn unindex(&mut self, sym: u32)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).vars_of(sym) == Seq::<u32>::empty(),
            forall|s: u32| s != sym ==> #[trigger] final(self).vars_of(s) == old(self).vars_of(s),
            forall|v: u32| #[trigger] final(self).users_of(v) == old(self).users_of(v).remove(sym),
    {
        let ghost before = *self;
        if sym as usize >= self.vars.len() {
            proof {
                assert forall|v: u32| #[trigger] before.users_of(v).remove(sym) =~= before.users_of(v) by {
                    assert(!before.vars_of(sym).contains(v));
                    assert(!before.users_of(v).contains(sym));
                }
            }
            return;
        }
        let list: Vec<u32> = self.vars[sym as usize].clone();
        self.vars.set(sym as usize, Vec::new());
        proof {
            assert(list@ == before.vars_of(sym));
            assert forall|s: u32| s != sym implies #[trigger] self.vars_of(s) == before.vars_of(s) by {}
            assert(self.vars_of(sym) == Seq::<u32>::empty());
        }
        let ghost start = *self;
        let mut k: usize = 0;
        while k < list.len()
            invariant
                k <= list@.len(),
                list@ == before.vars_of(sym),
                self.vars == start.vars,
                before.wf(),
                self.users@.len() == before.users@.len(),
                forall|v: u32|
                    #[trigger] self.users_of(v) == if list@.take(k as int).contains(v) {
                        before.users_of(v).remove(sym)
                    } else {
                        before.users_of(v)
                    },
            decreases list.len() - k,
        {
            let v = list[k] as usize;
            proof {
                assert(before.vars_of(sym).contains(list@[k as int]));
                assert(before.users_of(list@[k as int]).contains(sym));
                assert(list@[k as int] < before.users@.len()) by {
                    if list@[k as int] >= before.users@.len() {
                        assert(before.users_of(list@[k as int]) == Set::<u32>::empty());
                    }
                }
            }
            let ghost prevst = *self;
            users_remove(&mut self.users, v, sym);
            proof {
                assert forall|w: u32| #[trigger] self.users_of(w) == if w == list@[k as int] {
                    prevst.users_of(w).remove(sym)
                } else {
                    prevst.users_of(w)
                } by {
                    if w < prevst.users@.len() && w != list@[k as int] {
                        assert(self.users@[w as int] == prevst.users@[w as int]);
                    }
                }
                assert forall|w: u32|
                    #[trigger] self.users_of(w) == if list@.take(k as int + 1).contains(w) {
                        before.users_of(w).remove(sym)
                    } else {
                        before.users_of(w)
                    } by {
                    lemma_take_step(list@, k as int, w);
                    if w == list@[k as int] {
                        assert(prevst.users_of(w).remove(sym) =~= before.users_of(w).remove(sym));
                    }
                }
            }
            k += 1;
        }
        proof {
            assert forall|s: u32| s != sym implies #[trigger] self.vars_of(s) == before.vars_of(s) by {
                assert(self.vars_of(s) == start.vars_of(s));
            }
            assert(self.vars_of(sym) == start.vars_of(sym));
            assert(list@.take(list@.len() as int) =~= list@);
            assert forall|v: u32| #[trigger] self.users_of(v) == before.users_of(v).remove(sym) by {
                if !before.vars_of(sym).contains(v) {
                    assert(!before.users_of(v).contains(sym));
                    assert(before.users_of(v).remove(sym) =~= before.users_of(v));
                }
            }
            assert forall|v: u32, s: u32|
                #[trigger] self.users_of(v).contains(s) <==> #[trigger] self.vars_of(s).contains(
                    v,
                ) by {
                if s == sym {
                    assert(self.vars_of(sym) == Seq::<u32>::empty());
                } else {
                    assert(self.vars_of(s) == before.vars_of(s));
                }
            }
        }
    }

    /// Records that `sym` mentions each of `free`, a symbol that mentioned nothing until now.
    pub fn index(&mut self, sym: u32, free: Vec<u32>)
        requires
            old(self).wf(),
            old(self).vars_of(sym) == Seq::<u32>::empty(),
        ensures
            final(self).wf(),
            final(self).vars_of(sym) == free@,
            forall|s: u32| s != sym ==> #[trigger] final(self).vars_of(s) == old(self).vars_of(s),
            forall|v: u32|
                #[trigger] final(self).users_of(v) == if free@.contains(v) {
                    old(self).users_of(v).insert(sym)
                } else {
                    old(self).users_of(v)
                },
    {
        let ghost before = *self;
        let mut k: usize = 0;
        while k < free.len()
            invariant
                k <= free@.len(),
                self.vars == before.vars,
                before.wf(),
                forall|v: u32|
                    #[trigger] self.users_of(v) == if free@.take(k as int).contains(v) {
                        before.users_of(v).insert(sym)
                    } else {
                        before.users_of(v)
                    },
            decreases free.len() - k,
        {
            let ghost pre = *self;
            grow_users(&mut self.users, free[k] as usize);
            proof {
                assert forall|w: u32| #[trigger] self.users_of(w) == pre.users_of(w) by {
                    if w < pre.users@.len() {
                        assert(self.users@[w as int] == pre.users@[w as int]);
                    } else if w < self.users@.len() {
                        assert(self.users@[w as int]@ == Set::<u32>::empty());
                    }
                }
            }
            let ghost mid = *self;
            users_add(&mut self.users, free[k] as usize, sym);
            proof {
                assert forall|w: u32|
                    #[trigger] self.users_of(w) == if w == free@[k as int] {
                        mid.users_of(w).insert(sym)
                    } else {
                        mid.users_of(w)
                    } by {
                    if w < mid.users@.len() && w != free@[k as int] {
                        assert(self.users@[w as int] == mid.users@[w as int]);
                    }
                }
                assert forall|w: u32|
                    #[trigger] self.users_of(w) == if free@.take(k as int + 1).contains(w) {
                        before.users_of(w).insert(sym)
                    } else {
                        before.users_of(w)
                    } by {
                    lemma_take_step(free@, k as int, w);
                    assert(mid.users_of(w) == pre.users_of(w));
                    if w == free@[k as int] {
                        if free@.take(k as int).contains(w) {
                            assert(pre.users_of(w) == before.users_of(w).insert(sym));
                            assert(pre.users_of(w).insert(sym) =~= before.users_of(w).insert(sym));
                        }
                    }
                }
            }
            k += 1;
        }
        let ghost after_loop = *self;
        proof {
            assert(free@.take(free@.len() as int) =~= free@);
            assert forall|v: u32|
                #[trigger] after_loop.users_of(v) == if free@.contains(v) {
                    before.users_of(v).insert(sym)
                } else {
                    before.users_of(v)
                } by {}
        }
        grow_vars(&mut self.vars, sym as usize);
        let ghost grown = *self;
        self.vars.set(sym as usize, free);
        proof {
            assert(free@.take(free@.len() as int) =~= free@);
            assert forall|v: u32|
                #[trigger] self.users_of(v) == if free@.contains(v) {
                    before.users_of(v).insert(sym)
                } else {
                    before.users_of(v)
                } by {
                assert(self.users == after_loop.users);
                assert(self.users_of(v) == after_loop.users_of(v));
            }
            assert(before.wf());
            assert forall|s: u32| s != sym implies #[trigger] self.vars_of(s) == before.vars_of(s) by {
                if s < before.vars@.len() {
                    assert(grown.vars@[s as int] == before.vars@[s as int]);
                } else if s < grown.vars@.len() {
                    assert(grown.vars@[s as int]@ == Seq::<u32>::empty());
                }
            }
            assert forall|v: u32, s: u32|
                #[trigger] self.users_of(v).contains(s) <==> #[trigger] self.vars_of(s).contains(
                    v,
                ) by {
                if s == sym {
                    assert(!before.users_of(v).contains(sym)) by {
                        assert(!before.vars_of(sym).contains(v));
                    }
                } else {
                    assert(self.vars_of(s) == before.vars_of(s));
                }
            }
        }
    }

    /// The symbols listed for `var`.
    pub fn users_list(&self, var: u32) -> (r: Vec<u32>)
        requires
            self.wf(),
        ensures
            r@.to_set() == self.users_of(var),
    {
        if (var as usize) < self.users.len() {
            users_vec(&self.users, var as usize)
        } else {
            Vec::new()
        }
    }

    /// Whether some symbol listed for `var` counts, for the environment `env`.
    pub fn mentions<E: Env>(&self, var: u32, env: &E) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == exists|s: u32| self.users_of(var).contains(s) && env.counts(s, var),
    {
        if (var as usize) < self.users.len() {
            users_any(&self.users, var as usize, env, var)
        } else {
            false
        }
    }
}

proof fn lemma_take_step(l: Seq<u32>, k: int, v: u32)
    requires
        0 <= k < l.len(),
    ensures
        l.take(k + 1).contains(v) <==> (l.take(k).contains(v) || v == l[k]),
{
    if v == l[k] {
        assert(l.take(k + 1)[k] == v);
    }
    if l.take(k + 1).contains(v) && v != l[k] {
        let t1 = l.take(k + 1);
        let i = choose|i: int| 0 <= i < t1.len() && t1[i] == v;
        assert(i < k);
        assert(l.take(k)[i] == v);
    }
    if l.take(k).contains(v) {
        let t0 = l.take(k);
        let i = choose|i: int| 0 <= i < t0.len() && t0[i] == v;
        assert(l.take(k + 1)[i] == v);
    }
}

} // verus!

impl Default for EnvIndex {
    fn default() -> Self {
        EnvIndex::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    struct Quantifies(HashSet<(u32, u32)>);

    impl Env for Quantifies {
        fn counts_exec(&self, symbol: u32, var: u32) -> bool {
            !self.0.contains(&(symbol, var))
        }
    }

    fn nothing_quantified() -> Quantifies {
        Quantifies(HashSet::new())
    }

    fn sorted(mut list: Vec<u32>) -> Vec<u32> {
        list.sort_unstable();
        list
    }

    #[test]
    fn a_symbol_is_found_under_each_variable_it_mentions() {
        let mut index = EnvIndex::new();
        index.index(7, vec![1, 2]);
        index.index(8, vec![2]);
        assert_eq!(sorted(index.users_list(1)), [7]);
        assert_eq!(sorted(index.users_list(2)), [7, 8]);
        assert!(index.users_list(3).is_empty());
        assert!(index.mentions(2, &nothing_quantified()));
        assert!(!index.mentions(3, &nothing_quantified()));
    }

    #[test]
    fn unindexing_a_symbol_removes_it_from_every_variable() {
        let mut index = EnvIndex::new();
        index.index(7, vec![1, 2]);
        index.index(8, vec![2]);
        index.unindex(7);
        assert!(index.users_list(1).is_empty());
        assert_eq!(sorted(index.users_list(2)), [8]);
        index.unindex(7);
        assert_eq!(sorted(index.users_list(2)), [8]);
        index.index(7, vec![3]);
        assert_eq!(sorted(index.users_list(3)), [7]);
    }

    #[test]
    fn a_symbol_that_quantifies_the_variable_itself_does_not_count() {
        let mut index = EnvIndex::new();
        index.index(7, vec![1]);
        index.index(8, vec![1]);
        let env = Quantifies(HashSet::from([(7, 1)]));
        assert!(index.mentions(1, &env));
        let env = Quantifies(HashSet::from([(7, 1), (8, 1)]));
        assert!(!index.mentions(1, &env));
    }

    #[test]
    fn one_variable_shared_by_many_symbols_is_indexed_and_cleared_in_near_linear_time() {
        let symbols = 50_000u32;
        let mut index = EnvIndex::new();
        let started = std::time::Instant::now();
        for symbol in 0..symbols {
            index.index(symbol, vec![0, symbol + 1]);
        }
        assert_eq!(index.users_list(0).len(), symbols as usize);
        for symbol in 0..symbols {
            index.unindex(symbol);
        }
        assert!(index.users_list(0).is_empty());
        assert!(started.elapsed() < std::time::Duration::from_secs(5));
    }
}
