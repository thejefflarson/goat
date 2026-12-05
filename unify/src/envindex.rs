//! The checker's index of which environment symbols mention which variables, so that
//! generalizing looks a handful of variables up instead of scanning the environment. Inside the
//! `verus!` block, verified by `proofs/verus/run.sh`.
//!
//! The index is two tables that must agree: the variables each indexed symbol mentions
//! (`vars`), and the symbols mentioning each variable (`users`). The checker decides what a
//! symbol mentions; this module proves the two tables stay inverse to each other, and that a
//! lookup answers from them.

use crate::table::Table;
use vstd::prelude::*;

verus! {

/// The index. A symbol and a variable are both ids.
pub struct EnvIndex {
    /// The variables each indexed symbol mentions.
    pub vars: Table<Vec<u32>>,
    /// The symbols mentioning each variable.
    pub users: Table<Vec<u32>>,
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

impl EnvIndex {
    pub open spec fn vars_of(&self, s: u32) -> Seq<u32> {
        match self.vars.reading(s) {
            Some(l) => l@,
            None => Seq::empty(),
        }
    }

    pub open spec fn users_of(&self, v: u32) -> Seq<u32> {
        match self.users.reading(v) {
            Some(l) => l@,
            None => Seq::empty(),
        }
    }

    /// Both tables are well formed and read in the present, and the tables are inverse: a
    /// symbol lists a variable exactly when the variable lists the symbol.
    pub open spec fn wf(&self) -> bool {
        &&& self.vars.wf()
        &&& self.users.wf()
        &&& self.vars.at_view() == u32::MAX
        &&& self.users.at_view() == u32::MAX
        &&& forall|v: u32, s: u32|
            #[trigger] self.users_of(v).contains(s) <==> #[trigger] self.vars_of(s).contains(v)
    }

    pub fn new() -> (i: EnvIndex)
        ensures
            i.wf(),
            forall|s: u32| i.vars_of(s) == Seq::<u32>::empty(),
            forall|v: u32| i.users_of(v) == Seq::<u32>::empty(),
    {
        let i = EnvIndex { vars: Table::untracked(), users: Table::untracked() };
        proof {
            assert forall|s: u32| #[trigger] i.vars.reading(s) is None by {
                i.vars.lemma_reading_is_at_view(s);
            }
            assert forall|v: u32| #[trigger] i.users.reading(v) is None by {
                i.users.lemma_reading_is_at_view(v);
            }
            assert forall|s: u32| i.vars_of(s) == Seq::<u32>::empty() by {}
            assert forall|v: u32| i.users_of(v) == Seq::<u32>::empty() by {}
        }
        i
    }
}

/// `l` without the symbol `x`.
pub open spec fn drop_sym(l: Seq<u32>, x: u32) -> Seq<u32> {
    l.filter(|y: u32| y != x)
}

/// The list a table holds at `k`, empty where it holds none.
pub open spec fn seq_at(t: &Table<Vec<u32>>, k: u32) -> Seq<u32> {
    match t.reading(k) {
        Some(l) => l@,
        None => Seq::empty(),
    }
}

/// Removes `x` from the list at `key`, dropping the entry when it empties.
fn remove_from(t: &mut Table<Vec<u32>>, key: u32, x: u32)
    requires
        old(t).wf(),
        old(t).at_view() == u32::MAX,
    ensures
        final(t).wf(),
        final(t).at_view() == u32::MAX,
        forall|k: u32| k != key ==> #[trigger] seq_at(final(t), k) == seq_at(old(t), k),
        seq_at(final(t), key) == drop_sym(seq_at(old(t), key), x),
{
    let ghost before = *t;
    match t.remove(&key) {
        None => {
            proof {
                assert(seq_at(&before, key) == Seq::<u32>::empty());
                assert(drop_sym(Seq::<u32>::empty(), x) =~= Seq::<u32>::empty());
            }
        },
        Some(list) => {
            let ghost mid = *t;
            proof {
                mid.lemma_write_reads_opt(before, key, None);
                assert(list@ == before.reading(key)->Some_0@);
            }
            let mut kept: Vec<u32> = Vec::new();
            let mut i: usize = 0;
            while i < list.len()
                invariant
                    i <= list@.len(),
                    kept@ == drop_sym(list@.take(i as int), x),
                decreases list.len() - i,
            {
                proof {
                    let pre = list@.take(i as int + 1);
                    assert(pre.drop_last() =~= list@.take(i as int));
                    assert(pre.last() == list@[i as int]);
                    reveal(Seq::filter);
                }
                if list[i] != x {
                    kept.push(list[i]);
                }
                i += 1;
            }
            proof {
                assert(list@.take(list@.len() as int) =~= list@);
            }
            if !kept.is_empty() {
                t.insert(key, kept);
                proof {
                    t.lemma_write_reads_opt(mid, key, Some(kept));
                }
            }
        },
    }
}

/// Appends `x` to the list at `key`.
pub fn add_to(t: &mut Table<Vec<u32>>, key: u32, x: u32)
    requires
        old(t).wf(),
        old(t).at_view() == u32::MAX,
    ensures
        final(t).wf(),
        final(t).at_view() == u32::MAX,
        forall|k: u32| k != key ==> #[trigger] seq_at(final(t), k) == seq_at(old(t), k),
        seq_at(final(t), key) == seq_at(old(t), key).push(x),
{
    let ghost before = *t;
    let mut list: Vec<u32> = t.remove(&key).unwrap_or_default();
    let ghost mid = *t;
    proof {
        if before.reading(key) is Some {
            mid.lemma_write_reads_opt(before, key, None);
            assert(list@ == before.reading(key)->Some_0@);
        } else {
            assert(*t == before);
        }
    }
    list.push(x);
    t.insert(key, list);
    proof {
        t.lemma_write_reads_opt(mid, key, Some(list));
    }
}

proof fn lemma_filter_contains(s: Seq<u32>, x: u32, y: u32)
    ensures
        drop_sym(s, x).contains(y) <==> (s.contains(y) && y != x),
    decreases s.len(),
{
    if s.len() > 0 {
        reveal(Seq::filter);
        lemma_filter_contains(s.drop_last(), x, y);
        let f = drop_sym(s.drop_last(), x);
        if s.last() != x {
            assert(drop_sym(s, x) =~= f.push(s.last()));
            assert(f.push(s.last()).contains(y) <==> (f.contains(y) || y == s.last())) by {
                if y == s.last() {
                    assert(f.push(s.last())[f.len() as int] == y);
                }
                if f.push(s.last()).contains(y) && y != s.last() {
                    let i = choose|i: int| 0 <= i < f.push(s.last()).len() && f.push(s.last())[i] == y;
                    assert(f[i] == y);
                }
                if f.contains(y) {
                    let i = choose|i: int| 0 <= i < f.len() && f[i] == y;
                    assert(f.push(s.last())[i] == y);
                }
            }
            assert(s.contains(y) <==> (s.drop_last().contains(y) || y == s.last())) by {
                if y == s.last() {
                    assert(s[s.len() - 1] == y);
                }
                if s.contains(y) && y != s.last() {
                    let i = choose|i: int| 0 <= i < s.len() && s[i] == y;
                    assert(s.drop_last()[i] == y);
                }
                if s.drop_last().contains(y) {
                    let i = choose|i: int| 0 <= i < s.drop_last().len() && s.drop_last()[i] == y;
                    assert(s[i] == y);
                }
            }
        } else {
            assert(drop_sym(s, x) =~= f);
            assert(s.contains(y) <==> (s.drop_last().contains(y) || y == s.last())) by {
                if y == s.last() {
                    assert(s[s.len() - 1] == y);
                }
                if s.contains(y) && y != s.last() {
                    let i = choose|i: int| 0 <= i < s.len() && s[i] == y;
                    assert(s.drop_last()[i] == y);
                }
                if s.drop_last().contains(y) {
                    let i = choose|i: int| 0 <= i < s.drop_last().len() && s.drop_last()[i] == y;
                    assert(s[i] == y);
                }
            }
        }
    }
}

proof fn lemma_filter_absent(s: Seq<u32>, x: u32)
    requires
        !s.contains(x),
    ensures
        drop_sym(s, x) =~= s,
    decreases s.len(),
{
    if s.len() > 0 {
        reveal(Seq::filter);
        assert(!s.drop_last().contains(x)) by {
            if s.drop_last().contains(x) {
                let i = choose|i: int| 0 <= i < s.drop_last().len() && s.drop_last()[i] == x;
                assert(s[i] == x);
            }
        }
        lemma_filter_absent(s.drop_last(), x);
        assert(s.last() != x) by {
            assert(s[s.len() - 1] == s.last());
        }
        assert(drop_sym(s, x) =~= drop_sym(s.drop_last(), x).push(s.last()));
        assert(s.drop_last().push(s.last()) =~= s);
    }
}

proof fn lemma_filter_idem(s: Seq<u32>, x: u32)
    ensures
        drop_sym(drop_sym(s, x), x) =~= drop_sym(s, x),
{
    let f = drop_sym(s, x);
    assert(!f.contains(x)) by {
        lemma_filter_contains(s, x, x);
    }
    lemma_filter_absent(f, x);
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

impl EnvIndex {

    /// Forgets what `sym` mentions.
    pub fn unindex(&mut self, sym: u32)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).vars_of(sym) == Seq::<u32>::empty(),
            forall|s: u32| s != sym ==> #[trigger] final(self).vars_of(s) == old(self).vars_of(s),
            forall|v: u32|
                #[trigger] final(self).users_of(v) == drop_sym(old(self).users_of(v), sym),
    {
        let ghost before = *self;
        let list = match self.vars.remove(&sym) {
            Some(l) => l,
            None => {
                proof {
                    assert forall|v: u32|
                        #[trigger] drop_sym(before.users_of(v), sym) =~= before.users_of(
                            v,
                        ) by {
                        assert(before.vars_of(sym) == Seq::<u32>::empty());
                        assert(!before.vars_of(sym).contains(v));
                        assert(before.wf());
                        assert(!before.users_of(v).contains(sym));
                        lemma_filter_absent(before.users_of(v), sym);
                    }
                    assert(*self == before);
                }
                return;
            },
        };
        let ghost mid_vars = self.vars;
        proof {
            mid_vars.lemma_write_reads_opt(before.vars, sym, None);
            assert(list@ == before.vars_of(sym));
        }
        let mut k: usize = 0;
        while k < list.len()
            invariant
                k <= list@.len(),
                self.vars == mid_vars,
                self.users.wf(),
                self.users.at_view() == u32::MAX,
                list@ == before.vars_of(sym),
                forall|v: u32|
                    #[trigger] seq_at(&self.users, v) == if list@.take(k as int).contains(v) {
                        drop_sym(seq_at(&before.users, v), sym)
                    } else {
                        seq_at(&before.users, v)
                    },
            decreases list.len() - k,
        {
            let ghost prev = self.users;
            remove_from(&mut self.users, list[k], sym);
            proof {
                assert forall|v: u32|
                    #[trigger] seq_at(&self.users, v) == if list@.take(k as int + 1).contains(v) {
                        drop_sym(seq_at(&before.users, v), sym)
                    } else {
                        seq_at(&before.users, v)
                    } by {
                    lemma_take_step(list@, k as int, v);
                    if v == list@[k as int] {
                        lemma_filter_idem(seq_at(&before.users, v), sym);
                    }
                }
            }
            k += 1;
        }
        proof {
            assert(list@.take(list@.len() as int) =~= list@);
            assert forall|v: u32|
                #[trigger] self.users_of(v) == drop_sym(before.users_of(v), sym) by {
                assert(self.users_of(v) == seq_at(&self.users, v));
                assert(before.users_of(v) == seq_at(&before.users, v));
                assert(list@.take(list@.len() as int).contains(v) == before.vars_of(sym).contains(v));
                if !before.vars_of(sym).contains(v) {
                    assert(!before.users_of(v).contains(sym));
                    lemma_filter_absent(before.users_of(v), sym);
                }
            }
            assert forall|v: u32, s: u32|
                #[trigger] self.users_of(v).contains(s) <==> #[trigger] self.vars_of(s).contains(
                    v,
                ) by {
                lemma_filter_contains(before.users_of(v), sym, s);
                if s == sym {
                    assert(self.vars_of(sym) == Seq::<u32>::empty());
                } else {
                    assert(self.vars_of(s) == before.vars_of(s));
                }
            }
        }
    }
}

proof fn lemma_push_contains(s: Seq<u32>, x: u32, y: u32)
    ensures
        s.push(x).contains(y) <==> (s.contains(y) || y == x),
{
    if y == x {
        assert(s.push(x)[s.len() as int] == y);
    }
    if s.push(x).contains(y) && y != x {
        let t = s.push(x);
        let i = choose|i: int| 0 <= i < t.len() && t[i] == y;
        assert(s[i] == y);
    }
    if s.contains(y) {
        let i = choose|i: int| 0 <= i < s.len() && s[i] == y;
        assert(s.push(x)[i] == y);
    }
}

impl EnvIndex {
    /// Records that `sym` mentions each of `free`, a symbol that mentioned nothing until now.
    pub fn index(&mut self, sym: u32, free: Vec<u32>)
        requires
            old(self).wf(),
            old(self).vars_of(sym) == Seq::<u32>::empty(),
            free@.no_duplicates(),
        ensures
            final(self).wf(),
            final(self).vars_of(sym) == free@,
            forall|s: u32| s != sym ==> #[trigger] final(self).vars_of(s) == old(self).vars_of(s),
            forall|v: u32|
                #[trigger] final(self).users_of(v) == if free@.contains(v) {
                    old(self).users_of(v).push(sym)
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
                self.users.wf(),
                self.users.at_view() == u32::MAX,
                free@.no_duplicates(),
                forall|v: u32|
                    #[trigger] seq_at(&self.users, v) == if free@.take(k as int).contains(v) {
                        seq_at(&before.users, v).push(sym)
                    } else {
                        seq_at(&before.users, v)
                    },
            decreases free.len() - k,
        {
            proof {
                assert(!free@.take(k as int).contains(free@[k as int])) by {
                    let t0 = free@.take(k as int);
                    if t0.contains(free@[k as int]) {
                        let i = choose|i: int| 0 <= i < t0.len() && t0[i] == free@[k as int];
                        assert(free@[i] == free@[k as int]);
                    }
                }
            }
            add_to(&mut self.users, free[k], sym);
            proof {
                assert forall|v: u32|
                    #[trigger] seq_at(&self.users, v) == if free@.take(k as int + 1).contains(v) {
                        seq_at(&before.users, v).push(sym)
                    } else {
                        seq_at(&before.users, v)
                    } by {
                    lemma_take_step(free@, k as int, v);
                }
            }
            k += 1;
        }
        let ghost mid = self.vars;
        self.vars.insert(sym, free);
        proof {
            self.vars.lemma_write_reads_opt(mid, sym, Some(free));
            assert(free@.take(free@.len() as int) =~= free@);
            assert forall|v: u32, s: u32|
                #[trigger] self.users_of(v).contains(s) <==> #[trigger] self.vars_of(s).contains(
                    v,
                ) by {
                assert(self.users_of(v) == seq_at(&self.users, v));
                assert(before.users_of(v) == seq_at(&before.users, v));
                if free@.contains(v) {
                    lemma_push_contains(before.users_of(v), sym, s);
                }
                if s != sym {
                    assert(self.vars_of(s) == before.vars_of(s));
                } else {
                    assert(before.vars_of(sym) == Seq::<u32>::empty());
                    assert(!before.vars_of(sym).contains(v));
                    assert(before.wf());
                    assert(!before.users_of(v).contains(sym));
                }
            }
            assert forall|v: u32|
                #[trigger] self.users_of(v) == if free@.contains(v) {
                    before.users_of(v).push(sym)
                } else {
                    before.users_of(v)
                } by {
                assert(self.users_of(v) == seq_at(&self.users, v));
                assert(before.users_of(v) == seq_at(&before.users, v));
            }
        }
    }

    /// The symbols listed for `var`.
    pub fn users_list(&self, var: u32) -> (r: Vec<u32>)
        requires
            self.wf(),
        ensures
            r@ == self.users_of(var),
    {
        proof {
            self.users.lemma_reading_is_at_view(var);
        }
        match self.users.get(&var) {
            None => Vec::new(),
            Some(list) => list.clone(),
        }
    }

    /// Whether some symbol listed for `var` counts, for the environment `env`.
    pub fn mentions<E: Env>(&self, var: u32, env: &E) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == exists|i: int|
                0 <= i < self.users_of(var).len() && env.counts(#[trigger] self.users_of(var)[i], var),
    {
        proof {
            self.users.lemma_reading_is_at_view(var);
        }
        match self.users.get(&var) {
            None => false,
            Some(list) => {
                let mut i: usize = 0;
                while i < list.len()
                    invariant
                        i <= list@.len(),
                        list@ == self.users_of(var),
                        forall|j: int| 0 <= j < i ==> !env.counts(#[trigger] list@[j], var),
                    decreases list.len() - i,
                {
                    if env.counts_exec(list[i], var) {
                        return true;
                    }
                    i += 1;
                }
                false
            },
        }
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

    #[test]
    fn a_symbol_is_found_under_each_variable_it_mentions() {
        let mut index = EnvIndex::new();
        index.index(7, vec![1, 2]);
        index.index(8, vec![2]);
        assert_eq!(index.users_list(1), [7]);
        assert_eq!(index.users_list(2), [7, 8]);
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
        assert_eq!(index.users_list(2), [8]);
        index.unindex(7);
        assert_eq!(index.users_list(2), [8]);
        index.index(7, vec![3]);
        assert_eq!(index.users_list(3), [7]);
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
}
