//! Reachability in the graph a binding's held equations form: an equation points at each equation
//! whose field variable its value mentions, and an entry that can reach itself is decided absent.
//! Inside the `verus!` block, verified by `proofs/verus/run.sh`.

use vstd::prelude::*;

verus! {

broadcast use vstd::set::lemma_set_insert_len;

/// `b` is a successor of `a`.
pub open spec fn edge(g: &Vec<Vec<u32>>, a: u32, b: u32) -> bool {
    a < g@.len() && g@[a as int]@.contains(b)
}

/// A walk of exactly `n` steps from `a` to `b`.
pub open spec fn walk(g: &Vec<Vec<u32>>, a: u32, b: u32, n: nat) -> bool
    decreases n,
{
    if n == 0 {
        a == b
    } else {
        exists|c: u32| edge(g, a, c) && walk(g, c, b, (n - 1) as nat)
    }
}

/// `b` is reachable from `a` in one step or more.
pub open spec fn reachable(g: &Vec<Vec<u32>>, a: u32, b: u32) -> bool {
    exists|n: nat| n >= 1 && walk(g, a, b, n)
}

/// Every edge ends at a node of the graph.
pub open spec fn closed(g: &Vec<Vec<u32>>) -> bool {
    forall|a: int, k: int|
        0 <= a < g@.len() && 0 <= k < g@[a]@.len() ==> (#[trigger] g@[a]@[k]) < g@.len()
}

proof fn lemma_edge_in(g: &Vec<Vec<u32>>, a: u32, b: u32)
    requires
        closed(g),
        edge(g, a, b),
    ensures
        b < g@.len(),
{
    let k = choose|k: int| 0 <= k < g@[a as int]@.len() && g@[a as int]@[k] == b;
    assert(g@[a as int]@[k] < g@.len());
}

proof fn lemma_pop(old: Seq<u32>, new: Seq<u32>, x: u32)
    requires
        old.len() > 0,
        old.no_duplicates(),
        new == old.drop_last(),
        x == old.last(),
    ensures
        !new.contains(x),
        forall|a: u32| a != x ==> (new.contains(a) <==> old.contains(a)),
        new.no_duplicates(),
        forall|k: int| 0 <= k < new.len() ==> new[k] == old[k],
{
    assert forall|a: u32| a != x implies (new.contains(a) <==> old.contains(a)) by {
        if old.contains(a) {
            let k = choose|k: int| 0 <= k < old.len() && old[k] == a;
            assert(k < old.len() - 1);
            assert(new[k] == a);
        }
    }
    assert(!new.contains(x)) by {
        if new.contains(x) {
            let k = choose|k: int| 0 <= k < new.len() && new[k] == x;
            assert(old[k] == x && old[old.len() - 1] == x);
        }
    }
}

proof fn lemma_walk_extend(g: &Vec<Vec<u32>>, a: u32, x: u32, y: u32, n: nat)
    requires
        walk(g, a, x, n),
        edge(g, x, y),
    ensures
        walk(g, a, y, n + 1),
    decreases n,
{
    if n == 0 {
        assert(walk(g, y, y, 0));
    } else {
        let c = choose|c: u32| edge(g, a, c) && walk(g, c, x, (n - 1) as nat);
        lemma_walk_extend(g, c, x, y, (n - 1) as nat);
        assert(walk(g, c, y, n));
    }
}

proof fn lemma_walk_first(g: &Vec<Vec<u32>>, a: u32, b: u32, n: nat)
    requires
        walk(g, a, b, n + 1),
    ensures
        exists|c: u32| edge(g, a, c) && walk(g, c, b, n),
{
}

proof fn lemma_walk_last(g: &Vec<Vec<u32>>, a: u32, b: u32, n: nat)
    requires
        walk(g, a, b, n + 1),
    ensures
        exists|z: u32| walk(g, a, z, n) && edge(g, z, b),
    decreases n,
{
    lemma_walk_first(g, a, b, n);
    let c = choose|c: u32| edge(g, a, c) && walk(g, c, b, n);
    if n == 0 {
        assert(walk(g, a, a, 0));
    } else {
        lemma_walk_last(g, c, b, (n - 1) as nat);
        let z = choose|z: u32| walk(g, c, z, (n - 1) as nat) && edge(g, z, b);
        assert(walk(g, a, z, n));
    }
}

/// A walk that starts at a marked node stays among the marked nodes, when the successors of
/// marked nodes are marked.
proof fn lemma_walk_marked(g: &Vec<Vec<u32>>, marked: spec_fn(u32) -> bool, c: u32, y: u32, n: nat)
    requires
        marked(c),
        walk(g, c, y, n),
        forall|x: u32, z: u32| marked(x) && #[trigger] edge(g, x, z) ==> marked(z),
    ensures
        marked(y),
    decreases n,
{
    if n > 0 {
        let d = choose|d: u32| edge(g, c, d) && walk(g, d, y, (n - 1) as nat);
        lemma_walk_marked(g, marked, d, y, (n - 1) as nat);
    }
}

/// Whether `to` is reachable from `from` in one step or more.
#[allow(clippy::ptr_arg)]
pub fn reaches(g: &Vec<Vec<u32>>, from: u32, to: u32) -> (r: bool)
    requires
        closed(g),
        from < g@.len(),
        g@.len() < u32::MAX,
    ensures
        r == reachable(g, from, to),
{
    let n = g.len();
    let mut seen: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            seen@.len() == i,
            forall|k: int| 0 <= k < i ==> !(#[trigger] seen@[k]),
        decreases n - i,
    {
        seen.push(false);
        i += 1;
    }
    seen.set(from as usize, true);
    let mut hit = false;
    let mut stack: Vec<u32> = Vec::new();
    stack.push(from);
    let ghost mut marked: Set<int> = Set::empty().insert(from as int);
    proof {
        assert(stack@ =~= seq![from]);
        assert(stack@[0] == from);
        assert(stack@.contains(from));
        assert forall|k: int| #[trigger] marked.contains(k) <==> (0 <= k < n && seen@[k]) by {}
    }
    while !stack.is_empty()
        invariant
            closed(g),
            n == g@.len(),
            n < u32::MAX,
            seen@.len() == n,
            from < n,
            seen@[from as int],
            hit ==> reachable(g, from, from),
            forall|k: int|
                0 <= k < n && (#[trigger] seen@[k]) ==> k == from || reachable(g, from, k as u32),
            stack@.no_duplicates(),
            forall|k: int|
                0 <= k < stack@.len() ==> (#[trigger] stack@[k]) < n && seen@[stack@[k] as int],
            forall|a: u32, b: u32|
                a < n && #[trigger] edge(g, a, b) && seen@[a as int] && !stack@.contains(a)
                    ==> seen@[b as int] && (b == from ==> hit),
            forall|k: int| #[trigger] marked.contains(k) <==> (0 <= k < n && seen@[k]),
        decreases n - marked.len(), stack@.len(),
    {
        proof {
            assert(marked.subset_of(vstd::set_lib::set_int_range(0, n as int)));
            vstd::set_lib::lemma_int_range(0, n as int);
            vstd::set_lib::lemma_len_subset(marked, vstd::set_lib::set_int_range(0, n as int));
        }
        let ghost old = stack@;
        let ghost m0 = marked.len();
        let x = stack.pop().unwrap();
        proof {
            lemma_pop(old, stack@, x);
        }
        let row = &g[x as usize];
        let mut j: usize = 0;
        while j < row.len()
            invariant
                closed(g),
                n == g@.len(),
                n < u32::MAX,
                seen@.len() == n,
                from < n,
                seen@[from as int],
                x < n,
                seen@[x as int],
                !stack@.contains(x),
                row@ == g@[x as int]@,
                j <= row@.len(),
                marked.len() >= m0,
                stack@.len() <= old.len() - 1 + (marked.len() - m0),
                hit ==> reachable(g, from, from),
                forall|k: int|
                    0 <= k < n && (#[trigger] seen@[k]) ==> k == from || reachable(g, from, k as u32),
                stack@.no_duplicates(),
                forall|k: int|
                    0 <= k < stack@.len() ==> (#[trigger] stack@[k]) < n && seen@[stack@[k] as int],
                forall|a: u32, b: u32|
                    a < n && #[trigger] edge(g, a, b) && seen@[a as int] && !stack@.contains(a)
                        && a != x ==> seen@[b as int] && (b == from ==> hit),
                forall|k: int|
                    0 <= k < j ==> (#[trigger] row@[k] as int) < n && seen@[row@[k] as int],
                forall|k: int| 0 <= k < j && row@[k] == from ==> hit,
                forall|k: int| #[trigger] marked.contains(k) <==> (0 <= k < n && seen@[k]),
            decreases row.len() - j,
        {
            let y = row[j];
            let ghost before = stack@;
            let ghost mbefore = marked;
            let ghost seen0 = seen@;
            let ghost hit0 = hit;
            proof {
                assert forall|a: u32, b: u32|
                    a < n && #[trigger] edge(g, a, b) && seen0[a as int] && !before.contains(a)
                        && a != x implies seen0[b as int] && (b == from ==> hit0) by {}
            }
            proof {
                assert(row@[j as int] == y);
                assert(g@[x as int]@[j as int] < n);
                assert(edge(g, x, y));
                assert(x == from || reachable(g, from, x));
                if x == from {
                    assert(walk(g, from, y, 1)) by {
                        assert(walk(g, y, y, 0));
                    }
                } else {
                    let nn = choose|nn: nat| nn >= 1 && walk(g, from, x, nn);
                    lemma_walk_extend(g, from, x, y, nn);
                }
                assert(reachable(g, from, y));
            }
            if y == from {
                hit = true;
            }
            let ghost pushed = !seen@[y as int];
            if !seen[y as usize] {
                proof {
                    assert(!mbefore.contains(y as int));
                    assert(!before.contains(y)) by {
                        if before.contains(y) {
                            let k = choose|k: int| 0 <= k < before.len() && before[k] == y;
                            assert(seen@[before[k] as int]);
                        }
                    }
                    marked = marked.insert(y as int);
                }
                seen.set(y as usize, true);
                stack.push(y);
            }
            proof {
                if pushed {
                    assert(stack@ == before.push(y));
                    assert(stack@.last() == y);
                    assert(stack@.contains(y));
                    assert(seen@ =~= seen0.update(y as int, true));
                    assert forall|a: u32| before.contains(a) implies stack@.contains(a) by {
                        let k = choose|k: int| 0 <= k < before.len() && before[k] == a;
                        assert(stack@[k] == a);
                    }
                } else {
                    assert(stack@ == before);
                    assert(seen@ =~= seen0);
                }
            }
            proof {
                assert forall|a: u32, b: u32|
                    a < n && #[trigger] edge(g, a, b) && seen@[a as int] && !stack@.contains(a)
                        && a != x implies seen@[b as int] && (b == from ==> hit) by {
                    assert(!before.contains(a));
                    assert(seen0[a as int]);
                    assert(seen0[b as int]);
                }
            }
            j += 1;
        }
        proof {
            assert forall|a: u32, b: u32|
                a < n && #[trigger] edge(g, a, b) && seen@[a as int] && !stack@.contains(a)
                    implies seen@[b as int] && (b == from ==> hit) by {
                if a == x {
                    let k = choose|k: int| 0 <= k < row@.len() && row@[k] == b;
                    assert(seen@[row@[k] as int]);
                }
            }
            assert(marked.subset_of(vstd::set_lib::set_int_range(0, n as int)));
            vstd::set_lib::lemma_int_range(0, n as int);
            vstd::set_lib::lemma_len_subset(marked, vstd::set_lib::set_int_range(0, n as int));
        }
    }
    proof {
        assert(stack@.len() == 0);
        assert forall|a: u32, b: u32|
            a < n && #[trigger] edge(g, a, b) && seen@[a as int] implies seen@[b as int] && (b
            == from ==> hit) by {
            assert(!stack@.contains(a));
        }
    }
    let r = if to == from {
        hit
    } else if (to as usize) < n {
        seen[to as usize]
    } else {
        false
    };
    proof {
        let m = |z: u32| z < n && seen@[z as int];
        assert forall|x: u32, z: u32| m(x) && #[trigger] edge(g, x, z) implies m(z) by {}
        if reachable(g, from, to) {
            let nn = choose|nn: nat| nn >= 1 && walk(g, from, to, nn);
            lemma_walk_first(g, from, to, (nn - 1) as nat);
            let c = choose|c: u32| edge(g, from, c) && walk(g, c, to, (nn - 1) as nat);
            lemma_edge_in(g, from, c);
            assert(m(c));
            lemma_walk_marked(g, m, c, to, (nn - 1) as nat);
            if to == from {
                lemma_walk_last(g, from, to, (nn - 1) as nat);
                let z = choose|z: u32| walk(g, from, z, (nn - 1) as nat) && edge(g, z, to);
                if nn - 1 == 0 {
                    assert(z == from);
                } else {
                    lemma_walk_first(g, from, z, (nn - 2) as nat);
                    let c2 = choose|c2: u32| edge(g, from, c2) && walk(g, c2, z, (nn - 2) as nat);
                    lemma_edge_in(g, from, c2);
                    assert(m(c2));
                    lemma_walk_marked(g, m, c2, z, (nn - 2) as nat);
                }
                assert(m(z));
            }
        } else {
            if to != from && to < n && seen@[to as int] {
                assert(reachable(g, from, to));
            }
        }
    }
    r
}

/// Whether `a` can reach itself.
pub open spec fn cyc(g: &Vec<Vec<u32>>, a: u32) -> bool {
    reachable(g, a, a)
}

/// `a` is a node the pruning kept.
pub open spec fn kept(al: Seq<bool>, a: u32) -> bool {
    a < al.len() && al[a as int]
}

proof fn lemma_walk_concat(g: &Vec<Vec<u32>>, a: u32, b: u32, c: u32, m: nat, n: nat)
    requires
        walk(g, a, b, m),
        walk(g, b, c, n),
    ensures
        walk(g, a, c, m + n),
    decreases m,
{
    if m > 0 {
        lemma_walk_first(g, a, b, (m - 1) as nat);
        let d = choose|d: u32| edge(g, a, d) && walk(g, d, b, (m - 1) as nat);
        lemma_walk_concat(g, d, b, c, (m - 1) as nat, n);
        assert(walk(g, d, c, (m - 1 + n) as nat));
    }
}

proof fn lemma_step(g: &Vec<Vec<u32>>, a: u32, b: u32)
    requires
        edge(g, a, b),
    ensures
        walk(g, a, b, 1),
{
    assert(walk(g, b, b, 0));
}

proof fn lemma_cyc_next(g: &Vec<Vec<u32>>, a: u32)
    requires
        cyc(g, a),
    ensures
        exists|c: u32| edge(g, a, c) && cyc(g, c),
{
    let n = choose|n: nat| n >= 1 && walk(g, a, a, n);
    lemma_walk_first(g, a, a, (n - 1) as nat);
    let c = choose|c: u32| edge(g, a, c) && walk(g, c, a, (n - 1) as nat);
    lemma_step(g, a, c);
    lemma_walk_concat(g, c, a, c, (n - 1) as nat, 1);
    assert(walk(g, c, c, n));
    assert(cyc(g, c));
    assert(edge(g, a, c) && cyc(g, c));
}

proof fn lemma_cyc_prev(g: &Vec<Vec<u32>>, a: u32)
    requires
        cyc(g, a),
    ensures
        exists|z: u32| edge(g, z, a) && cyc(g, z),
{
    let n = choose|n: nat| n >= 1 && walk(g, a, a, n);
    lemma_walk_last(g, a, a, (n - 1) as nat);
    let z = choose|z: u32| walk(g, a, z, (n - 1) as nat) && edge(g, z, a);
    lemma_step(g, z, a);
    lemma_walk_concat(g, z, a, z, 1, (n - 1) as nat);
    assert(walk(g, z, z, n));
    assert(cyc(g, z));
    assert(edge(g, z, a) && cyc(g, z));
}

/// A walk in `h` is a walk in `g` when `h` has no edge `g` lacks.
proof fn lemma_walk_sub(g: &Vec<Vec<u32>>, h: &Vec<Vec<u32>>, a: u32, b: u32, n: nat)
    requires
        forall|x: u32, y: u32| #[trigger] edge(h, x, y) ==> edge(g, x, y),
        walk(h, a, b, n),
    ensures
        walk(g, a, b, n),
    decreases n,
{
    if n > 0 {
        lemma_walk_first(h, a, b, (n - 1) as nat);
        let c = choose|c: u32| edge(h, a, c) && walk(h, c, b, (n - 1) as nat);
        lemma_walk_sub(g, h, c, b, (n - 1) as nat);
    }
}

/// A walk from `x` to `y` that closes up again lies among the nodes that reach themselves, so
/// `h`, which keeps every edge between kept nodes, has it too.
proof fn lemma_walk_kept(
    g: &Vec<Vec<u32>>,
    h: &Vec<Vec<u32>>,
    al: Seq<bool>,
    x: u32,
    y: u32,
    n: nat,
    m: nat,
)
    requires
        forall|a: u32| cyc(g, a) ==> kept(al, a),
        forall|a: u32, b: u32|
            #[trigger] edge(h, a, b) <==> (kept(al, a) && kept(al, b) && edge(g, a, b)),
        walk(g, x, y, n),
        walk(g, y, x, m),
    ensures
        walk(h, x, y, n),
    decreases n,
{
    if n > 0 {
        lemma_walk_first(g, x, y, (n - 1) as nat);
        let c = choose|c: u32| edge(g, x, c) && walk(g, c, y, (n - 1) as nat);
        lemma_walk_concat(g, x, y, x, n, m);
        assert(cyc(g, x));
        lemma_step(g, x, c);
        lemma_walk_concat(g, c, y, x, (n - 1) as nat, m);
        lemma_walk_concat(g, c, x, c, (n - 1 + m) as nat, 1);
        assert(cyc(g, c));
        assert(edge(h, x, c));
        lemma_walk_concat(g, y, x, c, m, 1);
        lemma_walk_kept(g, h, al, c, y, (n - 1) as nat, (m + 1) as nat);
    }
}

/// The nodes that reach themselves, found by pruning the nodes with no kept successor or no kept
/// predecessor and then walking from each node that stays.
#[allow(clippy::ptr_arg)]
pub fn cyclic(g: &Vec<Vec<u32>>) -> (r: Vec<bool>)
    requires
        closed(g),
        g@.len() < u32::MAX,
    ensures
        r@.len() == g@.len(),
        forall|a: u32| a < g@.len() ==> r@[a as int] == cyc(g, a),
{
    let n = g.len();
    let mut alive: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            alive@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] alive@[k]),
        decreases n - i,
    {
        alive.push(true);
        i += 1;
    }
    let mut pass: usize = 0;
    let mut changed = true;
    while pass < n && changed
        invariant
            closed(g),
            n == g@.len(),
            n < u32::MAX,
            alive@.len() == n,
            forall|a: u32| cyc(g, a) ==> kept(alive@, a),
        decreases n - pass,
    {
        let ghost alive0 = alive@;
        changed = false;
        let mut hasin: Vec<bool> = Vec::new();
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                hasin@.len() == i,
                forall|k: int| 0 <= k < i ==> !(#[trigger] hasin@[k]),
            decreases n - i,
        {
            hasin.push(false);
            i += 1;
        }
        let mut a: usize = 0;
        while a < n
            invariant
                closed(g),
                n == g@.len(),
                alive@ == alive0,
                alive0.len() == n,
                hasin@.len() == n,
                a <= n,
                forall|x: int, k: int|
                    0 <= x < a && 0 <= k < g@[x]@.len() && alive0[x] ==> (
                    #[trigger] hasin@[g@[x]@[k] as int]),
            decreases n - a,
        {
            if alive[a] {
                let row = &g[a];
                let mut j: usize = 0;
                while j < row.len()
                    invariant
                        closed(g),
                        n == g@.len(),
                        a < n,
                        alive@ == alive0,
                        alive0.len() == n,
                        hasin@.len() == n,
                        alive0[a as int],
                        row@ == g@[a as int]@,
                        j <= row@.len(),
                        forall|x: int, k: int|
                            0 <= x < a && 0 <= k < g@[x]@.len() && alive0[x] ==> (
                            #[trigger] hasin@[g@[x]@[k] as int]),
                        forall|k: int| 0 <= k < j ==> hasin@[row@[k] as int],
                    decreases row.len() - j,
                {
                    let b = row[j] as usize;
                    hasin.set(b, true);
                    j += 1;
                }
            }
            a += 1;
        }
        let mut a: usize = 0;
        while a < n
            invariant
                closed(g),
                n < u32::MAX,
                n == g@.len(),
                alive@.len() == n,
                alive0.len() == n,
                hasin@.len() == n,
                a <= n,
                forall|x: u32| cyc(g, x) ==> kept(alive0, x),
                forall|x: int, k: int|
                    0 <= x < n && 0 <= k < g@[x]@.len() && alive0[x] ==> (
                    #[trigger] hasin@[g@[x]@[k] as int]),
                forall|x: u32| cyc(g, x) ==> kept(alive@, x),
            decreases n - a,
        {
            if alive[a] {
                let row = &g[a];
                let mut hasout = false;
                let mut j: usize = 0;
                while j < row.len()
                    invariant
                        closed(g),
                        n == g@.len(),
                        alive@.len() == n,
                        a < n,
                        row@ == g@[a as int]@,
                        j <= row@.len(),
                        forall|k: int| 0 <= k < j && alive@[row@[k] as int] ==> hasout,
                    decreases row.len() - j,
                {
                    if alive[row[j] as usize] {
                        hasout = true;
                    }
                    j += 1;
                }
                if !hasout || !hasin[a] {
                    proof {
                        if cyc(g, a as u32) {
                            lemma_cyc_next(g, a as u32);
                            let c = choose|c: u32| edge(g, a as u32, c) && cyc(g, c);
                            assert(kept(alive@, c));
                            assert(((a as u32) as int) == a as int);
                            assert(g@[a as int]@.contains(c));
                            assert(row@.contains(c));
                            let k = choose|k: int| 0 <= k < row@.len() && row@[k] == c;
                            assert(row@[k] == c);
                            assert(alive@[row@[k] as int]);
                            assert(hasout);
                            lemma_cyc_prev(g, a as u32);
                            let z = choose|z: u32| edge(g, z, a as u32) && cyc(g, z);
                            assert(kept(alive0, z));
                            let k2 = choose|k2: int|
                                0 <= k2 < g@[z as int]@.len() && g@[z as int]@[k2] == a as u32;
                            assert(hasin@[g@[z as int]@[k2] as int]);
                        }
                    }
                    alive.set(a, false);
                    changed = true;
                }
            }
            a += 1;
        }
        pass += 1;
    }
    let mut pruned: Vec<Vec<u32>> = Vec::new();
    let mut a: usize = 0;
    while a < n
        invariant
            closed(g),
            n == g@.len(),
            alive@.len() == n,
            a <= n,
            pruned@.len() == a,
            forall|x: int, y: u32|
                0 <= x < a ==> ((#[trigger] pruned@[x]@.contains(y)) <==> (alive@[x] && y < n
                    && alive@[y as int] && g@[x]@.contains(y))),
        decreases n - a,
    {
        let mut row2: Vec<u32> = Vec::new();
        if alive[a] {
            let row = &g[a];
            let mut j: usize = 0;
            while j < row.len()
                invariant
                    closed(g),
                    n == g@.len(),
                    alive@.len() == n,
                    a < n,
                    row@ == g@[a as int]@,
                    j <= row@.len(),
                    forall|m: int|
                        0 <= m < row2@.len() ==> row@.contains(#[trigger] row2@[m]) && alive@[row2@[m] as int],
                    forall|k: int|
                        0 <= k < j && alive@[#[trigger] row@[k] as int] ==> row2@.contains(row@[k]),
                decreases row.len() - j,
            {
                let b = row[j];
                let ghost old2 = row2@;
                if alive[b as usize] {
                    row2.push(b);
                    proof {
                        assert(row@[j as int] == b);
                        assert(row@.contains(b));
                        assert(row2@[old2.len() as int] == b);
                        assert forall|k: int|
                            0 <= k < j + 1 && alive@[#[trigger] row@[k] as int] implies row2@.contains(
                            row@[k],
                        ) by {
                            if k < j {
                                let m = choose|m: int| 0 <= m < old2.len() && old2[m] == row@[k];
                                assert(row2@[m] == row@[k]);
                            } else {
                                assert(row2@[old2.len() as int] == row@[k]);
                            }
                        }
                    }
                }
                j += 1;
            }
            proof {
                assert forall|y: u32| row2@.contains(y) <==> (alive@[a as int] && y < n
                    && alive@[y as int] && g@[a as int]@.contains(y)) by {
                    if row2@.contains(y) {
                        let m = choose|m: int| 0 <= m < row2@.len() && row2@[m] == y;
                        assert(row@.contains(row2@[m]));
                    }
                    if alive@[a as int] && y < n && alive@[y as int] && g@[a as int]@.contains(y) {
                        let k = choose|k: int|
                            0 <= k < g@[a as int]@.len() && g@[a as int]@[k] == y;
                        assert(row2@.contains(row@[k]));
                    }
                }
            }
        } else {
            proof {
                assert(row2@ =~= Seq::<u32>::empty());
            }
        }
        pruned.push(row2);
        a += 1;
    }
    proof {
        assert forall|a: u32, b: u32| #[trigger] edge(&pruned, a, b) <==> (kept(alive@, a) && kept(
            alive@,
            b,
        ) && edge(g, a, b)) by {}
        assert forall|x: int, k: int| 0 <= x < pruned@.len() && 0 <= k < pruned@[x]@.len() implies (
        #[trigger] pruned@[x]@[k]) < pruned@.len() by {
            let y = pruned@[x]@[k];
            assert(pruned@[x]@.contains(y));
        }
    }
    let mut r: Vec<bool> = Vec::new();
    let mut a: usize = 0;
    while a < n
        invariant
            closed(g),
            closed(&pruned),
            n < u32::MAX,
            n == g@.len(),
            pruned@.len() == n,
            alive@.len() == n,
            a <= n,
            r@.len() == a,
            forall|x: u32, y: u32| #[trigger] edge(&pruned, x, y) <==> (kept(alive@, x) && kept(
                alive@,
                y,
            ) && edge(g, x, y)),
            forall|x: u32| cyc(g, x) ==> kept(alive@, x),
            forall|x: int| 0 <= x < a ==> (#[trigger] r@[x]) == cyc(g, x as u32),
        decreases n - a,
    {
        let au = a as u32;
        let c = alive[a] && reaches(&pruned, au, au);
        proof {
            if c {
                let nn = choose|nn: nat| nn >= 1 && walk(&pruned, au, au, nn);
                lemma_walk_sub(g, &pruned, au, au, nn);
            }
            if cyc(g, au) {
                let nn = choose|nn: nat| nn >= 1 && walk(g, au, au, nn);
                lemma_walk_kept(g, &pruned, alive@, au, au, nn, 0);
            }
        }
        r.push(c);
        a += 1;
    }
    r
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{cyclic, reaches};

    fn graph(rows: &[&[u32]]) -> Vec<Vec<u32>> {
        rows.iter().map(|r| r.to_vec()).collect()
    }

    #[test]
    fn a_node_does_not_reach_itself_without_a_cycle() {
        let g = graph(&[&[1], &[2], &[]]);
        assert!(reaches(&g, 0, 2));
        assert!(!reaches(&g, 0, 0));
        assert!(!reaches(&g, 2, 0));
    }

    #[test]
    fn a_self_loop_and_a_longer_cycle_reach_themselves() {
        let g = graph(&[&[0], &[2], &[3], &[1], &[1]]);
        assert!(reaches(&g, 0, 0));
        assert!(reaches(&g, 1, 1));
        assert!(reaches(&g, 3, 3));
        assert!(!reaches(&g, 4, 4));
        assert!(reaches(&g, 4, 3));
    }

    #[test]
    fn a_node_outside_the_graph_is_not_reached() {
        let g = graph(&[&[0]]);
        assert!(!reaches(&g, 0, 7));
    }

    #[test]
    fn a_long_chain_is_walked_in_linear_steps() {
        let n = 50_000u32;
        let mut g: Vec<Vec<u32>> = (1..n).map(|i| vec![i]).collect();
        g.push(vec![0]);
        assert!(reaches(&g, 0, 0));
        assert!(reaches(&g, n - 1, n - 2));
    }

    #[test]
    fn cyclic_marks_exactly_the_nodes_on_a_cycle() {
        let g = graph(&[&[1], &[2], &[1, 3], &[], &[0], &[5]]);
        assert_eq!(cyclic(&g), [false, true, true, false, false, true]);
    }

    #[test]
    fn cyclic_prunes_a_chain() {
        let n = 2_000u32;
        let g: Vec<Vec<u32>> = (1..n).map(|i| vec![i]).chain([vec![]]).collect();
        assert!(cyclic(&g).iter().all(|&c| !c));
    }
}
