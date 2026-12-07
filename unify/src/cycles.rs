//! Reachability for the checker's cycle cut (`cut_cycles`). Its graph has a node per class of type
//! variables that a binding's held equations and the substitution join, and a step from a class
//! into each variable its types hold; an undecided entry crossed by a step that closes a loop is
//! decided absent.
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

} // verus!

#[cfg(test)]
mod tests {
    use super::reaches;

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
}
