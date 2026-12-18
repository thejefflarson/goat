//! The pure core of numeric widening (ADR 0040): given the flows `producer => slot` recorded at a
//! binding's scalar join sites, decide what each variable is. Inside the `verus!` block,
//! verified by `proofs/verus/run.sh`.
//!
//! An end of a flow is a number: a variable `v < n`, or the fixed scalar `n + r` (`r` is 1 for
//! `Int` and 2 for `Float`). A variable's value is `0` (nothing decided), `1` or `2`.

use vstd::prelude::*;

verus! {

/// What row `v` of a list of rows holds, empty past the end.
pub open spec fn rows_at(rows: &Vec<Vec<u32>>, v: u32) -> Seq<u32> {
    if v < rows@.len() {
        rows@[v as int]@
    } else {
        Seq::empty()
    }
}

/// `n` empty rows.
fn empty_rows(n: usize) -> (r: Vec<Vec<u32>>)
    ensures
        r@.len() == n,
        forall|i: int| 0 <= i < n ==> (#[trigger] r@[i])@ == Seq::<u32>::empty(),
{
    let mut r: Vec<Vec<u32>> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            r@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] r@[k])@ == Seq::<u32>::empty(),
        decreases n - i,
    {
        r.push(Vec::new());
        i += 1;
    }
    r
}

/// Appends `x` to row `i`.
#[allow(clippy::ptr_arg)]
fn push_row(rows: &mut Vec<Vec<u32>>, i: usize, x: u32)
    requires
        i < old(rows)@.len(),
    ensures
        final(rows)@.len() == old(rows)@.len(),
        final(rows)@[i as int]@ == old(rows)@[i as int]@.push(x),
        forall|j: int| 0 <= j < old(rows)@.len() && j != i ==> final(rows)@[j] == old(rows)@[j],
{
    rows[i].push(x);
}

/// The indices below `k` of the ends that are `v`, in order.
pub open spec fn ids_with(ends: Seq<u32>, v: u32, k: nat) -> Seq<u32>
    decreases k,
{
    if k == 0 || k > ends.len() {
        Seq::empty()
    } else {
        let before = ids_with(ends, v, (k - 1) as nat);
        if ends[(k - 1) as int] == v {
            before.push((k - 1) as u32)
        } else {
            before
        }
    }
}

/// The adjacency of `ends`: each variable lists the flows whose end it is.
fn adjacency(ends: &[u32], n: u32) -> (t: Vec<Vec<u32>>)
    requires
        ends@.len() < u32::MAX,
    ensures
        t@.len() == n,
        forall|v: u32| v < n ==> #[trigger] rows_at(&t, v) == ids_with(ends@, v, ends@.len()),
{
    let mut t: Vec<Vec<u32>> = empty_rows(n as usize);
    proof {
        assert forall|v: u32| v < n implies #[trigger] rows_at(&t, v) == ids_with(ends@, v, 0) by {}
    }
    let mut k: usize = 0;
    while k < ends.len()
        invariant
            k <= ends@.len(),
            ends@.len() < u32::MAX,
            t@.len() == n,
            forall|v: u32| v < n ==> #[trigger] rows_at(&t, v) == ids_with(ends@, v, k as nat),
        decreases ends.len() - k,
    {
        let e = ends[k];
        let ghost before = t;
        if e < n {
            push_row(&mut t, e as usize, k as u32);
        }
        proof {
            assert forall|v: u32| v < n implies #[trigger] rows_at(&t, v) == ids_with(
                ends@,
                v,
                (k + 1) as nat,
            ) by {
                reveal_with_fuel(ids_with, 2);
                if e < n {
                    if v != e {
                        assert(rows_at(&t, v) == rows_at(&before, v));
                    }
                }
            }
        }
        k += 1;
    }
    t
}

/// Every index `ids_with` lists is below `k` and has the end `v`, and every such index is listed.
proof fn lemma_ids_with(ends: Seq<u32>, v: u32, k: nat)
    requires
        k <= ends.len(),
        ends.len() < u32::MAX,
    ensures
        forall|j: int|
            0 <= j < ids_with(ends, v, k).len() ==> (#[trigger] ids_with(ends, v, k)[j]) < k
                && ends[ids_with(ends, v, k)[j] as int] == v,
        forall|e: int|
            0 <= e < k && ends[e] == v ==> #[trigger] ids_with(ends, v, k).contains(e as u32),
    decreases k,
{
    if k > 0 {
        lemma_ids_with(ends, v, (k - 1) as nat);
        let before = ids_with(ends, v, (k - 1) as nat);
        assert(ids_with(ends, v, k) == if ends[(k - 1) as int] == v {
            before.push((k - 1) as u32)
        } else {
            before
        });
        if ends[(k - 1) as int] == v {
            let now = before.push((k - 1) as u32);
            assert forall|j: int| 0 <= j < now.len() implies now[j] < k && ends[now[j] as int]
                == v by {
                if j < before.len() {
                    assert(now[j] == before[j]);
                } else {
                    assert(now[before.len() as int] == (k - 1) as u32);
                }
            }
            assert forall|e: int| 0 <= e < k && ends[e] == v implies #[trigger] now.contains(
                e as u32,
            ) by {
                if e == k - 1 {
                    assert(now[before.len() as int] == e as u32);
                } else {
                    assert(before.contains(e as u32));
                    let i = choose|i: int| 0 <= i < before.len() && before[i] == e as u32;
                    assert(now[i] == e as u32);
                }
            }
        } else {
            assert forall|e: int| 0 <= e < k && ends[e] == v implies #[trigger] before.contains(
                e as u32,
            ) by {
                assert(e != k - 1);
            }
        }
    }
}

/// `s` holds every variable a fixed end flows into, and every variable a flow from one of its
/// variables reaches.
pub open spec fn closed(prod: Seq<u32>, slot: Seq<u32>, n: u32, s: spec_fn(u32) -> bool) -> bool {
    forall|e: int|
        0 <= e < prod.len() ==> {
            &&& (prod[e] >= n && slot[e] < n ==> #[trigger] s(slot[e]))
            &&& (prod[e] < n && slot[e] < n && s(prod[e]) ==> s(slot[e]))
        }
}

/// A variable a fixed end reaches by following flows forward: in every closed set.
pub open spec fn det(prod: Seq<u32>, slot: Seq<u32>, n: u32, v: u32) -> bool {
    forall|s: spec_fn(u32) -> bool| #[trigger] closed(prod, slot, n, s) ==> s(v)
}

/// Every closed set holds the marked variables.
pub open spec fn sound_marks(prod: Seq<u32>, slot: Seq<u32>, n: u32, r: Seq<bool>) -> bool {
    forall|v: u32| v < n && r[v as int] ==> det(prod, slot, n, v)
}

/// The variables a fixed end reaches by following flows forward.
#[allow(clippy::ptr_arg)]
fn reached_from_fixed(prod: &[u32], slot: &[u32], n: u32, out: &Vec<Vec<u32>>) -> (reached: Vec<
    bool,
>)
    requires
        prod@.len() == slot@.len(),
        prod@.len() < u32::MAX,
        out@.len() == n,
        forall|v: u32| v < n ==> #[trigger] rows_at(out, v) == ids_with(prod@, v, prod@.len()),
    ensures
        reached@.len() == n,
        forall|v: u32| v < n ==> #[trigger] reached@[v as int] == det(prod@, slot@, n, v),
{
    let mut reached: Vec<bool> = vec![false;n as usize];
    let mut stack: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < prod.len()
        invariant
            i <= prod@.len(),
            prod@.len() == slot@.len(),
            reached@.len() == n,
            sound_marks(prod@, slot@, n, reached@),
            stack@.no_duplicates(),
            forall|v: u32| v < n && reached@[v as int] ==> stack@.contains(v),
            forall|k: int| 0 <= k < stack@.len() ==> stack@[k] < n && reached@[stack@[k] as int],
            forall|e: int|
                0 <= e < i && prod@[e] >= n && slot@[e] < n ==> reached@[slot@[e] as int],
        decreases prod.len() - i,
    {
        let ghost before = reached@;
        let ghost bstack = stack@;
        if prod[i] >= n && slot[i] < n && !reached[slot[i] as usize] {
            {
                reached.set(slot[i] as usize, true);
                stack.push(slot[i]);
                proof {
                    assert forall|v: u32| v < n && reached@[v as int] implies det(
                        prod@,
                        slot@,
                        n,
                        v,
                    ) by {
                        if v == slot@[i as int] {
                            assert forall|s: spec_fn(u32) -> bool| #[trigger] closed(prod@, slot@, n, s) implies s(v) by {
                                assert(prod@[i as int] >= n && slot@[i as int] < n);
                            }
                        }
                    }
                    assert forall|v: u32| v < n && reached@[v as int] implies stack@.contains(v) by {
                        if v == slot@[i as int] {
                            assert(stack@[bstack.len() as int] == v);
                        } else {
                            let k = choose|k: int| 0 <= k < bstack.len() && bstack[k] == v;
                            assert(stack@[k] == v);
                        }
                    }
                    assert forall|k: int| 0 <= k < stack@.len() implies stack@[k] < n
                        && reached@[stack@[k] as int] by {
                        if k < bstack.len() {
                            assert(stack@[k] == bstack[k]);
                        }
                    }
                    assert(stack@.no_duplicates()) by {
                        assert forall|a: int, b: int| 0 <= a < b < stack@.len() implies stack@[a]
                            != stack@[b] by {
                            if b == bstack.len() as int {
                                assert(stack@[a] == bstack[a]);
                                assert(!before[stack@[a] as int] || stack@[a] != slot@[i as int]);
                            }
                        }
                    }
                }
            }
        }
        i += 1;
    }
    let ghost mut count: int = 0;
    let mut c: usize = 0;
    while c < n as usize
        invariant
            c <= n,
            reached@.len() == n,
            count == tcount(reached@, c as nat),
            count <= c,
        decreases n as usize - c,
    {
        if reached[c] {
            proof {
                count = count + 1;
            }
        }
        proof {
            reveal_with_fuel(tcount, 2);
        }
        c += 1;
    }
    while !stack.is_empty()
        invariant
            prod@.len() == slot@.len(),
            prod@.len() < u32::MAX,
            reached@.len() == n,
            count == tcount(reached@, n as nat),
            count <= n,
            sound_marks(prod@, slot@, n, reached@),
            stack@.no_duplicates(),
            forall|k: int| 0 <= k < stack@.len() ==> stack@[k] < n && reached@[stack@[k] as int],
            forall|e: int|
                0 <= e < prod@.len() && prod@[e] >= n && slot@[e] < n ==> reached@[slot@[e] as int],
            forall|e: int|
                0 <= e < prod@.len() && prod@[e] < n && slot@[e] < n && reached@[prod@[e] as int]
                    && !stack@.contains(prod@[e]) ==> reached@[slot@[e] as int],
            out@.len() == n,
            forall|v: u32| v < n ==> #[trigger] rows_at(out, v) == ids_with(prod@, v, prod@.len()),
        decreases (n as int - count) + stack.len(),
    {
        let ghost before_pop = stack@;
        let ghost count_pop = count;
        proof {
            assert(forall|e: int|
                0 <= e < prod@.len() && prod@[e] < n && slot@[e] < n && reached@[prod@[e] as int]
                    && !before_pop.contains(prod@[e]) ==> reached@[slot@[e] as int]);
        }
        let v = stack.pop().unwrap();
        let ghost popped = stack@;
        proof {
            assert(before_pop.last() == v);
            assert(!popped.contains(v)) by {
                assert forall|k: int| 0 <= k < popped.len() implies popped[k] != v by {
                    assert(before_pop[k] == popped[k]);
                }
            }
        }
        proof {
            lemma_tcount_le(reached@, n as nat);
            lemma_ids_with(prod@, v, prod@.len());
        }
        let edges: &Vec<u32> = &out[v as usize];
        proof {
            assert(v < n);
            assert(edges@ == rows_at(out, v));
            assert(edges@ == ids_with(prod@, v, prod@.len()));
        }
        proof {
            assert forall|e: int|
                0 <= e < prod@.len() && prod@[e] < n && slot@[e] < n && reached@[prod@[e] as int]
                    && !popped.contains(prod@[e]) && (prod@[e] != v || edges@.take(
                    0,
                ).contains(e as u32)) implies reached@[slot@[e] as int] by {
                assert(prod@[e] != v);
                assert(!before_pop.contains(prod@[e])) by {
                    assert forall|k: int| 0 <= k < before_pop.len() implies before_pop[k] != prod@[e] by {
                        if k < popped.len() {
                            assert(before_pop[k] == popped[k]);
                        } else {
                            assert(before_pop[k] == v);
                        }
                    }
                }
            }
        }
        let mut j: usize = 0;
        while j < edges.len()
            invariant
                j <= edges@.len(),
                edges@ == ids_with(prod@, v, prod@.len()),
                v < n,
                prod@.len() == slot@.len(),
                prod@.len() < u32::MAX,
                reached@.len() == n,
                count == tcount(reached@, n as nat),
                count <= n,
                sound_marks(prod@, slot@, n, reached@),
                stack@.no_duplicates(),
                !stack@.contains(v),
                forall|k: int| 0 <= k < stack@.len() ==> stack@[k] < n && reached@[stack@[k] as int],
                reached@[v as int],
                forall|e: int|
                    0 <= e < prod@.len() && prod@[e] >= n && slot@[e] < n ==> reached@[slot@[e] as int],
                forall|e: int|
                    0 <= e < prod@.len() && prod@[e] < n && slot@[e] < n && reached@[prod@[e] as int]
                        && !stack@.contains(prod@[e]) && (prod@[e] != v || edges@.take(
                        j as int,
                    ).contains(e as u32)) ==> reached@[slot@[e] as int],
                forall|k: int| 0 <= k < edges@.len() ==> edges@[k] < prod@.len(),
                forall|k: int| 0 <= k < edges@.len() ==> prod@[edges@[k] as int] == v,
                stack@.len() + count_pop == popped.len() + count,
            decreases edges.len() - j,
        {
            let e = edges[j] as usize;
            let s = slot[e];
            let ghost r0 = reached@;
            let ghost st0 = stack@;
            let ghost marked = s < n && !reached@[s as int];
            proof {
                assert(forall|e2: int|
                    0 <= e2 < prod@.len() && prod@[e2] < n && slot@[e2] < n && r0[prod@[e2] as int]
                        && !st0.contains(prod@[e2]) && (prod@[e2] != v || edges@.take(
                        j as int,
                    ).contains(e2 as u32)) ==> r0[slot@[e2] as int]);
            }
            if s < n && !reached[s as usize] {
                let ghost before = reached@;
                let ghost bstack = stack@;
                proof {
                    lemma_tcount_set(before, n as nat, s as int);
                }
                reached.set(s as usize, true);
                stack.push(s);
                proof {
                    lemma_tcount_le(reached@, n as nat);
                }
                proof {
                    count = count + 1;
                }
                proof {
                    assert forall|u: u32| u < n && reached@[u as int] implies det(
                        prod@,
                        slot@,
                        n,
                        u,
                    ) by {
                        if u == s {
                            assert forall|f: spec_fn(u32) -> bool| #[trigger] closed(prod@, slot@, n, f) implies f(
                                u,
                            ) by {
                                assert(prod@[e as int] == v);
                                assert(det(prod@, slot@, n, v));
                            }
                        }
                    }
                }
            }
            proof {
                lemma_take_push(edges@, j as int);
                assert(forall|u: int| 0 <= u < n && r0[u] ==> reached@[u]);
                assert(forall|x: u32| st0.contains(x) ==> stack@.contains(x)) by {
                    assert forall|x: u32| st0.contains(x) implies stack@.contains(x) by {
                        let k = choose|k: int| 0 <= k < st0.len() && st0[k] == x;
                        assert(stack@[k] == x);
                    }
                }
                assert(prod@[e as int] == v);
                assert(slot@[e as int] == s);
                assert(s < n ==> reached@[s as int]);
                assert forall|e2: int|
                    0 <= e2 < prod@.len() && prod@[e2] < n && slot@[e2] < n && reached@[prod@[e2] as int]
                        && !stack@.contains(prod@[e2]) && (prod@[e2] != v || edges@.take(
                        (j + 1) as int,
                    ).contains(e2 as u32)) implies reached@[slot@[e2] as int] by {
                    if prod@[e2] != v {
                        assert(!st0.contains(prod@[e2]));
                        assert(r0[prod@[e2] as int]) by {
                            assert(marked ==> reached@ == r0.update(s as int, true));
                            assert(marked ==> stack@ == st0.push(s));
                            assert(!marked ==> reached@ == r0);
                            if marked {
                                assert(stack@[st0.len() as int] == s);
                            }
                        }
                    } else {
                        if e2 == e as int {
                            assert(slot@[e2] == s);
                        } else {
                            assert(edges@.take(j as int).contains(e2 as u32));
                        }
                    }
                }
            }
            j += 1;
        }
        proof {
            assert(edges@.take(edges@.len() as int) =~= edges@);
        }
    }
    proof {
        let f = |u: u32| u < n && reached@[u as int];
        assert(closed(prod@, slot@, n, f)) by {
            assert forall|e: int| 0 <= e < prod@.len() implies {
                &&& (prod@[e] >= n && slot@[e] < n ==> #[trigger] f(slot@[e]))
                &&& (prod@[e] < n && slot@[e] < n && f(prod@[e]) ==> f(slot@[e]))
            } by {
                assert(!stack@.contains(prod@[e]));
            }
        }
        assert forall|u: u32| u < n implies reached@[u as int] == det(prod@, slot@, n, u) by {
            if det(prod@, slot@, n, u) {
                assert(f(u));
            }
        }
    }
    reached
}

proof fn lemma_take_push(l: Seq<u32>, j: int)
    requires
        0 <= j < l.len(),
    ensures
        l.take(j + 1).contains(l[j]),
        forall|x: u32| l.take(j + 1).contains(x) <==> (l.take(j).contains(x) || x == l[j]),
{
    assert(l.take(j + 1)[j] == l[j]);
    assert forall|x: u32| l.take(j + 1).contains(x) <==> (l.take(j).contains(x) || x == l[j]) by {
        if l.take(j + 1).contains(x) && x != l[j] {
            let t1 = l.take(j + 1);
            let i = choose|i: int| 0 <= i < t1.len() && t1[i] == x;
            assert(i < j);
            assert(l.take(j)[i] == x);
        }
        if l.take(j).contains(x) {
            let t0 = l.take(j);
            let i = choose|i: int| 0 <= i < t0.len() && t0[i] == x;
            assert(l.take(j + 1)[i] == x);
        }
    }
}

/// How many of the first `k` entries are marked.
pub open spec fn tcount(r: Seq<bool>, k: nat) -> nat
    decreases k,
{
    if k == 0 || k > r.len() {
        0
    } else {
        tcount(r, (k - 1) as nat) + if r[(k - 1) as int] {
            1nat
        } else {
            0nat
        }
    }
}

proof fn lemma_tcount_le(r: Seq<bool>, k: nat)
    requires
        k <= r.len(),
    ensures
        tcount(r, k) <= k,
    decreases k,
{
    if k > 0 {
        lemma_tcount_le(r, (k - 1) as nat);
    }
}

proof fn lemma_tcount_set(r: Seq<bool>, k: nat, i: int)
    requires
        k <= r.len(),
        0 <= i < k,
        !r[i],
    ensures
        tcount(r.update(i, true), k) == tcount(r, k) + 1,
    decreases k,
{
    reveal_with_fuel(tcount, 2);
    if k > 0 {
        if i == k - 1 {
            lemma_tcount_same(r, r.update(i, true), (k - 1) as nat);
        } else {
            lemma_tcount_set(r, (k - 1) as nat, i);
        }
    }
}

proof fn lemma_tcount_same(r: Seq<bool>, r2: Seq<bool>, k: nat)
    requires
        k <= r.len(),
        r2.len() == r.len(),
        forall|i: int| 0 <= i < k ==> r2[i] == r[i],
    ensures
        tcount(r2, k) == tcount(r, k),
    decreases k,
{
    if k > 0 {
        lemma_tcount_same(r, r2, (k - 1) as nat);
    }
}

/// What an end stands for under the values `w`: a variable's value, or the fixed scalar's.
pub open spec fn val(w: Seq<u8>, e: u32, n: u32) -> int {
    if e < n {
        w[e as int] as int
    } else {
        e as int - n as int
    }
}

/// `w` meets every constraint of the flows: a slot is at least what flows into it, and a
/// producer no fixed end decides is at least what it flows into.
pub open spec fn satisfies(prod: Seq<u32>, slot: Seq<u32>, n: u32, det: Seq<bool>, w: Seq<u8>) -> bool {
    forall|e: int|
        0 <= e < prod.len() ==> {
            &&& (slot[e] < n ==> #[trigger] w[slot[e] as int] as int >= val(w, prod[e], n))
            &&& (prod[e] < n && !det[prod[e] as int] ==> w[prod[e] as int] as int >= val(
                w,
                slot[e],
                n,
            ))
        }
}

proof fn lemma_sat_at(prod: Seq<u32>, slot: Seq<u32>, n: u32, det: Seq<bool>, w: Seq<u8>, e: int)
    requires
        satisfies(prod, slot, n, det, w),
        0 <= e < prod.len(),
        prod.len() == slot.len(),
        w.len() == n,
        det.len() == n,
        ends_ok(prod, n),
        ends_ok(slot, n),
    ensures
        slot[e] < n ==> w[slot[e] as int] as int >= val(w, prod[e], n),
        prod[e] < n && !det[prod[e] as int] ==> w[prod[e] as int] as int >= val(w, slot[e], n),
{
}

/// Every end is a variable below `n` or a fixed scalar, `n + 1` or `n + 2`.
pub open spec fn ends_ok(ends: Seq<u32>, n: u32) -> bool {
    forall|e: int| 0 <= e < ends.len() ==> ends[e] < n || ends[e] == n + 1 || ends[e] == n + 2
}

/// Sum of the first `k` values.
pub open spec fn vsum(w: Seq<u8>, k: nat) -> nat
    decreases k,
{
    if k == 0 || k > w.len() {
        0
    } else {
        vsum(w, (k - 1) as nat) + w[(k - 1) as int] as nat
    }
}

proof fn lemma_vsum_bound(w: Seq<u8>, k: nat)
    requires
        k <= w.len(),
        forall|i: int| 0 <= i < w.len() ==> w[i] <= 2,
    ensures
        vsum(w, k) <= 2 * k,
    decreases k,
{
    if k > 0 {
        lemma_vsum_bound(w, (k - 1) as nat);
    }
}

proof fn lemma_vsum_update(w: Seq<u8>, k: nat, i: int, x: u8)
    requires
        k <= w.len(),
        0 <= i < k,
    ensures
        vsum(w.update(i, x), k) + w[i] as nat == vsum(w, k) + x as nat,
    decreases k,
{
    reveal_with_fuel(vsum, 2);
    if k > 0 {
        if i == k - 1 {
            lemma_vsum_same(w, w.update(i, x), (k - 1) as nat);
        } else {
            lemma_vsum_update(w, (k - 1) as nat, i, x);
        }
    }
}

proof fn lemma_vsum_same(w: Seq<u8>, w2: Seq<u8>, k: nat)
    requires
        k <= w.len(),
        w2.len() == w.len(),
        forall|i: int| 0 <= i < k ==> w2[i] == w[i],
    ensures
        vsum(w2, k) == vsum(w, k),
    decreases k,
{
    if k > 0 {
        lemma_vsum_same(w, w2, (k - 1) as nat);
    }
}

/// Raises the value of `v` to `to` if it is lower, and queues `v`.
fn raise(value: &mut Vec<u8>, queue: &mut Vec<u32>, sum: &mut u64, v: usize, to: u8)
    requires
        v < old(value)@.len(),
        old(value)@.len() < u32::MAX,
        forall|i: int| 0 <= i < old(value)@.len() ==> old(value)@[i] <= 2,
        to <= 2,
        *sum == vsum(old(value)@, old(value)@.len()),
        old(queue)@.len() <= *old(sum),
        v < u32::MAX,
    ensures
        final(queue)@.len() <= *final(sum),
        final(value)@[v as int] > old(value)@[v as int] ==> *final(sum) > *old(sum),
        final(value)@[v as int] == old(value)@[v as int] ==> *final(sum) == *old(sum),
        final(value)@.len() == old(value)@.len(),
        forall|i: int| 0 <= i < final(value)@.len() ==> final(value)@[i] <= 2,
        *final(sum) == vsum(final(value)@, final(value)@.len()),
        forall|u: int| 0 <= u < old(value)@.len() && u != v ==> final(value)@[u] == old(value)@[u],
        final(value)@[v as int] as int >= to as int,
        final(value)@[v as int] >= old(value)@[v as int],
        final(value)@[v as int] > old(value)@[v as int] ==> final(queue)@ == old(queue)@.push(
            v as u32,
        ) && final(value)@[v as int] == to,
        final(value)@[v as int] == old(value)@[v as int] ==> final(queue)@ == old(queue)@,
{
    if value[v] < to {
        let ghost before = value@;
        proof {
            lemma_vsum_update(before, before.len(), v as int, to);
            lemma_vsum_bound(before, before.len());
            assert(value@.update(v as int, to).len() == before.len());
        }
        let old_sum = *sum;
        *sum = old_sum + to as u64 - value[v] as u64;
        value.set(v, to);
        queue.push(v as u32);
    }
}

/// The queue-or-processing excuse that lets a constraint be unmet for now: the variable it waits
/// on is queued, or is the one being processed and the flow is not yet done.
pub open spec fn cons(
    prod: Seq<u32>,
    slot: Seq<u32>,
    n: u32,
    det: Seq<bool>,
    value: Seq<u8>,
    q: Seq<u32>,
    v: u32,
    done: Seq<u32>,
    lim: int,
) -> bool {
    forall|e: int|
        0 <= e < lim && e < prod.len() ==> {
            &&& (slot[e] < n ==> #[trigger] value[slot[e] as int] as int >= val(value, prod[e], n)
                || (prod[e] < n && q.contains(prod[e])) || (prod[e] == v && !done.contains(
                e as u32,
            )))
            &&& (prod[e] < n && !det[prod[e] as int] ==> value[prod[e] as int] as int >= val(
                value,
                slot[e],
                n,
            ) || (slot[e] < n && q.contains(slot[e])) || (slot[e] == v && !done.contains(
                e as u32,
            )))
        }
}

/// No assignment that meets the constraints is below the values.
pub open spec fn least(prod: Seq<u32>, slot: Seq<u32>, n: u32, det: Seq<bool>, value: Seq<u8>) -> bool {
    forall|w: Seq<u8>|
        w.len() == n && satisfies(prod, slot, n, det, w) ==> (forall|u: int|
            0 <= u < n ==> #[trigger] value[u] <= w[u])
}

/// Every entry of the list is below `k`.
pub open spec fn all_below(s: Seq<u32>, k: int) -> bool {
    forall|i: int| 0 <= i < s.len() ==> s[i] < k
}

/// The flows that touch each variable.
fn incidence(prod: &[u32], slot: &[u32], n: u32) -> (t: Vec<Vec<u32>>)
    requires
        prod@.len() == slot@.len(),
        prod@.len() < u32::MAX,
    ensures
        t@.len() == n,
        forall|v: u32| v < n ==> #[trigger] all_below(rows_at(&t, v), prod@.len() as int),
        forall|v: u32, e: int|
            v < n && 0 <= e < prod@.len() ==> (#[trigger] rows_at(&t, v).contains(e as u32) <==> (
            prod@[e] == v || slot@[e] == v)),
{
    let mut t: Vec<Vec<u32>> = empty_rows(n as usize);
    proof {
        assert forall|v: u32| v < n implies #[trigger] rows_at(&t, v) == Seq::<u32>::empty() by {}
    }
    let mut k: usize = 0;
    while k < prod.len()
        invariant
            k <= prod@.len(),
            prod@.len() == slot@.len(),
            prod@.len() < u32::MAX,
            t@.len() == n,
            forall|v: u32| v < n ==> #[trigger] all_below(rows_at(&t, v), k as int),
            forall|v: u32, e: int|
                v < n && 0 <= e < k ==> (#[trigger] rows_at(&t, v).contains(e as u32) <==> (
                prod@[e] == v || slot@[e] == v)),
        decreases prod.len() - k,
    {
        let ghost t0 = t;
        if prod[k] < n {
            push_row(&mut t, prod[k] as usize, k as u32);
        }
        let ghost t1 = t;
        if slot[k] < n {
            push_row(&mut t, slot[k] as usize, k as u32);
        }
        proof {
            assert forall|v: u32| v < n implies #[trigger] all_below(rows_at(&t, v), (k + 1) as int) by {
                let s0 = rows_at(&t0, v);
                let s1 = rows_at(&t1, v);
                let s2 = rows_at(&t, v);
                assert(all_below(s0, k as int));
                lemma_all_below_up(s0, k as int);
                if prod[k as int] < n && prod[k as int] == v {
                    assert(s1 == s0.push(k as u32));
                    lemma_all_below_push(s0, (k + 1) as int, k as u32);
                } else {
                    assert(s1 == s0);
                }
                if slot[k as int] < n && slot[k as int] == v {
                    assert(s2 == s1.push(k as u32));
                    lemma_all_below_push(s1, (k + 1) as int, k as u32);
                } else {
                    assert(s2 == s1);
                }
            }
            assert forall|v: u32, e: int| v < n && 0 <= e < k + 1 implies (#[trigger] rows_at(
                &t,
                v,
            ).contains(e as u32) <==> (prod@[e] == v || slot@[e] == v)) by {
                let s0 = rows_at(&t0, v);
                let s1 = rows_at(&t1, v);
                let s2 = rows_at(&t, v);
                assert(all_below(s0, k as int));
                if e < k {
                    assert(s0.contains(e as u32) <==> (prod@[e] == v || slot@[e] == v));
                }
                if prod[k as int] < n && prod[k as int] == v {
                    assert(s1 == s0.push(k as u32));
                    lemma_push_contains_u32(s0, k as u32, e as u32);
                } else {
                    assert(s1 == s0);
                }
                if slot[k as int] < n && slot[k as int] == v {
                    assert(s2 == s1.push(k as u32));
                    lemma_push_contains_u32(s1, k as u32, e as u32);
                } else {
                    assert(s2 == s1);
                }
                if e < k {
                    assert(s0.contains(e as u32) <==> (prod@[e] == v || slot@[e] == v));
                } else {
                    assert(!s0.contains(k as u32)) by {
                        if s0.contains(k as u32) {
                            let i = choose|i: int| 0 <= i < s0.len() && s0[i] == k as u32;
                            assert(s0[i] < k);
                        }
                    }
                }
            }
        }
        k += 1;
    }
    t
}

proof fn lemma_all_below_up(s: Seq<u32>, k: int)
    requires
        all_below(s, k),
    ensures
        all_below(s, k + 1),
{
}

proof fn lemma_all_below_push(s: Seq<u32>, k: int, x: u32)
    requires
        all_below(s, k),
        x < k,
    ensures
        all_below(s.push(x), k),
{
    let t = s.push(x);
    assert forall|i: int| 0 <= i < t.len() implies t[i] < k by {
        if i < s.len() {
            assert(t[i] == s[i]);
        }
    }
}

proof fn lemma_push_contains_u32(s: Seq<u32>, x: u32, y: u32)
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

proof fn lemma_vsum_zero(w: Seq<u8>, k: nat)
    requires
        k <= w.len(),
        forall|i: int| 0 <= i < w.len() ==> w[i] == 0,
    ensures
        vsum(w, k) == 0,
    decreases k,
{
    if k > 0 {
        lemma_vsum_zero(w, (k - 1) as nat);
    }
}

/// A raise keeps every constraint's excuse: raised variables are queued.
proof fn lemma_cons_mono(
    prod: Seq<u32>,
    slot: Seq<u32>,
    n: u32,
    det: Seq<bool>,
    value0: Seq<u8>,
    value1: Seq<u8>,
    q0: Seq<u32>,
    q1: Seq<u32>,
    v: u32,
    done: Seq<u32>,
    lim: int,
)
    requires
        cons(prod, slot, n, det, value0, q0, v, done, lim),
        value0.len() == n,
        value1.len() == n,
        prod.len() == slot.len(),
        ends_ok(prod, n),
        ends_ok(slot, n),
        forall|u: int| 0 <= u < n ==> value1[u] >= value0[u],
        forall|u: u32| u < n && value1[u as int] > value0[u as int] ==> q1.contains(u),
        forall|x: u32| q0.contains(x) ==> q1.contains(x),
    ensures
        cons(prod, slot, n, det, value1, q1, v, done, lim),
{
    assert forall|e: int| 0 <= e < lim && e < prod.len() implies {
        &&& (slot[e] < n ==> #[trigger] value1[slot[e] as int] as int >= val(value1, prod[e], n)
            || (prod[e] < n && q1.contains(prod[e])) || (prod[e] == v && !done.contains(e as u32)))
        &&& (prod[e] < n && !det[prod[e] as int] ==> value1[prod[e] as int] as int >= val(
            value1,
            slot[e],
            n,
        ) || (slot[e] < n && q1.contains(slot[e])) || (slot[e] == v && !done.contains(e as u32)))
    } by {
        if slot[e] < n {
            assert(value0[slot[e] as int] as int >= val(value0, prod[e], n) || (prod[e] < n
                && q0.contains(prod[e])) || (prod[e] == v && !done.contains(e as u32)));
        }
        if prod[e] < n && !det[prod[e] as int] {
            assert(value0[prod[e] as int] as int >= val(value0, slot[e], n) || (slot[e] < n
                && q0.contains(slot[e])) || (slot[e] == v && !done.contains(e as u32)));
        }
    }
}

/// `new` is `old` with entry `t` lifted to at least `to`, and `t` queued exactly when it rose.
spec fn raised(old: Seq<u8>, oq: Seq<u32>, new: Seq<u8>, nq: Seq<u32>, t: int, to: int) -> bool {
    &&& 0 <= t < old.len()
    &&& new.len() == old.len()
    &&& forall|u: int| 0 <= u < old.len() && u != t ==> new[u] == old[u]
    &&& new[t] as int >= to
    &&& new[t] >= old[t]
    &&& new[t] > old[t] ==> nq == oq.push(t as u32) && new[t] as int == to
    &&& new[t] == old[t] ==> nq == oq
}

/// One flow of the first pass raises at most one end, and the constraints seen so far stay
/// met, the values stay least, and every raised variable is queued.
proof fn lemma_scan_step(
    prod: Seq<u32>,
    slot: Seq<u32>,
    n: u32,
    det: Seq<bool>,
    v0: Seq<u8>,
    v1: Seq<u8>,
    q0: Seq<u32>,
    q1: Seq<u32>,
    i: int,
    p: u32,
    s: u32,
    b1: bool,
    b2: bool,
)
    requires
        0 <= i < prod.len(),
        prod.len() == slot.len(),
        prod.len() < u32::MAX,
        n < u32::MAX - 3,
        det.len() == n,
        ends_ok(prod, n),
        ends_ok(slot, n),
        v0.len() == n,
        p == prod[i],
        s == slot[i],
        b1 == (p >= n && s < n),
        b2 == (!b1 && p < n && s >= n && !det[p as int]),
        b1 ==> raised(v0, q0, v1, q1, s as int, p as int - n as int),
        b2 ==> raised(v0, q0, v1, q1, p as int, s as int - n as int),
        !b1 && !b2 ==> v1 == v0 && q1 == q0,
        cons(prod, slot, n, det, v0, q0, u32::MAX, Seq::empty(), i),
        least(prod, slot, n, det, v0),
        forall|u: u32| u < n && v0[u as int] > 0 ==> q0.contains(u),
        forall|k: int| 0 <= k < q0.len() ==> q0[k] < n,
    ensures
        cons(prod, slot, n, det, v1, q1, u32::MAX, Seq::empty(), i + 1),
        least(prod, slot, n, det, v1),
        forall|u: u32| u < n && v1[u as int] > 0 ==> q1.contains(u),
        forall|k: int| 0 <= k < q1.len() ==> q1[k] < n,
{
    assert(forall|u: int| 0 <= u < n ==> v1[u] >= v0[u]);
    assert forall|u: u32| u < n && v1[u as int] > v0[u as int] implies q1.contains(u) by {
        if b1 {
            assert(u == s);
            assert(q1 == q0.push(s));
            assert(q1[q0.len() as int] == u);
        } else {
            assert(b2);
            assert(u == p);
            assert(q1 == q0.push(p));
            assert(q1[q0.len() as int] == u);
        }
    }
    assert(forall|x: u32| q0.contains(x) ==> q1.contains(x)) by {
        assert forall|x: u32| q0.contains(x) implies q1.contains(x) by {
            let k = choose|k: int| 0 <= k < q0.len() && q0[k] == x;
            assert(q1[k] == x);
        }
    }
    lemma_cons_mono(prod, slot, n, det, v0, v1, q0, q1, u32::MAX, Seq::empty(), i);
    assert forall|u: u32| u < n && v1[u as int] > 0 implies q1.contains(u) by {
        if v1[u as int] == v0[u as int] {
            assert(q0.contains(u));
        }
    }
    assert forall|k: int| 0 <= k < q1.len() implies q1[k] < n by {
        if k < q0.len() {
            assert(q1[k] == q0[k]);
        }
    }
    assert forall|w: Seq<u8>| w.len() == n && satisfies(prod, slot, n, det, w) implies (forall|u: int|
        0 <= u < n ==> #[trigger] v1[u] <= w[u]) by {
        lemma_sat_at(prod, slot, n, det, w, i);
        assert forall|u: int| 0 <= u < n implies v1[u] <= w[u] by {
            if v1[u] != v0[u] {
                if b1 {
                    assert(u == s as int);
                } else {
                    assert(u == p as int);
                }
            }
        }
    }
    assert forall|e: int| 0 <= e < i + 1 && e < prod.len() implies {
        &&& (slot[e] < n ==> #[trigger] v1[slot[e] as int] as int >= val(v1, prod[e], n)
            || (prod[e] < n && q1.contains(prod[e])) || (prod[e] == u32::MAX
            && !Seq::<u32>::empty().contains(e as u32)))
        &&& (prod[e] < n && !det[prod[e] as int] ==> v1[prod[e] as int] as int >= val(v1, slot[e], n)
            || (slot[e] < n && q1.contains(slot[e])) || (slot[e] == u32::MAX
            && !Seq::<u32>::empty().contains(e as u32)))
    } by {
        if e == i {
            if p < n && v1[p as int] > 0 {
                assert(q1.contains(p));
            }
            if s < n && v1[s as int] > 0 {
                assert(q1.contains(s));
            }
        }
    }
}

/// One incident flow of the variable being processed lifts the far end to its value, so the
/// flow is met and the values stay least.
proof fn lemma_pass_step(
    prod: Seq<u32>,
    slot: Seq<u32>,
    n: u32,
    det: Seq<bool>,
    v0: Seq<u8>,
    v1: Seq<u8>,
    v2: Seq<u8>,
    q0: Seq<u32>,
    q1: Seq<u32>,
    q2: Seq<u32>,
    v: u32,
    here: u8,
    list: Seq<u32>,
    j: int,
    e: int,
    c1: bool,
    c2: bool,
)
    requires
        0 <= j < list.len(),
        0 <= e < prod.len(),
        list[j] == e as u32,
        prod.len() == slot.len(),
        prod.len() < u32::MAX,
        n < u32::MAX - 3,
        det.len() == n,
        ends_ok(prod, n),
        ends_ok(slot, n),
        v0.len() == n,
        v < n,
        v0[v as int] == here,
        prod[e] == v || slot[e] == v,
        c1 == (prod[e] == v && slot[e] < n),
        c2 == (slot[e] == v && prod[e] < n && !det[prod[e] as int]),
        c1 ==> raised(v0, q0, v1, q1, slot[e] as int, here as int),
        !c1 ==> v1 == v0 && q1 == q0,
        c2 ==> raised(v1, q1, v2, q2, prod[e] as int, here as int),
        !c2 ==> v2 == v1 && q2 == q1,
        cons(prod, slot, n, det, v0, q0, v, list.take(j), prod.len() as int),
        least(prod, slot, n, det, v0),
    ensures
        least(prod, slot, n, det, v2),
        cons(prod, slot, n, det, v2, q2, v, list.take(j + 1), prod.len() as int),
{
    let pe = prod[e];
    let se = slot[e];
    assert(v1[v as int] == here);
    assert(v2[v as int] == here);
    assert(forall|u: int| 0 <= u < n ==> v2[u] >= v0[u]);
    assert forall|u: u32| u < n && v2[u as int] > v0[u as int] implies q2.contains(u) by {
        if c2 && u == pe && v2[u as int] > v1[u as int] {
            assert(q2 == q1.push(pe));
            assert(q2[q1.len() as int] == u);
        } else if c1 && u == se {
            assert(v1[u as int] > v0[u as int]);
            assert(q1 == q0.push(se));
            assert(q1[q0.len() as int] == u);
            assert(q1.contains(u));
            assert(forall|x: u32| q1.contains(x) ==> q2.contains(x));
        }
    }
    assert forall|x: u32| q0.contains(x) implies q2.contains(x) by {
        let k = choose|k: int| 0 <= k < q0.len() && q0[k] == x;
        assert(q2[k] == x);
    }
    lemma_cons_mono(prod, slot, n, det, v0, v2, q0, q2, v, list.take(j), prod.len() as int);
    assert(least(prod, slot, n, det, v2)) by {
        assert forall|w: Seq<u8>| w.len() == n && satisfies(prod, slot, n, det, w) implies (forall|u: int|
            0 <= u < n ==> #[trigger] v2[u] <= w[u]) by {
            assert(w[v as int] >= v0[v as int]);
            lemma_sat_at(prod, slot, n, det, w, e);
            assert forall|u: int| 0 <= u < n implies v2[u] <= w[u] by {
                if v2[u] != v0[u] {
                    if c1 && u == se as int {
                        assert(val(w, prod[e], n) == w[v as int] as int);
                    } else {
                        assert(c2 && u == pe as int);
                        assert(val(w, slot[e], n) == w[v as int] as int);
                    }
                }
            }
        }
    }
    lemma_take_push(list, j);
    assert(list.take(j + 1).contains(e as u32));
    assert forall|e2: int| 0 <= e2 < prod.len() implies {
        &&& (slot[e2] < n ==> #[trigger] v2[slot[e2] as int] as int >= val(v2, prod[e2], n)
            || (prod[e2] < n && q2.contains(prod[e2])) || (prod[e2] == v
            && !list.take(j + 1).contains(e2 as u32)))
        &&& (prod[e2] < n && !det[prod[e2] as int] ==> v2[prod[e2] as int] as int >= val(
            v2,
            slot[e2],
            n,
        ) || (slot[e2] < n && q2.contains(slot[e2])) || (slot[e2] == v
            && !list.take(j + 1).contains(e2 as u32)))
    } by {
        assert(slot[e2] < n ==> v2[slot[e2] as int] as int >= val(v2, prod[e2], n) || (prod[e2] < n
            && q2.contains(prod[e2])) || (prod[e2] == v && !list.take(j).contains(e2 as u32)));
        assert(prod[e2] < n && !det[prod[e2] as int] ==> v2[prod[e2] as int] as int >= val(
            v2,
            slot[e2],
            n,
        ) || (slot[e2] < n && q2.contains(slot[e2])) || (slot[e2] == v
            && !list.take(j).contains(e2 as u32)));
        if e2 == e {
            if pe == v && se < n {
                assert(val(v2, v, n) == v2[v as int] as int);
            }
            if se == v && pe < n && !det[pe as int] {
                assert(val(v2, v, n) == v2[v as int] as int);
            }
        } else {
            assert(e2 as u32 != list[j]);
            assert(list.take(j + 1).contains(e2 as u32) <==> list.take(j).contains(e2 as u32));
        }
    }
}

/// The least values that meet the flows' constraints.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
#[allow(clippy::ptr_arg, clippy::manual_while_let_some)]
fn propagate(prod: &[u32], slot: &[u32], n: u32, det: &[bool], inc: &Vec<Vec<u32>>) -> (value: Vec<
    u8,
>)
    requires
        prod@.len() == slot@.len(),
        prod@.len() < u32::MAX,
        n < u32::MAX - 3,
        det@.len() == n,
        ends_ok(prod@, n),
        ends_ok(slot@, n),
        inc@.len() == n,
        forall|v: u32| v < n ==> #[trigger] all_below(rows_at(inc, v), prod@.len() as int),
        forall|v: u32, e: int|
            v < n && 0 <= e < prod@.len() ==> (#[trigger] rows_at(inc, v).contains(e as u32) <==> (
            prod@[e] == v || slot@[e] == v)),
    ensures
        value@.len() == n,
        forall|u: int| 0 <= u < n ==> value@[u] <= 2,
        satisfies(prod@, slot@, n, det@, value@),
        least(prod@, slot@, n, det@, value@),
{
    let mut value: Vec<u8> = vec![0u8;n as usize];
    let mut queue: Vec<u32> = Vec::new();
    let mut sum: u64 = 0;
    proof {
        lemma_vsum_zero(value@, n as nat);
    }
    let mut i: usize = 0;
    while i < prod.len()
        invariant
            i <= prod@.len(),
            prod@.len() == slot@.len(),
            prod@.len() < u32::MAX,
            n < u32::MAX - 3,
            det@.len() == n,
            ends_ok(prod@, n),
            ends_ok(slot@, n),
            value@.len() == n,
            forall|u: int| 0 <= u < n ==> value@[u] <= 2,
            sum == vsum(value@, n as nat),
            queue@.len() <= sum,
            forall|u: u32| u < n && value@[u as int] > 0 ==> queue@.contains(u),
            forall|k: int| 0 <= k < queue@.len() ==> queue@[k] < n,
            cons(prod@, slot@, n, det@, value@, queue@, u32::MAX, Seq::empty(), i as int),
            least(prod@, slot@, n, det@, value@),
        decreases prod.len() - i,
    {
        let p = prod[i];
        let s = slot[i];
        let ghost v0 = value@;
        let ghost q0 = queue@;
        proof {
            lemma_vsum_bound(value@, n as nat);
        }
        if p >= n && s < n {
            raise(&mut value, &mut queue, &mut sum, s as usize, (p - n) as u8);
        } else if p < n && s >= n && !det[p as usize] {
            raise(&mut value, &mut queue, &mut sum, p as usize, (s - n) as u8);
        }
        proof {
            let b1 = p >= n && s < n;
            let b2 = !b1 && p < n && s >= n && !det@[p as int];
            lemma_scan_step(prod@, slot@, n, det@, v0, value@, q0, queue@, i as int, p, s, b1, b2);
        }
        i += 1;
    }
    proof {
        lemma_vsum_bound(value@, n as nat);
    }
    while !queue.is_empty()
        invariant
            prod@.len() == slot@.len(),
            prod@.len() < u32::MAX,
            n < u32::MAX - 3,
            det@.len() == n,
            ends_ok(prod@, n),
            ends_ok(slot@, n),
            value@.len() == n,
            forall|u: int| 0 <= u < n ==> value@[u] <= 2,
            sum == vsum(value@, n as nat),
            sum <= 2 * n as u64,
            queue@.len() <= sum,
            forall|k: int| 0 <= k < queue@.len() ==> queue@[k] < n,
            cons(prod@, slot@, n, det@, value@, queue@, u32::MAX, Seq::empty(), prod@.len() as int),
            least(prod@, slot@, n, det@, value@),
            inc@.len() == n,
            forall|v: u32| v < n ==> #[trigger] all_below(rows_at(inc, v), prod@.len() as int),
            forall|v: u32, e: int|
                v < n && 0 <= e < prod@.len() ==> (#[trigger] rows_at(inc, v).contains(e as u32) <==> (
                prod@[e] == v || slot@[e] == v)),
        decreases 2 * (2 * n as int - sum as int) + queue@.len() as int,
    {
        let ghost q_before = queue@;
        let ghost measure0 = 2 * (2 * n as int - sum as int) + queue@.len() as int;
        let v = queue.pop().unwrap();
        let ghost popped = queue@;
        let here = value[v as usize];
        let list: &Vec<u32> = &inc[v as usize];
        proof {
            assert(v < n);
            assert(list@ == rows_at(inc, v));
            assert(q_before.last() == v);
            assert(popped == q_before.drop_last());
            lemma_cons_pop(prod@, slot@, n, det@, value@, q_before, popped, v);
        }
        let mut j: usize = 0;
        while j < list.len()
            invariant
                j <= list@.len(),
                list@ == rows_at(inc, v),
                v < n,
                prod@.len() == slot@.len(),
                prod@.len() < u32::MAX,
                n < u32::MAX - 3,
                det@.len() == n,
                ends_ok(prod@, n),
                ends_ok(slot@, n),
                value@.len() == n,
                forall|u: int| 0 <= u < n ==> value@[u] <= 2,
                value@[v as int] == here,
                sum == vsum(value@, n as nat),
                sum <= 2 * n as u64,
                queue@.len() <= sum,
                forall|k: int| 0 <= k < queue@.len() ==> queue@[k] < n,
                cons(prod@, slot@, n, det@, value@, queue@, v, list@.take(j as int), prod@.len() as int),
                least(prod@, slot@, n, det@, value@),
                all_below(list@, prod@.len() as int),
                forall|e: int|
                    0 <= e < prod@.len() ==> (list@.contains(e as u32) <==> (prod@[e] == v || slot@[e]
                        == v)),
                2 * (2 * n as int - sum as int) + queue@.len() as int <= measure0 - 1,
            decreases list.len() - j,
        {
            let e = list[j] as usize;
            let pe = prod[e];
            let se = slot[e];
            let ghost v0 = value@;
            let ghost q0 = queue@;
            let ghost sum0 = sum;
            proof {
                lemma_vsum_bound(value@, n as nat);
                assert(list@[j as int] == e as u32);
                assert(list@.contains(e as u32));
                assert(pe == v || se == v);
            }
            if pe == v && se < n {
                raise(&mut value, &mut queue, &mut sum, se as usize, here);
            }
            let ghost v1 = value@;
            let ghost q1 = queue@;
            let ghost sum1 = sum;
            proof {
                lemma_vsum_bound(value@, n as nat);
            }
            if se == v && pe < n && !det[pe as usize] {
                raise(&mut value, &mut queue, &mut sum, pe as usize, here);
            }
            proof {
                lemma_vsum_bound(value@, n as nat);
                let c1 = pe == v && se < n;
                let c2 = se == v && pe < n && !det@[pe as int];
                lemma_pass_step(
                    prod@, slot@, n, det@, v0, v1, value@, q0, q1, queue@, v, here, list@, j as int,
                    e as int, c1, c2,
                );
            }
            j += 1;
        }
        proof {
            assert(list@.take(list@.len() as int) =~= list@);
            lemma_cons_finish(prod@, slot@, n, det@, value@, queue@, v, list@);
        }
    }
    proof {
        assert(queue@.len() == 0);
        assert forall|e: int| 0 <= e < prod@.len() implies {
            &&& (slot@[e] < n ==> #[trigger] value@[slot@[e] as int] as int >= val(value@, prod@[e], n))
            &&& (prod@[e] < n && !det@[prod@[e] as int] ==> value@[prod@[e] as int] as int >= val(
                value@,
                slot@[e],
                n,
            ))
        } by {
            assert(!queue@.contains(prod@[e]));
            assert(!queue@.contains(slot@[e]));
        }
    }
    value
}

proof fn lemma_pop_contains(q: Seq<u32>, popped: Seq<u32>, v: u32, x: u32)
    requires
        q.len() > 0,
        q.last() == v,
        popped == q.drop_last(),
        q.contains(x),
        x != v,
    ensures
        popped.contains(x),
{
    let k = choose|k: int| 0 <= k < q.len() && q[k] == x;
    assert(k < q.len() - 1);
    assert(popped[k] == x);
}

proof fn lemma_cons_pop(
    prod: Seq<u32>,
    slot: Seq<u32>,
    n: u32,
    det: Seq<bool>,
    value: Seq<u8>,
    q: Seq<u32>,
    popped: Seq<u32>,
    v: u32,
)
    requires
        cons(prod, slot, n, det, value, q, u32::MAX, Seq::empty(), prod.len() as int),
        q.len() > 0,
        q.last() == v,
        popped == q.drop_last(),
        v < n,
        value.len() == n,
        det.len() == n,
        prod.len() == slot.len(),
        prod.len() < u32::MAX,
        n < u32::MAX - 3,
        ends_ok(prod, n),
        ends_ok(slot, n),
    ensures
        cons(prod, slot, n, det, value, popped, v, Seq::empty(), prod.len() as int),
{
    assert forall|e: int| 0 <= e < prod.len() && e < prod.len() implies {
        &&& (slot[e] < n ==> #[trigger] value[slot[e] as int] as int >= val(value, prod[e], n)
            || (prod[e] < n && popped.contains(prod[e])) || (prod[e] == v && !Seq::<u32>::empty().contains(
            e as u32,
        )))
        &&& (prod[e] < n && !det[prod[e] as int] ==> value[prod[e] as int] as int >= val(
            value,
            slot[e],
            n,
        ) || (slot[e] < n && popped.contains(slot[e])) || (slot[e] == v
            && !Seq::<u32>::empty().contains(e as u32)))
    } by {
        assert(prod[e] != u32::MAX && slot[e] != u32::MAX);
        assert(slot[e] < n ==> value[slot[e] as int] as int >= val(value, prod[e], n) || (prod[e] < n
            && q.contains(prod[e])) || (prod[e] == u32::MAX && !Seq::<u32>::empty().contains(e as u32)));
        assert(prod[e] < n && !det[prod[e] as int] ==> value[prod[e] as int] as int >= val(
            value,
            slot[e],
            n,
        ) || (slot[e] < n && q.contains(slot[e])) || (slot[e] == u32::MAX
            && !Seq::<u32>::empty().contains(e as u32)));
        if q.contains(prod[e]) && prod[e] != v {
            lemma_pop_contains(q, popped, v, prod[e]);
        }
        if q.contains(slot[e]) && slot[e] != v {
            lemma_pop_contains(q, popped, v, slot[e]);
        }
    }
}

proof fn lemma_cons_finish(
    prod: Seq<u32>,
    slot: Seq<u32>,
    n: u32,
    det: Seq<bool>,
    value: Seq<u8>,
    q: Seq<u32>,
    v: u32,
    list: Seq<u32>,
)
    requires
        cons(prod, slot, n, det, value, q, v, list, prod.len() as int),
        forall|e: int|
            0 <= e < prod.len() ==> (list.contains(e as u32) <==> (prod[e] == v || slot[e] == v)),
        v < n,
    ensures
        cons(prod, slot, n, det, value, q, u32::MAX, Seq::empty(), prod.len() as int),
{
}

/// What `reached_from_fixed` is a mark of, as a sequence.
pub open spec fn det_seq(prod: Seq<u32>, slot: Seq<u32>, n: u32) -> Seq<bool> {
    Seq::new(n as nat, |i: int| det(prod, slot, n, i as u32))
}

/// The scalar each variable takes, and the flows that carry a `Float` into an `Int`.
///
/// `value[v]` is `0` (nothing decides it), `1` (`Int`) or `2` (`Float`). It is the least
/// assignment such that a slot is at least what flows into it (`satisfies`), and a producer that
/// no fixed end reaches is at least what it flows into.
pub fn solve_values(prod: &[u32], slot: &[u32], n: u32) -> (r: (Vec<u8>, Vec<u32>))
    requires
        prod@.len() == slot@.len(),
        prod@.len() < u32::MAX,
        n < u32::MAX - 3,
        ends_ok(prod@, n),
        ends_ok(slot@, n),
    ensures
        r.0@.len() == n,
        forall|u: int| 0 <= u < n ==> r.0@[u] <= 2,
        satisfies(prod@, slot@, n, det_seq(prod@, slot@, n), r.0@),
        least(prod@, slot@, n, det_seq(prod@, slot@, n), r.0@),
        forall|e: int|
            0 <= e < prod@.len() ==> (#[trigger] r.1@.contains(e as u32) <==> (val(r.0@, prod@[e], n)
                == 2 && val(r.0@, slot@[e], n) == 1)),
{
    let out = adjacency(prod, n);
    let inc = incidence(prod, slot, n);
    let det = reached_from_fixed(prod, slot, n, &out);
    proof {
        assert(det@ =~= det_seq(prod@, slot@, n));
    }
    let value = propagate(prod, slot, n, &det, &inc);
    let mut narrowed: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < prod.len()
        invariant
            i <= prod@.len(),
            prod@.len() == slot@.len(),
            prod@.len() < u32::MAX,
            n < u32::MAX - 3,
            ends_ok(prod@, n),
            ends_ok(slot@, n),
            value@.len() == n,
            forall|e: int|
                0 <= e < i ==> (#[trigger] narrowed@.contains(e as u32) <==> (val(value@, prod@[e], n)
                    == 2 && val(value@, slot@[e], n) == 1)),
            forall|k: int| 0 <= k < narrowed@.len() ==> narrowed@[k] < i,
        decreases prod.len() - i,
    {
        let p = prod[i];
        let s = slot[i];
        let pv: u8 = if p < n {
            value[p as usize]
        } else {
            (p - n) as u8
        };
        let sv: u8 = if s < n {
            value[s as usize]
        } else {
            (s - n) as u8
        };
        let ghost before = narrowed@;
        if pv == 2 && sv == 1 {
            narrowed.push(i as u32);
        }
        proof {
            assert forall|e: int| 0 <= e < i + 1 implies (#[trigger] narrowed@.contains(e as u32) <==> (
            val(value@, prod@[e], n) == 2 && val(value@, slot@[e], n) == 1)) by {
                lemma_push_contains_u32(before, i as u32, e as u32);
                if e < i {
                    assert(before.contains(e as u32) <==> (val(value@, prod@[e], n) == 2 && val(
                        value@,
                        slot@[e],
                        n,
                    ) == 1));
                } else {
                    assert(!before.contains(i as u32)) by {
                        if before.contains(i as u32) {
                            let k = choose|k: int| 0 <= k < before.len() && before[k] == i as u32;
                            assert(before[k] < i);
                        }
                    }
                }
            }
            assert forall|k: int| 0 <= k < narrowed@.len() implies narrowed@[k] < i + 1 by {
                if k < before.len() {
                    assert(narrowed@[k] == before[k]);
                }
            }
        }
        i += 1;
    }
    (value, narrowed)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::solve_values;

    // Two variables (0 and 1): the fixed ends are 3 (`Int`) and 4 (`Float`).
    const INT: u32 = 3;
    const FLOAT: u32 = 4;

    #[test]
    fn a_slot_takes_the_join_of_what_flows_into_it() {
        let (value, narrowed) = solve_values(&[INT, FLOAT], &[0, 0], 2);
        assert_eq!(value, [2, 0]);
        assert!(narrowed.is_empty());
    }

    #[test]
    fn a_producer_no_fixed_end_reaches_takes_what_it_flows_into() {
        let (value, narrowed) = solve_values(&[0, 0], &[INT, FLOAT], 2);
        assert_eq!(value, [2, 0]);
        assert_eq!(narrowed, [0]);
    }

    #[test]
    fn a_decided_producer_does_not_take_from_its_slot() {
        let (value, _) = solve_values(&[INT, 0, 1], &[0, 1, FLOAT], 2);
        assert_eq!(value, [1, 1]);
    }
}
