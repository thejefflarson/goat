/// Coarsest partition of the nodes in which two nodes share a class only if their labels are
/// equal and their `i`th children share a class for every `i`: Hopcroft's algorithm, which
/// looks at each edge O(log n) times. Nodes of one label have the same number of children.
pub(super) fn coarsest(labels: &[usize], kids: &[&[usize]]) -> Vec<usize> {
    let mut parents: Vec<Vec<(usize, usize)>> = vec![Vec::new(); labels.len()];
    for (node, kids) in kids.iter().enumerate() {
        for (at, &kid) in kids.iter().enumerate() {
            parents[kid].push((at, node));
        }
    }
    let mut blocks = Blocks::by_label(labels);
    let mut pending: Vec<usize> = (0..blocks.spans.len()).collect();
    let mut into: Vec<(usize, usize)> = Vec::new();
    while let Some(splitter) = pending.pop() {
        into.clear();
        for &node in blocks.members(splitter) {
            into.extend_from_slice(&parents[node]);
        }
        #[cfg(test)]
        super::count_work(1 + into.len());
        into.sort_unstable();
        for same_child in into.chunk_by(|a, b| a.0 == b.0) {
            for &(_, parent) in same_child {
                blocks.mark(parent);
            }
            blocks.split_marked(&mut pending);
        }
    }
    blocks.of
}

/// A partition whose blocks are each a run of `order`, marked members first.
struct Blocks {
    order: Vec<usize>,
    place: Vec<usize>,
    of: Vec<usize>,
    spans: Vec<Span>,
    touched: Vec<usize>,
}

#[derive(Clone, Copy)]
struct Span {
    start: usize,
    end: usize,
    marked: usize,
}

impl Span {
    fn unmarked(start: usize, end: usize) -> Self {
        Span {
            start,
            end,
            marked: 0,
        }
    }
}

impl Blocks {
    fn by_label(labels: &[usize]) -> Self {
        let mut order: Vec<usize> = (0..labels.len()).collect();
        order.sort_by_key(|&node| labels[node]);
        let mut blocks = Blocks {
            place: vec![0; labels.len()],
            of: vec![0; labels.len()],
            spans: Vec::new(),
            touched: Vec::new(),
            order,
        };
        let mut start = 0;
        for run in blocks.order.chunk_by(|&a, &b| labels[a] == labels[b]) {
            for (place, &node) in run.iter().enumerate() {
                blocks.place[node] = start + place;
                blocks.of[node] = blocks.spans.len();
            }
            let end = start + run.len();
            blocks.spans.push(Span::unmarked(start, end));
            start = end;
        }
        blocks
    }

    fn members(&self, block: usize) -> &[usize] {
        &self.order[self.spans[block].start..self.spans[block].end]
    }

    fn mark(&mut self, node: usize) {
        let block = self.of[node];
        let span = &mut self.spans[block];
        let to = span.start + span.marked;
        if self.place[node] < to {
            return;
        }
        if span.marked == 0 {
            self.touched.push(block);
        }
        span.marked += 1;
        let from = self.place[node];
        let other = self.order[to];
        self.order.swap(from, to);
        self.place[other] = from;
        self.place[node] = to;
    }

    /// Split each block holding both marked and unmarked members, the smaller half becoming a
    /// new block that is still to split others by.
    fn split_marked(&mut self, pending: &mut Vec<usize>) {
        while let Some(block) = self.touched.pop() {
            let Span { start, end, marked } = self.spans[block];
            self.spans[block].marked = 0;
            let middle = start + marked;
            if middle == end {
                continue;
            }
            let (new, old) = if marked <= end - middle {
                ((start, middle), (middle, end))
            } else {
                ((middle, end), (start, middle))
            };
            self.spans[block] = Span::unmarked(old.0, old.1);
            let id = self.spans.len();
            for &node in &self.order[new.0..new.1] {
                self.of[node] = id;
            }
            self.spans.push(Span::unmarked(new.0, new.1));
            pending.push(id);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Whether two nodes are equal, by refining one round at a time until nothing changes.
    fn refined_in_rounds(labels: &[usize], kids: &[&[usize]]) -> Vec<usize> {
        let mut class = labels.to_vec();
        loop {
            let signatures: Vec<(usize, Vec<usize>)> = (0..labels.len())
                .map(|i| (class[i], kids[i].iter().map(|&k| class[k]).collect()))
                .collect();
            let next: Vec<usize> = signatures
                .iter()
                .map(|s| signatures.iter().position(|t| t == s).expect("its own"))
                .collect();
            if next == class {
                return class;
            }
            class = next;
        }
    }

    #[test]
    fn the_partition_is_the_one_round_by_round_refinement_reaches() {
        let mut seed = 1u64;
        let mut below = move |n: usize| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (seed >> 33) as usize % n
        };
        for _ in 0..2_000 {
            let size = 1 + below(12);
            let labels: Vec<usize> = (0..size).map(|_| below(3)).collect();
            let kids: Vec<Vec<usize>> = labels
                .iter()
                .map(|&arity| (0..arity).map(|_| below(size)).collect())
                .collect();
            let kids: Vec<&[usize]> = kids.iter().map(Vec::as_slice).collect();
            let found = coarsest(&labels, &kids);
            let expected = refined_in_rounds(&labels, &kids);
            for a in 0..size {
                for b in 0..size {
                    assert_eq!(
                        found[a] == found[b],
                        expected[a] == expected[b],
                        "nodes {a} and {b} of {labels:?} {kids:?}"
                    );
                }
            }
        }
    }

    /// A chain, which refining one round at a time takes a round per node to take apart.
    #[test]
    fn twice_the_nodes_is_about_twice_the_steps() {
        let steps = |size: usize| {
            let next: Vec<usize> = (1..size).collect();
            let mut kids: Vec<&[usize]> = next.chunks(1).collect();
            kids.push(&[]);
            let mut labels = vec![0; size];
            labels[size - 1] = 1;
            let before = crate::canon::work();
            coarsest(&labels, &kids);
            crate::canon::work() - before
        };
        let (half, full) = (steps(500), steps(1000));
        assert!(2 * full <= 5 * half, "{half} steps, then {full}");
    }
}
