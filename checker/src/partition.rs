//! A set of items split into groups, merged by joining two items.

#[derive(Default)]
pub struct Partition {
    parent: Vec<usize>,
}

impl Partition {
    pub fn new(len: usize) -> Partition {
        Partition {
            parent: (0..len).collect(),
        }
    }

    pub fn len(&self) -> usize {
        self.parent.len()
    }

    /// A new item in a group of its own.
    pub fn push(&mut self) -> usize {
        self.parent.push(self.parent.len());
        self.parent.len() - 1
    }

    pub fn find(&mut self, mut at: usize) -> usize {
        while self.parent[at] != at {
            self.parent[at] = self.parent[self.parent[at]];
            at = self.parent[at];
        }
        at
    }

    /// Merge the group of `a` into the group of `b`.
    pub fn join(&mut self, a: usize, b: usize) {
        let (a, b) = (self.find(a), self.find(b));
        self.parent[a] = b;
    }

    /// Make the group rooted at `child` part of the one rooted at `root`.
    pub fn attach(&mut self, child: usize, root: usize) {
        self.parent[child] = root;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn joined_items_share_a_root_and_others_keep_theirs() {
        let mut groups = Partition::new(4);
        groups.join(0, 1);
        groups.join(1, 2);
        assert_eq!(groups.find(0), groups.find(2));
        assert_ne!(groups.find(0), groups.find(3));
        assert_eq!(groups.find(3), 3);
    }

    #[test]
    fn a_pushed_item_starts_alone_and_attach_merges_by_root() {
        let mut groups = Partition::new(1);
        let at = groups.push();
        assert_eq!((at, groups.len()), (1, 2));
        assert_ne!(groups.find(0), groups.find(1));
        groups.attach(1, 0);
        assert_eq!(groups.find(1), 0);
    }
}
