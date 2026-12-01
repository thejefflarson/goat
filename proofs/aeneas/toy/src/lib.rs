pub struct Arena {
    pub slots: Vec<u32>,
}

impl Arena {
    pub fn new() -> Arena {
        Arena { slots: Vec::new() }
    }

    pub fn alloc(&mut self, v: u32) -> usize {
        self.slots.push(v);
        self.slots.len() - 1
    }

    pub fn read(&self, i: usize) -> u32 {
        self.slots[i]
    }

    pub fn write(&mut self, i: usize, v: u32) {
        self.slots[i] = v;
    }

    /// Follows `slots[i]` as a parent link until it reaches a self-loop, spending one unit of
    /// fuel per hop; `None` when fuel runs out.
    pub fn find(&self, fuel: usize, i: usize) -> Option<usize> {
        if fuel == 0 {
            return None;
        }
        let next = self.slots[i] as usize;
        if next == i {
            Some(i)
        } else {
            self.find(fuel - 1, next)
        }
    }
}

impl Default for Arena {
    fn default() -> Self {
        Arena::new()
    }
}
