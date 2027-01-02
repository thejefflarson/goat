//! The interrupt queue (ADR 0052): one producer, the board's interrupt
//! handlers at a single priority, and one consumer, the main loop. It uses only
//! atomic loads and stores, which is all RV32IMC and thumbv6m have, so the
//! producer never waits: a full ring loses its oldest record and the consumer
//! learns how many it lost.

#[cfg(not(loom))]
use core::sync::atomic::{AtomicU32, Ordering, fence};
#[cfg(loom)]
use loom::sync::atomic::{AtomicU32, Ordering, fence};

/// What an interrupt handler records.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Record {
    pub kind: u32,
    /// [`crate::Board::millis`] when the interrupt ran.
    pub at_ms: u32,
    pub value: u32,
}

struct Slot {
    kind: AtomicU32,
    at_ms: AtomicU32,
    value: AtomicU32,
}

/// Holds `SLOTS - 1` records: the producer may be writing the remaining slot.
pub struct Ring<const SLOTS: usize> {
    /// Records pushed, wrapping.
    head: AtomicU32,
    slots: [Slot; SLOTS],
}

impl<const SLOTS: usize> Ring<SLOTS> {
    /// A power of two, so a slot index stays in step as `head` wraps.
    const VALID: () = assert!(SLOTS >= 2 && SLOTS.is_power_of_two());

    #[cfg(not(loom))]
    pub const fn new() -> Self {
        let () = Self::VALID;
        Ring {
            head: AtomicU32::new(0),
            slots: [const {
                Slot {
                    kind: AtomicU32::new(0),
                    at_ms: AtomicU32::new(0),
                    value: AtomicU32::new(0),
                }
            }; SLOTS],
        }
    }

    #[cfg(loom)]
    pub fn new() -> Self {
        let () = Self::VALID;
        Ring {
            head: AtomicU32::new(0),
            slots: core::array::from_fn(|_| Slot {
                kind: AtomicU32::new(0),
                at_ms: AtomicU32::new(0),
                value: AtomicU32::new(0),
            }),
        }
    }

    fn slot(&self, index: u32) -> &Slot {
        &self.slots[index as usize % SLOTS]
    }

    /// The head as the producer, its only writer, reads it.
    #[cfg(not(loom))]
    fn own_head(&self) -> u32 {
        self.head.load(Ordering::Relaxed)
    }

    /// loom explores no other interleaving once a thread loads a location it
    /// goes on to store, so the model reads the head without telling it.
    #[cfg(loom)]
    fn own_head(&self) -> u32 {
        // SAFETY: only the calling thread stores to `head`.
        unsafe { self.head.unsync_load() }
    }

    /// Adds `record`. Only one producer may run at a time; a second would garble
    /// records, not memory.
    pub fn push(&self, record: Record) {
        let head = self.own_head();
        // Pairs with the fence in `Reader::take`: a reader that sees any of the
        // stores below also sees `head` as far as this push, and so discards
        // the slot it was reading.
        fence(Ordering::Release);
        let slot = self.slot(head);
        slot.kind.store(record.kind, Ordering::Relaxed);
        slot.at_ms.store(record.at_ms, Ordering::Relaxed);
        slot.value.store(record.value, Ordering::Relaxed);
        self.head.store(head.wrapping_add(1), Ordering::Release);
    }
}

#[cfg(not(loom))]
impl<const SLOTS: usize> Default for Ring<SLOTS> {
    fn default() -> Self {
        Self::new()
    }
}

/// The next thing the consumer finds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Taken {
    Record(Record),
    /// This many records, older than any still to come, were overwritten.
    Missed(u32),
}

/// The consumer's place in a ring.
#[derive(Clone, Copy, Debug, Default)]
pub struct Reader {
    tail: u32,
}

impl Reader {
    /// A reader at `tail` records, so that tests can start near the wrap.
    pub const fn at(tail: u32) -> Self {
        Reader { tail }
    }

    /// Whether anything pushed before `mark` is still to be taken.
    pub fn is_before(&self, mark: u32) -> bool {
        (mark.wrapping_sub(self.tail) as i32) > 0
    }

    /// The count of records pushed so far, for [`Reader::is_before`].
    pub fn mark<const SLOTS: usize>(ring: &Ring<SLOTS>) -> u32 {
        ring.head.load(Ordering::Acquire)
    }

    pub fn take<const SLOTS: usize>(&mut self, ring: &Ring<SLOTS>) -> Option<Taken> {
        let capacity = SLOTS as u32 - 1;
        loop {
            let waiting = Self::mark(ring).wrapping_sub(self.tail);
            if waiting == 0 {
                return None;
            }
            if waiting > capacity {
                let lost = waiting - capacity;
                self.tail = self.tail.wrapping_add(lost);
                return Some(Taken::Missed(lost));
            }
            let slot = ring.slot(self.tail);
            let record = Record {
                kind: slot.kind.load(Ordering::Relaxed),
                at_ms: slot.at_ms.load(Ordering::Relaxed),
                value: slot.value.load(Ordering::Relaxed),
            };
            fence(Ordering::Acquire);
            // Overwritten while it was being read: go round and count it lost.
            if ring.head.load(Ordering::Relaxed).wrapping_sub(self.tail) <= capacity {
                self.tail = self.tail.wrapping_add(1);
                return Some(Taken::Record(record));
            }
        }
    }
}

#[cfg(all(test, not(loom)))]
mod tests {
    use super::*;
    use std::thread;
    use std::vec::Vec;

    fn record(n: u32) -> Record {
        Record {
            kind: n,
            at_ms: n.wrapping_mul(3),
            value: !n,
        }
    }

    fn drain<const SLOTS: usize>(ring: &Ring<SLOTS>, reader: &mut Reader) -> Vec<Taken> {
        std::iter::from_fn(|| reader.take(ring)).collect()
    }

    #[test]
    fn records_come_out_in_order_across_many_laps() {
        let ring = Ring::<4>::new();
        let mut reader = Reader::default();
        for lap in 0..10 {
            (0..3).for_each(|i| ring.push(record(lap * 3 + i)));
            let expected: Vec<_> = (0..3).map(|i| Taken::Record(record(lap * 3 + i))).collect();
            assert_eq!(drain(&ring, &mut reader), expected);
        }
    }

    #[test]
    fn a_full_ring_drops_the_oldest_and_counts_them() {
        let ring = Ring::<4>::new();
        let mut reader = Reader::default();
        (0..10).for_each(|i| ring.push(record(i)));
        assert_eq!(
            drain(&ring, &mut reader),
            [
                Taken::Missed(7),
                Taken::Record(record(7)),
                Taken::Record(record(8)),
                Taken::Record(record(9)),
            ]
        );
        assert_eq!(reader.take(&ring), None);
    }

    #[test]
    fn a_ring_filled_exactly_loses_nothing() {
        let ring = Ring::<4>::new();
        (0..3).for_each(|i| ring.push(record(i)));
        assert_eq!(drain(&ring, &mut Reader::default()).len(), 3);
    }

    #[test]
    fn the_count_wraps() {
        let ring = Ring::<4>::new();
        ring.head.store(u32::MAX - 1, Ordering::Relaxed);
        let mut reader = Reader::at(u32::MAX - 1);
        (0..5).for_each(|i| ring.push(record(i)));
        assert!(reader.is_before(Reader::mark(&ring)));
        assert_eq!(
            drain(&ring, &mut reader),
            [
                Taken::Missed(2),
                Taken::Record(record(2)),
                Taken::Record(record(3)),
                Taken::Record(record(4)),
            ]
        );
        assert!(!reader.is_before(Reader::mark(&ring)));
    }

    #[test]
    fn a_producer_on_another_thread_never_yields_a_torn_or_unaccounted_record() {
        const PUSHED: u32 = 200_000;
        static RING: Ring<8> = Ring::new();
        let producer = thread::spawn(|| (0..PUSHED).for_each(|i| RING.push(record(i))));
        let mut reader = Reader::default();
        let mut next = 0;
        while next < PUSHED {
            match reader.take(&RING) {
                Some(Taken::Missed(lost)) => next += lost,
                Some(Taken::Record(got)) => {
                    assert_eq!(got, record(next));
                    next += 1;
                }
                None => std::hint::spin_loop(),
            }
        }
        producer.join().unwrap();
    }
}

#[cfg(all(test, loom))]
mod model {
    use super::*;
    use loom::sync::Arc;
    use loom::thread;

    fn record(n: u32) -> Record {
        Record {
            kind: n,
            at_ms: n + 10,
            value: n + 20,
        }
    }

    /// Every interleaving of a producer overrunning a reader: each record is
    /// whole, in order, and each lost one is counted.
    #[test]
    fn a_drop_racing_a_drain_neither_tears_nor_loses_count() {
        let mut model = loom::model::Builder::new();
        model.preemption_bound = Some(3);
        model.check(|| {
            const PUSHED: u32 = 3;
            let ring = Arc::new(Ring::<2>::new());
            let producer = {
                let ring = ring.clone();
                thread::spawn(move || (0..PUSHED).for_each(|i| ring.push(record(i))))
            };
            let mut reader = Reader::default();
            let mut next = 0;
            let mut check = |taken| match taken {
                Taken::Missed(lost) => next += lost,
                Taken::Record(got) => {
                    assert_eq!(got, record(next));
                    next += 1;
                }
            };
            for _ in 0..2 {
                if let Some(taken) = reader.take(&ring) {
                    check(taken);
                }
            }
            producer.join().unwrap();
            while let Some(taken) = reader.take(&ring) {
                check(taken);
            }
            assert_eq!(next, PUSHED);
        });
    }
}
