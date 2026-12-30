//! The event loop of a board program with `init`, `update` and `draw`
//! (ADR 0052). Interrupt handlers push records into [`RING`]; [`drive`] turns
//! them into the events of `goat_interface`'s board vocabulary and sleeps
//! between them. goat code never runs in interrupt context.

use goat_abi::pacing::clamp_step;

use crate::Board;
use crate::ring::{Reader, Record, Ring, Taken};

/// The records the board's interrupt handlers push, and the only producer of
/// which they must all be: they run at one priority, so none preempts another.
#[cfg(not(loom))]
pub static RING: Ring<64> = Ring::new();

/// The time between ticks, about 60 a second as the other hosts send frames.
pub const TICK_MS: u32 = 16;

/// Contacts bounce for a few milliseconds, on the way down and on the way up.
const DEBOUNCE_MS: u32 = 20;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Kind {
    Tick,
    Button,
}

impl Kind {
    pub fn record(self, at_ms: u32) -> Record {
        Record {
            kind: self as u32,
            at_ms,
            value: 0,
        }
    }
}

/// Tells one press of a button from the bounces around it. It is told of every
/// edge, with the level the pin is read at afterwards.
#[derive(Clone, Copy, Debug)]
pub struct Debounce {
    last_edge: Option<u32>,
    low: bool,
}

impl Debounce {
    /// A button read `low` (held down) or not when its edges start to count.
    pub const fn new(low: bool) -> Self {
        Debounce {
            last_edge: None,
            low,
        }
    }

    /// Whether the edge at `at_ms` starts a press: it ends a quiet spell that
    /// the pin spent high. `low` is not asked, because a contact may have
    /// bounced back up by the time the pin is read, and that bounce's own edge
    /// is still to come.
    pub fn edge(&mut self, at_ms: u32, low: bool) -> bool {
        let quiet = self
            .last_edge
            .is_none_or(|last| at_ms.wrapping_sub(last) >= DEBOUNCE_MS);
        let press = quiet && !self.low;
        self.last_edge = Some(at_ms);
        self.low = low;
        press
    }
}

/// The events the program's `update` names: the sources a host turns on.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Handled {
    pub tick: bool,
    pub button: bool,
    pub missed: bool,
}

impl Handled {
    /// Marks the event `tag` as handled.
    pub fn name(&mut self, tag: &[u8]) {
        match tag {
            b"Tick" => self.tick = true,
            b"ButtonPressed" => self.button = true,
            b"Missed" => self.missed = true,
            _ => {}
        }
    }
}

/// An event `update` receives.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Event {
    /// Milliseconds since the last tick.
    Tick(f32),
    /// [`Board::millis`] at the press.
    ButtonPressed(i32),
    /// How many records the queue dropped.
    Missed(i32),
}

/// A compiled program with `init`, `update` and `draw`, as one backend runs it.
pub trait App {
    type Error;

    fn board(&mut self) -> &mut dyn Board;
    /// The events the program handles.
    fn handled(&mut self) -> Handled;
    /// Builds the model from `init`.
    fn setup(&mut self) -> Result<(), Self::Error>;
    /// Replaces the model with what `update` returns for `event`.
    fn update(&mut self, event: Event) -> Result<(), Self::Error>;
    fn draw(&mut self) -> Result<(), Self::Error>;
    /// Drops the model and the program's closures, and counts what is still
    /// allocated.
    fn teardown(&mut self) -> Result<u32, Self::Error>;
}

/// Runs `app` on the events of `ring` until the board stops sleeping, which
/// only a build that rehearses events does, and returns the live allocations.
///
/// `draw` runs once after `init` and once after each batch of events, a batch
/// being what had arrived when the loop woke, so a program slower than its
/// events still draws.
pub fn drive<A: App, const SLOTS: usize>(app: &mut A, ring: &Ring<SLOTS>) -> Result<u32, A::Error> {
    let handled = app.handled();
    app.setup()?;
    app.draw()?;
    let mut reader = Reader::at(Reader::mark(ring));
    let mut last_tick = app.board().millis();
    app.board().listen(handled);
    loop {
        let mark = Reader::mark(ring);
        let mut updated = false;
        while reader.is_before(mark) {
            let Some(taken) = reader.take(ring) else {
                break;
            };
            if let Some(event) = event_of(taken, handled, &mut last_tick) {
                app.update(event)?;
                updated = true;
            }
        }
        if updated {
            app.draw()?;
        }
        let pending = || reader.is_before(Reader::mark(ring));
        if !app.board().sleep(&pending) {
            break;
        }
    }
    app.teardown()
}

/// The event `taken` stands for, if the program handles it.
fn event_of(taken: Taken, handled: Handled, last_tick: &mut u32) -> Option<Event> {
    let record = match taken {
        Taken::Missed(lost) => {
            let lost = i32::try_from(lost).unwrap_or(i32::MAX);
            return handled.missed.then_some(Event::Missed(lost));
        }
        Taken::Record(record) => record,
    };
    if record.kind == Kind::Tick as u32 {
        let elapsed = record.at_ms.wrapping_sub(*last_tick);
        *last_tick = record.at_ms;
        let step = clamp_step(f64::from(elapsed)) as f32;
        handled.tick.then_some(Event::Tick(step))
    } else {
        handled
            .button
            .then_some(Event::ButtonPressed(record.at_ms as i32))
    }
}

#[cfg(all(test, not(loom)))]
mod tests {
    use super::*;
    use std::vec::Vec;

    /// A board that pushes one scripted batch each time the loop sleeps.
    struct Script<'r> {
        ring: &'r Ring<4>,
        batches: std::vec::IntoIter<Vec<Record>>,
        listened: Option<Handled>,
    }

    impl Board for Script<'_> {
        fn gpio_write(&mut self, _: u32, _: bool) {}
        fn delay_ms(&mut self, _: u32) {}
        fn millis(&mut self) -> u32 {
            100
        }
        fn serial_write(&mut self, _: &[u8]) {}
        fn strip(&mut self) -> Option<&mut dyn crate::strip::Strip> {
            None
        }
        fn listen(&mut self, handled: Handled) {
            self.listened = Some(handled);
        }
        fn sleep(&mut self, pending: &dyn Fn() -> bool) -> bool {
            assert!(!pending(), "the loop sleeps only on an empty ring");
            let Some(batch) = self.batches.next() else {
                return false;
            };
            batch.into_iter().for_each(|record| self.ring.push(record));
            true
        }
    }

    #[derive(Debug, PartialEq)]
    enum Call {
        Setup,
        Update(Event),
        Draw,
        Teardown,
    }

    struct Recorded<'r> {
        board: Script<'r>,
        handled: Handled,
        calls: Vec<Call>,
    }

    impl App for Recorded<'_> {
        type Error = ();

        fn board(&mut self) -> &mut dyn Board {
            &mut self.board
        }
        fn handled(&mut self) -> Handled {
            self.handled
        }
        fn setup(&mut self) -> Result<(), ()> {
            self.calls.push(Call::Setup);
            Ok(())
        }
        fn update(&mut self, event: Event) -> Result<(), ()> {
            self.calls.push(Call::Update(event));
            Ok(())
        }
        fn draw(&mut self) -> Result<(), ()> {
            self.calls.push(Call::Draw);
            Ok(())
        }
        fn teardown(&mut self) -> Result<u32, ()> {
            self.calls.push(Call::Teardown);
            Ok(0)
        }
    }

    fn run(handled: Handled, batches: Vec<Vec<Record>>) -> Vec<Call> {
        let ring = Ring::new();
        let mut app = Recorded {
            board: Script {
                ring: &ring,
                batches: batches.into_iter(),
                listened: None,
            },
            handled,
            calls: Vec::new(),
        };
        assert_eq!(drive(&mut app, &ring), Ok(0));
        assert_eq!(app.board.listened, Some(handled));
        app.calls
    }

    const ALL: Handled = Handled {
        tick: true,
        button: true,
        missed: true,
    };

    #[test]
    fn events_reach_update_in_order_and_each_batch_is_drawn_once() {
        let calls = run(
            ALL,
            std::vec![
                std::vec![Kind::Tick.record(116), Kind::Button.record(120)],
                std::vec![Kind::Tick.record(1000)],
            ],
        );
        assert_eq!(
            calls,
            [
                Call::Setup,
                Call::Draw,
                Call::Update(Event::Tick(16.0)),
                Call::Update(Event::ButtonPressed(120)),
                Call::Draw,
                Call::Update(Event::Tick(250.0)),
                Call::Draw,
                Call::Teardown,
            ]
        );
    }

    #[test]
    fn an_overflow_arrives_as_missed_before_what_survived() {
        let burst = (1..=5).map(|n| Kind::Button.record(n)).collect();
        let calls = run(ALL, std::vec![burst]);
        assert_eq!(
            calls[2..6],
            [
                Call::Update(Event::Missed(2)),
                Call::Update(Event::ButtonPressed(3)),
                Call::Update(Event::ButtonPressed(4)),
                Call::Update(Event::ButtonPressed(5)),
            ]
        );
    }

    #[test]
    fn an_event_the_program_does_not_name_is_not_delivered() {
        let burst = (1..=5).map(|n| Kind::Button.record(n)).collect();
        let tick_only = Handled {
            tick: true,
            ..Handled::default()
        };
        assert_eq!(
            run(tick_only, std::vec![burst]),
            [Call::Setup, Call::Draw, Call::Teardown]
        );
    }

    const DOWN: bool = true;
    const UP: bool = false;

    /// When each press counts, given the time and level read at every edge of a
    /// button that starts released.
    fn presses(edges: &[(u32, bool)]) -> Vec<u32> {
        let mut button = Debounce::new(UP);
        edges
            .iter()
            .filter(|&&(at, low)| button.edge(at, low))
            .map(|&(at, _)| at)
            .collect()
    }

    #[test]
    fn a_clean_press_and_release_is_one_press() {
        assert_eq!(presses(&[(100, DOWN), (180, UP)]), [100]);
    }

    #[test]
    fn a_bounce_on_press_is_one_press() {
        let edges = [(100, DOWN), (101, UP), (103, DOWN), (180, UP)];
        assert_eq!(presses(&edges), [100]);
    }

    #[test]
    fn a_bounce_on_release_after_a_long_hold_is_not_a_press() {
        let edges = [(100, DOWN), (900, UP), (901, DOWN), (903, UP)];
        assert_eq!(presses(&edges), [100]);
    }

    #[test]
    fn two_quick_presses_are_two() {
        let edges = [(100, DOWN), (140, UP), (170, DOWN), (210, UP)];
        assert_eq!(presses(&edges), [100, 170]);
    }

    #[test]
    fn a_press_that_has_bounced_back_up_when_read_still_counts() {
        let edges = [(100, UP), (100, DOWN), (180, UP)];
        assert_eq!(presses(&edges), [100]);
    }

    #[test]
    fn releasing_a_button_held_from_the_start_is_not_a_press() {
        let mut button = Debounce::new(DOWN);
        assert!(!button.edge(500, UP));
        assert!(button.edge(600, DOWN));
    }

    #[test]
    fn a_tag_the_board_does_not_send_is_ignored() {
        let mut handled = Handled::default();
        for tag in [&b"Tick"[..], b"Missed", b"Other"] {
            handled.name(tag);
        }
        assert_eq!(
            handled,
            Handled {
                tick: true,
                button: false,
                missed: true
            }
        );
    }
}
