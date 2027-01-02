//! The interrupt handlers behind a program's events: a timer alarm for `Tick`
//! and a button between GPIO9 and ground for `ButtonPressed`. Each pushes a
//! record and returns. Both interrupts keep the reset priority on core 0, so
//! neither preempts the other, and the ring has one producer at a time.

use core::cell::RefCell;

use critical_section::Mutex;
use embedded_hal::digital::InputPin;
use goat_board::events::{Debounce, Handled, Kind, RING, TICK_MS};
use hal::fugit::ExtU32;
use hal::gpio::{FunctionSioInput, Interrupt as Edge, Pin, PullUp, bank0::Gpio9};
use hal::pac::{self, interrupt};
use hal::timer::{Alarm, Alarm0};
use rp2040_hal as hal;

pub const BUTTON_PIN: u32 = 9;
/// About a millisecond at the 125 MHz system clock.
const SETTLE_CYCLES: u32 = 125_000;

type ButtonPin = Pin<Gpio9, FunctionSioInput, PullUp>;

static TICKER: Mutex<RefCell<Option<Alarm0>>> = Mutex::new(RefCell::new(None));
static BUTTON: Mutex<RefCell<Option<(ButtonPin, Debounce)>>> = Mutex::new(RefCell::new(None));

/// The peripherals the handlers take over.
pub struct Sources {
    pub alarm: Alarm0,
    pub button: Pin<Gpio9, hal::gpio::FunctionNull, hal::gpio::PullDown>,
}

pub fn now_ms() -> u32 {
    // SAFETY: reading the free-running counter's raw registers changes nothing.
    let timer = unsafe { &*pac::TIMER::ptr() };
    let micros = loop {
        let high = timer.timerawh().read().bits();
        let low = timer.timerawl().read().bits();
        if timer.timerawh().read().bits() == high {
            break u64::from(high) << 32 | u64::from(low);
        }
    };
    (micros / 1000) as u32
}

fn schedule(alarm: &mut Alarm0) {
    // A few milliseconds is within every alarm's range.
    let _ = alarm.schedule(TICK_MS.millis());
}

/// Turns on the sources of the handled events. Call once.
pub fn listen(sources: Sources, handled: Handled) {
    critical_section::with(|cs| {
        if handled.button {
            let mut pin = sources.button.into_pull_up_input();
            // The pull-up takes microseconds to raise the line, which is not an
            // edge to count.
            cortex_m::asm::delay(SETTLE_CYCLES);
            pin.clear_interrupt(Edge::EdgeLow);
            pin.clear_interrupt(Edge::EdgeHigh);
            pin.set_interrupt_enabled(Edge::EdgeLow, true);
            pin.set_interrupt_enabled(Edge::EdgeHigh, true);
            // Read after enabling, so a later change has an edge to report it.
            let debounce = Debounce::new(pin.is_low() == Ok(true));
            BUTTON.replace(cs, Some((pin, debounce)));
            // SAFETY: the handler's state is in place, and no critical section
            // relies on this interrupt being masked at the controller.
            unsafe { pac::NVIC::unmask(pac::Interrupt::IO_IRQ_BANK0) };
        }
        if handled.tick {
            let mut alarm = sources.alarm;
            schedule(&mut alarm);
            alarm.enable_interrupt();
            TICKER.replace(cs, Some(alarm));
            // SAFETY: as above.
            unsafe { pac::NVIC::unmask(pac::Interrupt::TIMER_IRQ_0) };
        }
    });
}

#[interrupt]
fn TIMER_IRQ_0() {
    critical_section::with(|cs| {
        if let Some(alarm) = TICKER.borrow_ref_mut(cs).as_mut() {
            alarm.clear_interrupt();
            schedule(alarm);
        }
    });
    RING.push(Kind::Tick.record(now_ms()));
}

#[interrupt]
fn IO_IRQ_BANK0() {
    critical_section::with(|cs| {
        if let Some((pin, debounce)) = BUTTON.borrow_ref_mut(cs).as_mut()
            && (pin.interrupt_status(Edge::EdgeLow) || pin.interrupt_status(Edge::EdgeHigh))
        {
            // Cleared before the read: an edge after the clear runs this
            // handler again, so the last level read is the one the pin keeps.
            pin.clear_interrupt(Edge::EdgeLow);
            pin.clear_interrupt(Edge::EdgeHigh);
            let now = now_ms();
            if debounce.edge(now, pin.is_low() == Ok(true)) {
                RING.push(Kind::Button.record(now));
            }
        }
    });
}
