//! The interrupt handlers behind a program's events: a periodic timer for
//! `Tick` and the BOOT button for `ButtonPressed`. Each pushes a record and
//! returns. Both run at esp-hal's default priority on the one core, so neither
//! preempts the other, and the ring has one producer at a time.

use core::cell::RefCell;

use critical_section::Mutex;
use esp_hal::Blocking;
use esp_hal::delay::Delay;
use esp_hal::gpio::{AnyPin, Event, Input, InputConfig, Io, Pull};
use esp_hal::handler;
use esp_hal::peripherals::{IO_MUX, TIMG0};
use esp_hal::time::{Duration, Instant};
use esp_hal::timer::PeriodicTimer;
use esp_hal::timer::timg::TimerGroup;
use goat_board::events::{Debounce, Handled, Kind, RING, TICK_MS};

/// The BOOT button on both devkits, which pulls the pin low when pressed.
pub const BUTTON_PIN: u8 = 9;
const SETTLE_MS: u32 = 1;

static TICKER: Mutex<RefCell<Option<PeriodicTimer<'static, Blocking>>>> =
    Mutex::new(RefCell::new(None));
static BUTTON: Mutex<RefCell<Option<(Input<'static>, Debounce)>>> = Mutex::new(RefCell::new(None));

/// The peripherals the handlers take over.
pub struct Sources {
    pub timg0: TIMG0<'static>,
    pub io_mux: IO_MUX<'static>,
}

pub fn now_ms() -> u32 {
    Instant::now().duration_since_epoch().as_millis() as u32
}

/// Turns on the sources of the handled events. Call once.
pub fn listen(sources: Sources, handled: Handled) {
    if handled.button {
        let mut io = Io::new(sources.io_mux);
        io.set_interrupt_handler(button);
        // SAFETY: `gpio_write` refuses this pin while the button listens.
        let pin = unsafe { AnyPin::steal(BUTTON_PIN) };
        let mut input = Input::new(pin, InputConfig::default().with_pull(Pull::Up));
        // The pull-up takes microseconds to raise the line, which is not an edge
        // to count.
        Delay::new().delay_millis(SETTLE_MS);
        critical_section::with(|cs| {
            input.clear_interrupt();
            input.listen(Event::AnyEdge);
            // Read after listening, so a later change has an edge to report it.
            let debounce = Debounce::new(input.is_low());
            BUTTON.replace(cs, Some((input, debounce)));
        });
    }
    if handled.tick || cfg!(feature = "rehearsal") {
        let mut timer = PeriodicTimer::new(TimerGroup::new(sources.timg0).timer0);
        #[cfg(not(feature = "rehearsal"))]
        timer.set_interrupt_handler(tick);
        #[cfg(feature = "rehearsal")]
        rehearsal::bind_tick();
        critical_section::with(|cs| {
            // A period of a few milliseconds is in every timer's range.
            if timer.start(Duration::from_millis(TICK_MS.into())).is_ok() {
                timer.listen();
            }
            TICKER.replace(cs, Some(timer));
        });
    }
}

#[cfg(not(feature = "rehearsal"))]
#[handler]
fn tick() {
    on_tick();
}

fn on_tick() {
    critical_section::with(|cs| {
        if let Some(timer) = TICKER.borrow_ref_mut(cs).as_mut() {
            timer.clear_interrupt();
        }
    });
    #[cfg(feature = "rehearsal")]
    if rehearsal::over() {
        return;
    }
    RING.push(Kind::Tick.record(now_ms()));
}

#[handler]
fn button() {
    critical_section::with(|cs| {
        if let Some((input, debounce)) = BUTTON.borrow_ref_mut(cs).as_mut()
            && input.is_interrupt_set()
        {
            // Cleared before the read: an edge after the clear runs this
            // handler again, so the last level read is the one the pin keeps.
            input.clear_interrupt();
            let now = now_ms();
            if debounce.edge(now, input.is_low()) {
                RING.push(Kind::Button.record(now));
            }
        }
    });
}

/// QEMU has no button to press, so the tick interrupt pushes the presses itself:
/// one, then a burst that overflows the ring. After the last tick the program
/// ends, so its live allocations can be counted.
///
/// QEMU's interrupt matrix also reads every status register as 0, which
/// esp-hal's dispatcher takes to mean that no handler is due, so this build
/// binds the timer straight to a CPU interrupt.
#[cfg(feature = "rehearsal")]
pub mod rehearsal {
    use core::sync::atomic::{AtomicU32, Ordering};

    use esp_hal::interrupt::{self, DirectBindableCpuInterrupt, Priority};
    use esp_hal::peripherals::Interrupt;
    use goat_board::events::{Kind, RING};

    const PRESS_AT: u32 = 3;
    const BURST_AT: u32 = 6;
    const BURST: u32 = 100;
    const LAST: u32 = 20;

    static TICKS: AtomicU32 = AtomicU32::new(0);

    pub fn over() -> bool {
        TICKS.load(Ordering::Relaxed) >= LAST
    }

    pub fn bind_tick() {
        interrupt::enable_direct(
            Interrupt::TG0_T0_LEVEL,
            Priority::Priority1,
            DirectBindableCpuInterrupt::Interrupt0,
            trap,
        );
    }

    extern "C" fn on_interrupt() {
        super::on_tick();
        let tick = TICKS.load(Ordering::Relaxed) + 1;
        TICKS.store(tick, Ordering::Relaxed);
        let presses = match tick {
            PRESS_AT => 1,
            BURST_AT => BURST,
            _ => 0,
        };
        (0..presses).for_each(|_| RING.push(Kind::Button.record(super::now_ms())));
    }

    /// A trap entry: saves what a Rust function may clobber, runs
    /// `on_interrupt` and returns from the trap.
    ///
    /// It sits in RAM, within a jump of the vector table.
    ///
    /// # Safety
    /// Only the CPU may enter it, from the vector table, with interrupts off.
    #[unsafe(naked)]
    #[unsafe(link_section = ".rwtext")]
    unsafe extern "C" fn trap() {
        core::arch::naked_asm!(
            "addi sp, sp, -64",
            "sw ra, 0(sp)",
            "sw t0, 4(sp)",
            "sw t1, 8(sp)",
            "sw t2, 12(sp)",
            "sw t3, 16(sp)",
            "sw t4, 20(sp)",
            "sw t5, 24(sp)",
            "sw t6, 28(sp)",
            "sw a0, 32(sp)",
            "sw a1, 36(sp)",
            "sw a2, 40(sp)",
            "sw a3, 44(sp)",
            "sw a4, 48(sp)",
            "sw a5, 52(sp)",
            "sw a6, 56(sp)",
            "sw a7, 60(sp)",
            "call {handler}",
            "lw ra, 0(sp)",
            "lw t0, 4(sp)",
            "lw t1, 8(sp)",
            "lw t2, 12(sp)",
            "lw t3, 16(sp)",
            "lw t4, 20(sp)",
            "lw t5, 24(sp)",
            "lw t6, 28(sp)",
            "lw a0, 32(sp)",
            "lw a1, 36(sp)",
            "lw a2, 40(sp)",
            "lw a3, 44(sp)",
            "lw a4, 48(sp)",
            "lw a5, 52(sp)",
            "lw a6, 56(sp)",
            "lw a7, 60(sp)",
            "addi sp, sp, 64",
            "mret",
            handler = sym on_interrupt,
        )
    }
}
