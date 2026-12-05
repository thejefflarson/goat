//! Runs a compiled goat module under WAMR's fast interpreter on an Adafruit
//! Feather RP2040. The board's gpio, timer and serial are `goat_board` natives;
//! every cycle reports the measured memory budget over USB serial.
#![no_std]
#![no_main]

mod libc_stubs;
mod wamr;

use core::fmt::Write as _;

use cortex_m::asm;
use goat_board::Board;
use hal::clocks::init_clocks_and_plls;
use hal::pac;
use hal::usb::UsbBus;
use hal::{Sio, Timer, Watchdog};
use panic_halt as _;
use rp2040_hal as hal;
use usb_device::class_prelude::UsbBusAllocator;
use usb_device::device::{StringDescriptors, UsbDevice, UsbDeviceBuilder, UsbVidPid};
use usbd_serial::{SerialPort, USB_CLASS_CDC};

#[unsafe(link_section = ".boot2")]
#[used]
pub static BOOT2_FIRMWARE: [u8; 256] = rp2040_boot2::BOOT_LOADER_W25Q080;

const XTAL_HZ: u32 = 12_000_000;
const POOL_BYTES: usize = 160 * 1024;
const OPERAND_STACK_BYTES: u32 = 4096;
const STACK_PAINT: u8 = 0x5a;

static MODULE: &[u8] = include_bytes!(env!("GOAT_WASM_PATH"));

#[repr(align(8))]
struct Pool([u8; POOL_BYTES]);

static mut POOL: Pool = Pool([0; POOL_BYTES]);
static mut MODULE_RAM: [u8; MODULE.len()] = [0; MODULE.len()];
static mut USB_BUS: Option<UsbBusAllocator<UsbBus>> = None;
static mut FEATHER: Option<Feather> = None;

unsafe extern "C" {
    static __sheap: u8;
    static _stack_start: u8;
}

struct Feather {
    usb: UsbDevice<'static, UsbBus>,
    serial: SerialPort<'static, UsbBus>,
    timer: Timer,
}

impl Feather {
    fn poll(&mut self) {
        self.usb.poll(&mut [&mut self.serial]);
    }

    fn ticks(&self) -> u64 {
        self.timer.get_counter().ticks()
    }

    fn wait_for_terminal(&mut self, ms: u32) {
        let start = self.ticks();
        while !self.serial.dtr() && self.ticks() - start < u64::from(ms) * 1000 {
            self.poll();
        }
    }
}

impl Board for Feather {
    fn gpio_write(&mut self, pin: u32, on: bool) {
        if pin >= 30 {
            return;
        }
        // SAFETY: `Pins::new` took the GPIO banks out of reset, and the interpreter
        // is the only code that touches a pin after that.
        unsafe {
            let io = &*pac::IO_BANK0::ptr();
            io.gpio(pin as usize)
                .gpio_ctrl()
                .modify(|_, w| w.funcsel().sio());
            let sio = &*pac::SIO::ptr();
            sio.gpio_oe_set().write(|w| w.bits(1 << pin));
            if on {
                sio.gpio_out_set().write(|w| w.bits(1 << pin));
            } else {
                sio.gpio_out_clr().write(|w| w.bits(1 << pin));
            }
        }
    }

    fn delay_ms(&mut self, ms: u32) {
        let start = self.ticks();
        while self.ticks() - start < u64::from(ms) * 1000 {
            self.poll();
        }
    }

    fn millis(&mut self) -> u32 {
        (self.ticks() / 1000) as u32
    }

    fn serial_write(&mut self, mut bytes: &[u8]) {
        let mut spins = 0u32;
        while !bytes.is_empty() && spins < 200_000 {
            self.poll();
            match self.serial.write(bytes) {
                Ok(n) => bytes = &bytes[n..],
                Err(_) => spins += 1,
            }
        }
    }
}

/// Writes formatted text through the board's serial console.
struct Console;

impl core::fmt::Write for Console {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        feather().serial_write(text.as_bytes());
        Ok(())
    }
}

macro_rules! say {
    ($($arg:tt)*) => {{ let _ = writeln!(Console, $($arg)*); }};
}

fn feather() -> &'static mut Feather {
    // SAFETY: set once in `main` before anything calls this, and used from one core.
    unsafe { (*core::ptr::addr_of_mut!(FEATHER)).as_mut().unwrap() }
}

fn paint_stack() {
    let bottom = (&raw const __sheap) as usize;
    let sp = cortex_m::register::msp::read() as usize;
    for at in bottom..sp - 256 {
        // SAFETY: the free region between the static data and the live stack.
        unsafe { (at as *mut u8).write_volatile(STACK_PAINT) };
    }
}

/// Bytes of stack ever used: from the top of RAM to the lowest overwritten paint.
fn stack_peak() -> usize {
    let bottom = (&raw const __sheap) as usize;
    let top = (&raw const _stack_start) as usize;
    let mut at = bottom;
    // SAFETY: reads the region `paint_stack` filled.
    while at < top && unsafe { (at as *const u8).read_volatile() } == STACK_PAINT {
        at += 1;
    }
    top - at
}

fn pool_used() -> u32 {
    let info = wamr::pool_info();
    info.total - info.free
}

#[hal::entry]
fn main() -> ! {
    let mut pac = pac::Peripherals::take().unwrap();
    let mut watchdog = Watchdog::new(pac.WATCHDOG);
    let clocks = init_clocks_and_plls(
        XTAL_HZ,
        pac.XOSC,
        pac.CLOCKS,
        pac.PLL_SYS,
        pac.PLL_USB,
        &mut pac.RESETS,
        &mut watchdog,
    )
    .ok()
    .unwrap();
    let sio = Sio::new(pac.SIO);
    let _pins = hal::gpio::Pins::new(
        pac.IO_BANK0,
        pac.PADS_BANK0,
        sio.gpio_bank0,
        &mut pac.RESETS,
    );
    let timer = Timer::new(pac.TIMER, &mut pac.RESETS, &clocks);

    // SAFETY: the only references to these statics, taken once before use.
    let bus = unsafe {
        let slot = &mut *core::ptr::addr_of_mut!(USB_BUS);
        slot.insert(UsbBusAllocator::new(UsbBus::new(
            pac.USBCTRL_REGS,
            pac.USBCTRL_DPRAM,
            clocks.usb_clock,
            true,
            &mut pac.RESETS,
        )))
    };
    let serial = SerialPort::new(bus);
    let usb = UsbDeviceBuilder::new(bus, UsbVidPid(0x2e8a, 0x000a))
        .strings(&[StringDescriptors::default()
            .manufacturer("goat")
            .product("goat Feather RP2040")
            .serial_number("goat")])
        .unwrap()
        .device_class(USB_CLASS_CDC)
        .build();
    // SAFETY: written once, here, before the interpreter or `feather()` runs.
    unsafe { *core::ptr::addr_of_mut!(FEATHER) = Some(Feather { usb, serial, timer }) };

    feather().wait_for_terminal(8000);
    paint_stack();
    say!(
        "goat: rp2040 boot, module {} bytes, pool {} bytes",
        MODULE.len(),
        POOL_BYTES
    );

    // SAFETY: the pool and module copy are used only by the runtime and this thread.
    let (pool, module_ram) = unsafe {
        (
            &mut *core::ptr::addr_of_mut!(POOL),
            &mut *core::ptr::addr_of_mut!(MODULE_RAM),
        )
    };
    module_ram.copy_from_slice(MODULE);
    if !wamr::init(&mut pool.0) {
        fail("runtime init failed");
    }
    // SAFETY: `FEATHER` lives for the whole program, and this is the interpreter's thread.
    let board: &'static mut dyn Board =
        unsafe { (*core::ptr::addr_of_mut!(FEATHER)).as_mut().unwrap() };
    // SAFETY: called once, after init and before the module loads.
    if !unsafe { goat_board::natives::register(board) } {
        fail("registering natives failed");
    }
    let after_init = pool_used();
    let module = wamr::load(module_ram).unwrap_or_else(|e| fail_with("load failed", e));
    let after_load = pool_used();

    let mut env_used = 0;
    let first = wamr::run_once(module, OPERAND_STACK_BYTES, Some(&mut env_used));
    say!(
        "goat: pool used init={} load={} instance+env={} highmark={} of {}",
        after_init,
        after_load,
        env_used,
        wamr::pool_info().highmark,
        POOL_BYTES
    );
    say!(
        "goat: first run {:?} (operand stack {} bytes), c-stack peak {} bytes",
        first,
        OPERAND_STACK_BYTES,
        stack_peak()
    );

    for cycle in 1u32.. {
        let outcome = wamr::run_once(module, OPERAND_STACK_BYTES, None);
        say!(
            "goat: cycle {} {:?} pool-highmark={} c-stack-peak={}",
            cycle,
            outcome,
            wamr::pool_info().highmark,
            stack_peak()
        );
        feather().delay_ms(2000);
    }
    unreachable!()
}

fn fail(message: &str) -> ! {
    fail_with(message, "")
}

fn fail_with(message: &str, detail: impl core::fmt::Display) -> ! {
    loop {
        say!("goat: {message} {detail}");
        feather().delay_ms(1000);
        asm::nop();
    }
}
