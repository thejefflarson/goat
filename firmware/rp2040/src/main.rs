//! Runs a compiled goat module under WAMR's fast interpreter on an Adafruit
//! Feather RP2040. The board's gpio, timer and serial are `goat_board` natives;
//! every cycle reports the measured memory budget over USB serial.
#![no_std]
#![no_main]

use goat_board::Board;
use goat_board::driver::{self, Layout};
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
    let (bus, pool, module_ram) = unsafe {
        let slot = &mut *core::ptr::addr_of_mut!(USB_BUS);
        let bus = slot.insert(UsbBusAllocator::new(UsbBus::new(
            pac.USBCTRL_REGS,
            pac.USBCTRL_DPRAM,
            clocks.usb_clock,
            true,
            &mut pac.RESETS,
        )));
        (
            bus,
            core::slice::from_raw_parts_mut((&raw mut POOL).cast::<u8>(), POOL_BYTES),
            core::slice::from_raw_parts_mut((&raw mut MODULE_RAM).cast::<u8>(), MODULE.len()),
        )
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
    // SAFETY: written once, here, and this is the only reference taken.
    let feather =
        unsafe { (*core::ptr::addr_of_mut!(FEATHER)).insert(Feather { usb, serial, timer }) };

    feather.wait_for_terminal(8000);
    paint_stack();
    driver::run(
        feather,
        Layout {
            module: MODULE,
            module_ram,
            pool,
            stack_peak,
            operand_stack: OPERAND_STACK_BYTES,
        },
    )
}
