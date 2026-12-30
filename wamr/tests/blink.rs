//! The embedded board examples against a recording host: a board's gpio,
//! timer, serial and strip are host functions, so a host that notes each call shows
//! exactly what the board would have been told, under WAMR's fast interpreter.

use goat::Boundary::{Bool, Int, Str, Unit};
use goat::{Boundary, Host, HostInterface, HostValue, Profile};
use goat_board::strip::{self, Rgb, Strip};
use goat_wamr::run_to_end;

#[derive(Debug, PartialEq)]
enum Call {
    Write(i64, bool),
    Delay(i64),
    Print(String),
    Paint(usize, Rgb),
    Show(u32),
}

/// What a board is told to do with a strip, after the range checks every
/// board shares.
#[derive(Default)]
struct Lights(Vec<Call>);

impl Strip for Lights {
    fn set(&mut self, index: usize, color: Rgb) {
        self.0.push(Call::Paint(index, color));
    }
    fn show(&mut self, pin: u32) {
        self.0.push(Call::Show(pin));
    }
}

#[derive(Default)]
struct Recording {
    calls: Vec<Call>,
    lights: Lights,
    clock: i64,
}

impl Recording {
    fn writes(&self) -> Vec<(i64, bool)> {
        self.calls
            .iter()
            .filter_map(|call| match call {
                Call::Write(pin, on) => Some((*pin, *on)),
                _ => None,
            })
            .collect()
    }

    fn serial(&self) -> Vec<&str> {
        self.calls
            .iter()
            .filter_map(|call| match call {
                Call::Print(text) => Some(text.as_str()),
                _ => None,
            })
            .collect()
    }
}

impl Host for Recording {
    fn signature(&self, module: &str, name: &str) -> Option<(Vec<Boundary>, Boundary)> {
        Some(match (module, name) {
            ("gpio", "write") => (vec![Int, Bool], Unit),
            ("timer", "delay") => (vec![Int], Unit),
            ("timer", "millis") => (vec![], Int),
            ("serial", "print") => (vec![Str], Unit),
            ("strip", "set") => (vec![Int; 4], Unit),
            ("strip", "show") => (vec![Int], Unit),
            _ => return None,
        })
    }

    fn call(&mut self, module: &str, name: &str, args: &[HostValue]) -> Result<HostValue, String> {
        use HostValue as V;
        Ok(match (module, name, args) {
            ("gpio", "write", [V::Int(pin), V::Bool(on)]) => {
                self.calls.push(Call::Write(*pin, *on));
                V::Unit
            }
            ("timer", "delay", [V::Int(ms)]) => {
                self.clock += ms;
                self.calls.push(Call::Delay(*ms));
                V::Unit
            }
            ("timer", "millis", []) => V::Int(self.clock),
            ("serial", "print", [V::Str(text)]) => {
                self.calls.push(Call::Print(text.clone()));
                V::Unit
            }
            ("strip", "set", [V::Int(index), V::Int(red), V::Int(green), V::Int(blue)]) => {
                strip::set(&mut self.lights, *index, *red, *green, *blue);
                self.calls.append(&mut self.lights.0);
                V::Unit
            }
            ("strip", "show", [V::Int(pin)]) => {
                strip::show(&mut self.lights, *pin);
                self.calls.append(&mut self.lights.0);
                V::Unit
            }
            _ => return Err(format!("bad call to {module}.{name}")),
        })
    }
}

fn record(src: &str) -> (Vec<String>, Recording) {
    let (wasm, _) = goat::compile(
        src,
        goat::Target::Wasm(Profile::Embedded),
        &HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| (c.code, c.warnings))
    .unwrap_or_else(|e| panic!("embedded program compiles: {e:?}"));
    let finished = run_to_end(&wasm, Recording::default()).expect("module loads");
    let live = finished.result.expect("program finishes");
    assert_eq!(live, 0, "nothing left allocated after teardown");
    (finished.printed, finished.host)
}

#[test]
fn blink_toggles_the_led_three_times_and_reports_on_serial() {
    let (printed, host) = record(include_str!("../../examples/blink.goat"));
    assert!(printed.is_empty());
    let on_off = [(2, true), (2, false)];
    assert_eq!(host.writes(), on_off.repeat(3));
    assert_eq!(host.serial(), ["blinking"]);
    assert_eq!(host.clock, 3000);
    assert_eq!(
        host.calls[..3],
        [
            Call::Print("blinking".into()),
            Call::Write(2, true),
            Call::Delay(500)
        ]
    );
}

#[test]
fn the_feather_blink_drives_the_red_led_on_pin_13() {
    let (printed, host) = record(include_str!("../../examples/blink_feather.goat"));
    assert!(printed.is_empty());
    let on_off = [(13, true), (13, false)];
    assert_eq!(host.writes(), on_off.repeat(3));
    assert_eq!(host.serial(), ["blinking"]);
    assert_eq!(host.clock, 1500);
}

#[test]
fn the_rainbow_paints_and_shows_the_boards_light_on_pin_2() {
    let (printed, host) = record(include_str!("../../examples/board/rainbow.goat"));
    assert!(printed.is_empty());
    let steps: Vec<_> = host.calls.chunks(3).collect();
    assert_eq!(steps.len(), 255);
    for step in &steps {
        let [
            Call::Paint(0, [red, green, blue]),
            Call::Show(2),
            Call::Delay(20),
        ] = step
        else {
            panic!("a step paints, shows and waits: {step:?}");
        };
        let total = u32::from(*red) + u32::from(*green) + u32::from(*blue);
        assert_eq!(total, 85, "one brightness all the way round");
    }
    assert_eq!(steps[0][0], Call::Paint(0, [85, 0, 0]));
    assert_eq!(steps[85][0], Call::Paint(0, [0, 85, 0]));
    assert_eq!(steps[170][0], Call::Paint(0, [0, 0, 85]));
}

#[test]
fn a_host_clock_reads_back_through_the_boundary() {
    let src = "\
now = foreign \"timer\" \"millis\" () -> Int
delay = foreign \"timer\" \"delay\" (Int) -> Unit
delay(40); delay(2);
print(now())
";
    let (printed, host) = record(src);
    assert_eq!(printed, ["42"]);
    assert_eq!(host.calls, [Call::Delay(40), Call::Delay(2)]);
}

#[test]
fn a_foreign_name_the_host_lacks_is_refused_at_load() {
    let src = "led = foreign \"gpio\" \"toggle\" (Int) -> Unit\nled(1)";
    let (wasm, _) = goat::compile(
        src,
        goat::Target::Wasm(Profile::Embedded),
        &HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| (c.code, c.warnings))
    .expect("compiles");
    let error = run_to_end(&wasm, Recording::default())
        .err()
        .expect("load fails");
    assert!(error.contains("gpio.toggle"), "{error}");
}
