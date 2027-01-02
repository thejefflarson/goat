//! A board's event program end to end with no board (ADR 0052): the embedded
//! module runs under wasmtime, driven by the loop the firmware runs
//! (`goat_board::events::drive`), with a board that pushes scripted records.

use goat::{EmbeddedLimits, HostInterface, HostKind, Target};
use goat_board::Board;
use goat_board::events::{App, Event, Handled, Kind, drive};
use goat_board::ring::{Record, Ring};
use std::process::Command;
use wasmtime::{Caller, Engine, Instance, Linker, Module, Store, TypedFunc};

const COUNTER: &str = include_str!("../../examples/board/button_counter.goat");

#[derive(Default)]
struct Console {
    printed: String,
    pins: Vec<(i64, bool)>,
}

fn string(caller: &mut Caller<'_, Console>, at: i32) -> String {
    let memory = caller.get_export("memory").and_then(|e| e.into_memory());
    let data = memory.expect("the module exports memory").data(&*caller);
    let word = |from: usize| u32::from_le_bytes(data[from..from + 4].try_into().unwrap()) as usize;
    let len = word(at as usize + goat_abi::layout::STR_LEN as usize);
    let start = at as usize + goat_abi::layout::STR_BYTES as usize;
    String::from_utf8(data[start..start + len].to_vec()).unwrap()
}

fn host(engine: &Engine) -> Linker<Console> {
    let mut linker = Linker::new(engine);
    let text = |c: &mut Console, text: String| c.printed.push_str(&text);
    linker
        .func_wrap(
            "goat",
            "print-int",
            move |mut c: Caller<'_, Console>, n: i64| text(c.data_mut(), format!("{n}\n")),
        )
        .unwrap();
    linker
        .func_wrap(
            "goat",
            "print-string",
            move |mut c: Caller<'_, Console>, at: i32| {
                let line = string(&mut c, at);
                text(c.data_mut(), format!("{line}\n"))
            },
        )
        .unwrap();
    linker
        .func_wrap(
            "goat",
            "write-int",
            move |mut c: Caller<'_, Console>, n: i64| text(c.data_mut(), n.to_string()),
        )
        .unwrap();
    linker
        .func_wrap(
            "goat",
            "write-string",
            move |mut c: Caller<'_, Console>, at: i32| {
                let part = string(&mut c, at);
                text(c.data_mut(), part)
            },
        )
        .unwrap();
    linker
        .func_wrap("goat", "write-end", move |mut c: Caller<'_, Console>| {
            text(c.data_mut(), "\n".to_string())
        })
        .unwrap();
    linker
        .func_wrap(
            "gpio",
            "write",
            |mut c: Caller<'_, Console>, pin: i64, on: i32| c.data_mut().pins.push((pin, on != 0)),
        )
        .unwrap();
    linker
}

/// A board that pushes one scripted batch each time the loop sleeps.
struct Script<'r> {
    ring: &'r Ring<4>,
    batches: std::vec::IntoIter<Vec<Record>>,
}

impl Board for Script<'_> {
    fn gpio_write(&mut self, _: u32, _: bool) {}
    fn delay_ms(&mut self, _: u32) {}
    fn millis(&mut self) -> u32 {
        0
    }
    fn serial_write(&mut self, _: &[u8]) {}
    fn strip(&mut self) -> Option<&mut dyn goat_board::strip::Strip> {
        None
    }
    fn listen(&mut self, _: Handled) {}
    fn sleep(&mut self, _: &dyn Fn() -> bool) -> bool {
        let Some(batch) = self.batches.next() else {
            return false;
        };
        batch.into_iter().for_each(|record| self.ring.push(record));
        true
    }
}

struct Wasm<'r> {
    store: Store<Console>,
    instance: Instance,
    board: Script<'r>,
    model: i32,
}

impl Wasm<'_> {
    fn export<P: wasmtime::WasmParams, R: wasmtime::WasmResults>(
        &mut self,
        name: &str,
    ) -> TypedFunc<P, R> {
        self.instance
            .get_typed_func(&mut self.store, name)
            .unwrap_or_else(|e| panic!("{name}: {e}"))
    }
}

impl App for Wasm<'_> {
    type Error = wasmtime::Error;

    fn board(&mut self) -> &mut dyn Board {
        &mut self.board
    }

    fn handled(&mut self) -> Handled {
        let mut handled = Handled::default();
        for tag in ["Tick", "ButtonPressed", "Missed"] {
            let export = format!("goat_event_{tag}");
            if self.instance.get_func(&mut self.store, &export).is_some() {
                handled.name(tag.as_bytes());
            }
        }
        handled
    }

    fn setup(&mut self) -> wasmtime::Result<()> {
        let setup = self.export::<(), i32>("goat_setup");
        self.model = setup.call(&mut self.store, ())?;
        Ok(())
    }

    fn update(&mut self, event: Event) -> wasmtime::Result<()> {
        let event = match event {
            Event::Tick(dt) => {
                let tick = self.export::<f32, i32>("goat_event_Tick");
                tick.call(&mut self.store, dt)?
            }
            Event::ButtonPressed(at) => {
                let press = self.export::<i32, i32>("goat_event_ButtonPressed");
                press.call(&mut self.store, at)?
            }
            Event::Missed(lost) => {
                let missed = self.export::<i32, i32>("goat_event_Missed");
                missed.call(&mut self.store, lost)?
            }
        };
        let update = self.export::<(i32, i32), i32>("goat_update");
        self.model = update.call(&mut self.store, (self.model, event))?;
        Ok(())
    }

    fn draw(&mut self) -> wasmtime::Result<()> {
        let draw = self.export::<i32, ()>("goat_draw");
        draw.call(&mut self.store, self.model)
    }

    fn teardown(&mut self) -> wasmtime::Result<u32> {
        let release = self.export::<i32, ()>("goat_release_model");
        release.call(&mut self.store, self.model)?;
        let shutdown = self.export::<(), ()>("goat_shutdown");
        shutdown.call(&mut self.store, ())?;
        let live = self.export::<(), i32>("goat_live_allocs");
        Ok(live.call(&mut self.store, ())? as u32)
    }
}

/// Runs `source` on `batches` of records: what it printed, the pins it wrote,
/// and the allocations it left.
fn run(source: &str, batches: Vec<Vec<Record>>) -> (String, Vec<(i64, bool)>, u32) {
    let compiled = goat::compile(
        source,
        Target::Embedded(EmbeddedLimits::C3),
        &HostInterface::of(HostKind::Board),
    )
    .unwrap_or_else(|errors| panic!("{errors:?}"));
    let engine = Engine::default();
    let module = Module::new(&engine, &compiled.code).unwrap();
    let mut store = Store::new(&engine, Console::default());
    let mut linker = host(&engine);
    linker.define_unknown_imports_as_traps(&module).unwrap();
    let instance = linker.instantiate(&mut store, &module).unwrap();
    let ring = Ring::new();
    let mut app = Wasm {
        store,
        instance,
        board: Script {
            ring: &ring,
            batches: batches.into_iter(),
        },
        model: 0,
    };
    let live = drive(&mut app, &ring).unwrap();
    let Console { printed, pins } = app.store.into_data();
    (printed, pins, live)
}

#[test]
fn ticks_and_presses_update_the_model_and_leave_nothing_allocated() {
    let mut batches: Vec<_> = (1..=12).map(|n| vec![Kind::Tick.record(n * 16)]).collect();
    batches.push(vec![Kind::Button.record(200)]);
    batches.push((0..10).map(|n| Kind::Button.record(300 + n)).collect());
    let (printed, pins, live) = run(COUNTER, batches);
    assert_eq!(printed, "ten ticks\npressed\nmissed\n7\n");
    assert_eq!(pins, [(2, true), (2, false), (2, true), (2, false)]);
    assert_eq!(live, 0);
}

#[test]
fn only_the_events_update_names_are_delivered() {
    let source = "init = {n: 0}\n\
                  update = program(m, e) do match e do \
                  ButtonPressed(at) then print(at); m else m done done\n\
                  draw = program(m) do [] done\n";
    let batch = vec![Kind::Tick.record(16), Kind::Button.record(40)];
    assert_eq!(run(source, vec![batch]).0, "40\n");
}

#[test]
fn check_takes_the_boards_events_when_a_board_is_named() {
    let example = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../examples/board/button_counter.goat"
    );
    let check = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_goat"))
            .arg("check")
            .args(args)
            .arg(example)
            .output()
            .expect("run goat")
    };
    assert!(check(&["--board", "c3"]).status.success());
    assert!(!check(&[]).status.success());
    assert!(!check(&["--board", "esp8266"]).status.success());
}
