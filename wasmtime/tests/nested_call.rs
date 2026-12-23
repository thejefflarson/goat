//! A host function that calls back into the guest can catch the error that ends the nested
//! call, and the outer call carries on. Containing a failed task on a host that runs it inside
//! `spawn` rests on this (ADR 0050).

use goat_wasmtime::{build_engine, engine_config, interruptible, pulley, threaded_config};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use wasmtime::{
    Caller, Engine, Instance, Linker, Module, Store, Trap, UpdateDeadline, WasmResults,
};

const SUCCEED: i32 = 0;
const HOST_ERROR: i32 = 1;
const UNREACHABLE: i32 = 2;
const STACK_OVERFLOW: i32 = 3;
const SPIN_UNTIL_STOPPED: i32 = 4;

const KEPT: i32 = 1234;

/// What `outer` answers: the failed calls, how the last one ended, the memory count, the
/// global count, and a local it held across them all.
type Outer = (i32, i32, i32, i32, i32);

/// `try` calls `nested` and answers how it ended: a mode number. `nested` counts itself in
/// memory and in a global before it ends.
const GUEST: &str = r#"
(module
  (import "host" "try" (func $try (param i32) (result i32)))
  (import "host" "fail" (func $fail))
  (import "host" "press_stop" (func $press_stop))
  (memory (export "memory") 1)
  (global $writes (mut i32) (i32.const 0))
  (global $depth (export "depth") (mut i32) (i32.const 0))

  (func $recurse (export "recurse") (param $n i32) (result i32)
    (global.set $depth (local.get $n))
    (i32.add (call $recurse (i32.add (local.get $n) (i32.const 1))) (i32.const 1)))

  (func $host_error (call $fail))

  (func (export "nested") (param $mode i32)
    (i32.store (i32.const 0) (i32.add (i32.load (i32.const 0)) (i32.const 1)))
    (global.set $writes (i32.add (global.get $writes) (i32.const 1)))
    (if (i32.eq (local.get $mode) (i32.const 1)) (then (return_call $host_error)))
    (if (i32.eq (local.get $mode) (i32.const 2)) (then unreachable))
    (if (i32.eq (local.get $mode) (i32.const 3))
      (then (drop (call $recurse (i32.const 0)))))
    (if (i32.eq (local.get $mode) (i32.const 4))
      (then (call $press_stop) (loop $spin (br $spin)))))

  (func (export "outer") (param $mode i32) (param $times i32)
    (result i32 i32 i32 i32 i32)
    (local $i i32) (local $failed i32) (local $kept i32)
    (local.set $kept (i32.const 1234))
    (loop $again
      (local.set $failed
        (i32.add (local.get $failed) (i32.ne (call $try (local.get $mode)) (i32.const 0))))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br_if $again (i32.lt_u (local.get $i) (local.get $times))))
    (local.get $failed)
    (call $try (i32.const 0))
    (i32.load (i32.const 0))
    (global.get $writes)
    (local.get $kept))

  (func (export "try_once") (param $mode i32) (result i32)
    (call $try (local.get $mode)))

  (func $descend (export "descend") (param $frames i32) (param $mode i32) (result i32)
    (if (result i32) (i32.eqz (local.get $frames))
      (then (call $try (local.get $mode)))
      (else (i32.add
        (call $descend (i32.sub (local.get $frames) (i32.const 1)) (local.get $mode))
        (i32.const 0))))))
"#;

#[derive(Default)]
struct State {
    ended: Vec<i32>,
    stop: Arc<AtomicBool>,
    swallow_stop: bool,
}

fn cranelift() -> Engine {
    let mut config = threaded_config();
    interruptible(&mut config);
    let engine = build_engine(&config).expect("an engine");
    assert!(!engine.is_pulley());
    engine
}

fn pulley_engine() -> Engine {
    let mut config = engine_config();
    pulley(&mut config).expect("pulley");
    interruptible(&mut config);
    let engine = build_engine(&config).expect("an engine");
    assert!(engine.is_pulley());
    engine
}

fn how_it_ended(error: &wasmtime::Error) -> Option<i32> {
    match error.downcast_ref::<Trap>() {
        Some(Trap::UnreachableCodeReached) => Some(UNREACHABLE),
        Some(Trap::StackOverflow) => Some(STACK_OVERFLOW),
        Some(Trap::Interrupt) => Some(SPIN_UNTIL_STOPPED),
        Some(_) => None,
        None => (error.root_cause().to_string() == "boom").then_some(HOST_ERROR),
    }
}

fn call_nested(mut caller: Caller<'_, State>, mode: i32) -> wasmtime::Result<i32> {
    let nested = caller
        .get_export("nested")
        .and_then(|export| export.into_func())
        .expect("the guest exports nested")
        .typed::<i32, ()>(&caller)?;
    let ended = match nested.call(&mut caller, mode) {
        Ok(()) => SUCCEED,
        Err(error) => match how_it_ended(&error) {
            Some(SPIN_UNTIL_STOPPED) if !caller.data().swallow_stop => return Err(error),
            Some(ended) => ended,
            None => return Err(error),
        },
    };
    caller.data_mut().ended.push(ended);
    Ok(ended)
}

struct Guest {
    store: Store<State>,
    instance: Instance,
}

impl Guest {
    fn new(engine: &Engine) -> Guest {
        let module = Module::new(engine, wat::parse_str(GUEST).expect("wat")).expect("loads");
        let mut linker: Linker<State> = Linker::new(engine);
        linker.func_wrap("host", "try", call_nested).expect("links");
        linker
            .func_wrap("host", "fail", || -> wasmtime::Result<()> {
                Err(wasmtime::Error::msg("boom"))
            })
            .expect("links");
        linker
            .func_wrap("host", "press_stop", |caller: Caller<'_, State>| {
                caller.data().stop.store(true, Ordering::SeqCst);
                caller.engine().increment_epoch();
            })
            .expect("links");
        let mut store = Store::new(engine, State::default());
        let stop = Arc::clone(&store.data().stop);
        store.epoch_deadline_callback(move |_| {
            if stop.load(Ordering::SeqCst) {
                Err(Trap::Interrupt.into())
            } else {
                Ok(UpdateDeadline::Continue(1))
            }
        });
        store.set_epoch_deadline(1);
        let instance = linker
            .instantiate(&mut store, &module)
            .expect("instantiates");
        Guest { store, instance }
    }

    fn call<P: wasmtime::WasmParams, R: WasmResults>(
        &mut self,
        export: &str,
        params: P,
    ) -> wasmtime::Result<R> {
        self.instance
            .get_typed_func::<P, R>(&mut self.store, export)
            .expect("the export")
            .call(&mut self.store, params)
    }

    fn depth(&mut self) -> i32 {
        self.instance
            .get_global(&mut self.store, "depth")
            .expect("the global")
            .get(&mut self.store)
            .unwrap_i32()
    }

    fn top_level_overflow_depth(&mut self) -> i32 {
        let error = self
            .call::<i32, i32>("recurse", 0)
            .expect_err("recursion has no end");
        assert_eq!(how_it_ended(&error), Some(STACK_OVERFLOW), "{error:#}");
        self.depth()
    }
}

fn outer_carries_on(engine: Engine, mode: i32, times: i32) {
    let mut guest = Guest::new(&engine);
    let (failed, last, memory, global, kept): Outer =
        guest.call("outer", (mode, times)).expect("the outer call");
    assert_eq!(failed, times);
    assert_eq!(last, SUCCEED);
    assert_eq!((memory, global), (times + 1, times + 1));
    assert_eq!(kept, KEPT);
    let mut expected = vec![mode; times as usize];
    expected.push(SUCCEED);
    assert_eq!(guest.store.data().ended, expected);

    let again: Outer = guest.call("outer", (mode, 1)).expect("a later call");
    assert_eq!(again, (1, SUCCEED, times + 3, times + 3, KEPT));
}

fn overflows_leave_the_whole_stack(engine: Engine) {
    let mut guest = Guest::new(&engine);
    let before = guest.top_level_overflow_depth();
    let _: Outer = guest
        .call("outer", (STACK_OVERFLOW, 1000))
        .expect("the outer call");
    assert_eq!(guest.top_level_overflow_depth(), before);
}

fn nested_call_gets_only_the_stack_the_outer_left(engine: Engine) {
    let mut guest = Guest::new(&engine);
    let mut nested_depth = |frames: i32| {
        let ended: i32 = guest
            .call("descend", (frames, STACK_OVERFLOW))
            .expect("the outer call");
        assert_eq!(ended, STACK_OVERFLOW);
        guest.depth()
    };
    let (shallow, deep) = (nested_depth(0), nested_depth(1000));
    assert!(deep < shallow, "deep {deep}, shallow {shallow}");
}

fn stop_ends_the_outer_call(engine: Engine) {
    let mut guest = Guest::new(&engine);
    let error = guest
        .call::<(i32, i32), Outer>("outer", (SPIN_UNTIL_STOPPED, 1000))
        .expect_err("stopped");
    assert_eq!(error.downcast_ref(), Some(&Trap::Interrupt), "{error:#}");
    assert!(guest.store.data().ended.is_empty());

    let error = guest
        .call::<i32, i32>("try_once", SUCCEED)
        .expect_err("the request still stands");
    assert_eq!(error.downcast_ref(), Some(&Trap::Interrupt), "{error:#}");
}

/// A host that catches the interrupt is stopped only if the guest reaches another loop
/// back-edge or function entry, so a host has to pass it on.
fn swallowed_stop_waits_for_the_next_check(engine: Engine) {
    let mut looping = Guest::new(&engine);
    looping.store.data_mut().swallow_stop = true;
    let error = looping
        .call::<(i32, i32), Outer>("outer", (SPIN_UNTIL_STOPPED, 1000))
        .expect_err("stopped at the loop");
    assert_eq!(error.downcast_ref(), Some(&Trap::Interrupt), "{error:#}");
    assert_eq!(looping.store.data().ended, [SPIN_UNTIL_STOPPED]);

    let mut returning = Guest::new(&engine);
    returning.store.data_mut().swallow_stop = true;
    let ended: i32 = returning
        .call("try_once", SPIN_UNTIL_STOPPED)
        .expect("nothing left to check the epoch");
    assert_eq!(ended, SPIN_UNTIL_STOPPED);
}

macro_rules! on {
    ($backend:ident, $engine:ident) => {
        mod $backend {
            use super::*;

            #[test]
            fn a_host_error_is_caught() {
                outer_carries_on($engine(), HOST_ERROR, 1);
            }

            #[test]
            fn unreachable_is_caught() {
                outer_carries_on($engine(), UNREACHABLE, 1);
            }

            #[test]
            fn a_stack_overflow_is_caught() {
                outer_carries_on($engine(), STACK_OVERFLOW, 1);
            }

            #[test]
            fn a_thousand_host_errors() {
                outer_carries_on($engine(), HOST_ERROR, 1000);
            }

            #[test]
            fn a_thousand_unreachables() {
                outer_carries_on($engine(), UNREACHABLE, 1000);
            }

            #[test]
            fn a_thousand_stack_overflows() {
                outer_carries_on($engine(), STACK_OVERFLOW, 1000);
            }

            #[test]
            fn the_stack_limit_survives_overflows() {
                overflows_leave_the_whole_stack($engine());
            }

            #[test]
            fn a_nested_call_shares_the_stack_limit() {
                nested_call_gets_only_the_stack_the_outer_left($engine());
            }

            #[test]
            fn a_stop_ends_the_outer_call() {
                stop_ends_the_outer_call($engine());
            }

            #[test]
            fn a_swallowed_stop_waits_for_the_next_check() {
                swallowed_stop_waits_for_the_next_check($engine());
            }
        }
    };
}

on!(on_cranelift, cranelift);
on!(on_pulley, pulley_engine);
