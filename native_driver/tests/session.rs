use goat::{HostValue, Profile};
use goat_mir::frame;
use goat_native::session::{GoatEvent, GoatProgram, Output, Session};
use goat_native_driver::interactive::subscriptions;
use goat_native_driver::{Library, clang_available};
use std::ffi::{CString, c_void};
use std::sync::mpsc;
use std::sync::{Arc, Mutex};
use std::time::Duration;

const BOUNCE: &str = include_str!("../../examples/canvas/bounce.goat");
const BACKGROUND: &str = include_str!("../../examples/canvas/background.goat");
const CATCH: &str = include_str!("../../examples/canvas/catch.goat");

/// A program that traps on the first frame event.
const TRAPS: &str = r#"
init = {n: 0}
update = program(model, event) do
  match event do
    Frame(dt) then {n: 5 // 0}
    else model
  done
done
draw = program(model) do [Dot({x: 10, y: 10, r: 5, fill: "red"})] done
"#;

/// A program whose `update` never returns once a key is pressed.
const SPINS: &str = r#"
init = {n: 0}
spin = program(n, model) do if n < 0 then model else spin(n + 1, model) done done
update = program(model, event) do
  match event do
    KeyPress(key) then spin(0, model)
    else model
  done
done
draw = program(model) do [Dot({x: 10, y: 10, r: 5, fill: "red"})] done
"#;

enum Seen {
    Frame(Vec<u8>),
    Stopped(String),
}

struct Channel(Mutex<mpsc::Sender<Seen>>);

impl Output for Channel {
    fn frame(&self, bytes: &[u8]) {
        let _ = self.0.lock().unwrap().send(Seen::Frame(bytes.to_vec()));
    }

    fn stopped(&self, message: &str) {
        let _ = self
            .0
            .lock()
            .unwrap()
            .send(Seen::Stopped(message.to_string()));
    }
}

/// The program's exports as a window host's entry code passes them. The library
/// and the tables stay loaded for the rest of the process, since a stopped
/// worker never returns from them.
fn program_of(source: &str) -> GoatProgram {
    let ll = goat::compile(
        source,
        goat::Target::Llvm(Profile::Desktop),
        &goat::HostInterface::of(goat::HostKind::Canvas),
    )
    .map(goat::Compiled::into_text)
    .unwrap_or_else(|e| panic!("{source}\n{e:?}"));
    let library: &'static Library = Box::leak(Box::new(Library::build(&ll).unwrap()));
    let events: Vec<GoatEvent> = subscriptions(library)
        .into_iter()
        .map(|label| GoatEvent {
            // SAFETY: the emitter exports each event constructor as a function
            // pointer, and the library is leaked so it outlives the program.
            constructor: unsafe { library.symbol::<*const c_void>(&format!("goat_event_{label}")) }
                .unwrap(),
            label: CString::new(label).unwrap().into_raw(),
        })
        .collect();
    let events = Box::leak(events.into_boxed_slice());
    // SAFETY: the emitter defines these exports with the field types of
    // `GoatProgram`, and the library is leaked so it outlives the program.
    GoatProgram {
        attach: unsafe { library.symbol("goat_attach") }.unwrap(),
        setup: unsafe { library.symbol("goat_setup") }.unwrap(),
        update: unsafe { library.symbol("goat_update") }.unwrap(),
        draw: unsafe { library.symbol("goat_draw") }.unwrap(),
        alloc: unsafe { library.symbol("goat_alloc") }.unwrap(),
        task_main: unsafe { library.symbol("goat_task_main") }.ok(),
        events: events.as_ptr(),
        event_count: events.len() as u64,
    }
}

fn start(source: &str) -> (Session, mpsc::Receiver<Seen>) {
    let (sender, seen) = mpsc::channel();
    let output = Arc::new(Channel(Mutex::new(sender)));
    let session = Session::start(program_of(source), source.to_string(), output).unwrap();
    (session, seen)
}

fn next(seen: &mpsc::Receiver<Seen>) -> Seen {
    seen.recv_timeout(Duration::from_secs(20))
        .expect("the session says something")
}

type Picture = Vec<(String, Vec<HostValue>)>;

fn next_picture(seen: &mpsc::Receiver<Seen>) -> Picture {
    match next(seen) {
        Seen::Frame(bytes) => {
            let mut calls = Vec::new();
            frame::replay(&bytes, |name, args| {
                calls.push((name.to_string(), args.to_vec()));
                Ok(())
            })
            .unwrap();
            calls
        }
        Seen::Stopped(message) => panic!("the program stopped: {message}"),
    }
}

/// The first argument of the first call named `name` in a picture.
fn x_of(picture: &Picture, name: &str) -> f64 {
    let (_, args) = picture.iter().find(|(n, _)| n == name).expect(name);
    match args[0] {
        HostValue::Number(x) => x,
        ref other => panic!("not a number: {other:?}"),
    }
}

macro_rules! need_clang {
    () => {
        if !clang_available() {
            eprintln!("skipping: clang is not available");
            return;
        }
    };
}

#[test]
fn frame_events_animate_the_picture() {
    need_clang!();
    let (_session, seen) = start(BOUNCE);
    let first = x_of(&next_picture(&seen), "circle");
    assert_eq!(first, 40.0);
    let mut later = first;
    for _ in 0..10 {
        later = x_of(&next_picture(&seen), "circle");
    }
    assert!(later > first, "the ball moved right: {first} to {later}");
}

#[test]
fn a_key_reaches_update_through_the_event_constructor() {
    need_clang!();
    let (session, seen) = start(CATCH);
    assert_eq!(x_of(&next_picture(&seen), "rect"), 160.0);
    session.key(true, "ArrowLeft");
    let moved = (0..50)
        .map(|_| x_of(&next_picture(&seen), "rect"))
        .find(|x| *x != 160.0);
    assert_eq!(moved, Some(140.0));
}

#[test]
fn a_trap_is_reported_with_the_message_and_the_site() {
    need_clang!();
    let (_session, seen) = start(TRAPS);
    loop {
        match next(&seen) {
            Seen::Frame(_) => {}
            Seen::Stopped(message) => {
                assert!(message.contains("division by zero"), "{message}");
                assert!(message.contains("5 // 0"), "{message}");
                break;
            }
        }
    }
}

#[test]
fn closing_a_session_returns_while_the_program_spins() {
    need_clang!();
    let (session, seen) = start(SPINS);
    next_picture(&seen);
    session.key(true, "a");
    // Longer than any frame takes: the program is left to run, and says nothing.
    while seen.recv_timeout(Duration::from_millis(1500)).is_ok() {}
    let (done, closed) = mpsc::channel();
    std::thread::spawn(move || {
        drop(session);
        done.send(()).unwrap();
    });
    closed
        .recv_timeout(Duration::from_secs(20))
        .expect("the session closes although the program is still spinning");
}

/// A program whose task waits for a message the root sends from a key press, and whose frames poll
/// the task for its answer. It can only run with the task on a thread of its own.
const WAITS_FOR_A_KEY: &str = r#"
start = program(inbox) do
  {inbox: inbox, job: spawn(program() do inbox.receive() * 2 done), answer: None}
done
init = start(channel())
update = program(model, event) do
  match event do
    KeyPress(key) then
      model.inbox.send(21);
      model
    Frame(dt) then {
      inbox: model.inbox,
      job: model.job,
      answer: model.job.try_receive()
    }
    else model
  done
done
draw = program(model) do
  match model.answer do
    Some(n) then [Dot({x: unwrap(n), y: 10, r: 5, fill: "red"})]
    None then [Dot({x: 10, y: 10, r: 5, fill: "red"})]
  done
done
"#;

/// A program that spawns a task nobody holds, which traps.
const TASK_TRAPS: &str = r#"
start = program() do
  spawn(program() do trap("boom") done);
  {ticks: 0}
done
init = start()
update = program(model, event) do
  match event do
    Frame(dt) then {ticks: model.ticks + 1}
    else model
  done
done
draw = program(model) do [Dot({x: 10, y: 10, r: 5, fill: "red"})] done
"#;

#[test]
fn a_background_job_is_polled_across_frames_on_a_thread() {
    need_clang!();
    let (_session, seen) = start(BACKGROUND);
    // The handle lives in the model, so the task outlives every update until one finds its answer.
    loop {
        let picture = next_picture(&seen);
        if picture.iter().any(|(name, _)| name == "rect") {
            break;
        }
    }
}

#[test]
fn a_task_waits_on_a_thread_for_a_message_a_later_event_sends() {
    need_clang!();
    let (session, seen) = start(WAITS_FOR_A_KEY);
    assert_eq!(x_of(&next_picture(&seen), "circle"), 10.0);
    session.key(true, "a");
    let answered = (0..200)
        .map(|_| x_of(&next_picture(&seen), "circle"))
        .find(|x| *x != 10.0);
    assert_eq!(answered, Some(42.0));
}

#[test]
fn a_task_nobody_holds_that_traps_stops_the_session() {
    need_clang!();
    let (_session, seen) = start(TASK_TRAPS);
    // Frames come every 16 ms, so the trap has to arrive within a few hundred of them.
    for _ in 0..500 {
        if let Seen::Stopped(message) = next(&seen) {
            assert!(message.contains("boom"), "{message}");
            return;
        }
    }
    panic!("500 frames went by and the session never reported the unheld task's trap");
}
