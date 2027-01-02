//! The glue an interactive host calls is derived from its vocabulary's payload
//! types (ADR 0020): a second host's constructors and scene calls come out of
//! its `Vocab`, with no backend code written for its tags.

use goat_checker::Vocab;
use goat_checker::ty::{Group, Row, Ty};
use goat_checker::vocab::{Decode, EventTag, SceneCalls, ShapeTag, payload_list};
use goat_mir::frame::Wire;
use goat_mir::*;
use goat_testkit::turtle::check_with_vocab;

fn record<const N: usize>(fields: [(&str, Ty); N]) -> Ty {
    Ty::Record(Row::of(
        fields
            .into_iter()
            .map(|(label, field)| (label.to_string(), field)),
    ))
}

fn toy() -> Vocab {
    let pad = Group {
        name: "Pad".into(),
        tags: vec![("A".into(), Ty::Unit), ("B".into(), Ty::Unit)],
        recursive: false,
        params: 0,
    };
    let event = |name: &str, payload, decode| EventTag {
        name: name.into(),
        payload,
        decode,
    };
    Vocab {
        events: vec![
            event("Press", Ty::Unit, None),
            event("Tilt", Ty::Float, None),
            event(
                "Button",
                pad.instantiate(0),
                Some(Decode {
                    wire: Ty::Int,
                    function: "pad_of".into(),
                }),
            ),
            event(
                "Touch",
                record([
                    ("at", record([("x", Ty::Float), ("y", Ty::Float)])),
                    ("hard", Ty::Bool),
                ]),
                None,
            ),
        ],
        shapes: vec![
            ShapeTag {
                name: "Led".into(),
                payload: record([("pin", Ty::Int), ("on", Ty::Bool)]),
                scene: SceneCalls::Call("led".into()),
            },
            ShapeTag {
                name: "Strip".into(),
                payload: record([
                    ("color", Ty::Str),
                    (
                        "pixels",
                        payload_list(record([("r", Ty::Int), ("g", Ty::Int), ("b", Ty::Int)])),
                    ),
                ]),
                scene: SceneCalls::Stream {
                    begin: "strip_begin".into(),
                    element: "pixel".into(),
                    end: "strip_end".into(),
                },
            },
        ],
        keys: pad,
        prelude: "pad_of = program(n) do if n == 0 then A else B done done\n".into(),
        run_once: Vec::new(),
    }
}

const PROGRAM: &str = r#"
init = {n: 0}
update = program(model, event) do
  match event do
    Press then model
    Tilt(t) then {n: model.n + 1}
    Button(pad) then match pad do A then {n: 1} B then {n: 2} done
    Touch(t) then if t.hard then model else {n: 0} done
  done
done
draw = program(model) do
  [Led({pin: 3, on: true}), Strip({color: "red", pixels: [{r: 1, g: 2, b: 3}]})]
done
"#;

fn lower(vocab: &Vocab, source: &str) -> Program {
    let prelude = format!("tag List = Empty | Link(_, List)\n{}", vocab.prelude);
    let checked = check_with_vocab(&prelude, vocab, source).expect("checks");
    let program = mono(&checked).expect("lowers");
    assert_eq!(verify(&program), Ok(()));
    program
}

/// The scene calls the program's frames declare, with the types of their values.
fn declared(program: &Program) -> Vec<(String, Vec<Wire>)> {
    let mut header = None;
    for func in &program.funcs {
        func.body.for_each_node(&mut |e| {
            if let Expr::Frame(FrameOp::Put(items)) = e
                && let [FrameItem::Lit(data)] = items.as_slice()
            {
                header = Some(program.data[data.0 as usize].clone());
            }
        });
    }
    frame::declared(&header.expect("the program encodes frames")).expect("a header")
}

fn import(program: &Program, name: &str) -> Vec<Wire> {
    declared(program)
        .into_iter()
        .find(|(call, _)| call == name)
        .unwrap_or_else(|| panic!("{name} is not a call the frames declare"))
        .1
}

fn ctor_params(program: &Program, label: &str) -> Vec<MTy> {
    let events = &program.interactive.as_ref().unwrap().events;
    let ctor = events
        .iter()
        .find(|e| e.label == label)
        .expect("subscribed");
    program.funcs[ctor.func.0 as usize]
        .params
        .iter()
        .map(|(_, ty)| *ty)
        .collect()
}

#[test]
fn a_shape_streams_through_the_scene_imports_its_vocabulary_names() {
    let program = lower(&toy(), PROGRAM);
    assert_eq!(import(&program, "led"), [Wire::Int, Wire::Bool]);
    assert_eq!(import(&program, "strip_begin"), [Wire::Str]);
    assert_eq!(import(&program, "pixel"), [Wire::Int; 3]);
    assert_eq!(import(&program, "strip_end"), []);
    let turtle_calls = [
        "line",
        "polyline_begin",
        "vertex",
        "polyline_end",
        "circle",
        "rect",
        "text",
    ];
    assert!(
        declared(&program)
            .iter()
            .all(|(name, _)| !turtle_calls.contains(&name.as_str()))
    );
}

#[test]
fn an_event_constructor_takes_the_leaves_of_what_the_host_sends() {
    let program = lower(&toy(), PROGRAM);
    assert_eq!(ctor_params(&program, "Press"), []);
    assert_eq!(ctor_params(&program, "Tilt"), [MTy::Float]);
    assert_eq!(ctor_params(&program, "Button"), [MTy::Int]);
    assert_eq!(
        ctor_params(&program, "Touch"),
        [MTy::Float, MTy::Float, MTy::Bool]
    );
}

#[test]
fn only_the_events_the_program_handles_get_a_constructor() {
    let source = PROGRAM
        .replace("    Press then model\n", "")
        .replace("Tilt(t) then {n: model.n + 1}\n", "");
    let program = lower(&toy(), &source);
    let mut labels: Vec<_> = program
        .interactive
        .as_ref()
        .unwrap()
        .events
        .iter()
        .map(|e| e.label.clone())
        .collect();
    labels.sort();
    assert_eq!(labels, ["Button", "Touch"]);
}

#[test]
fn the_order_a_host_lists_its_tags_in_changes_no_layout() {
    let forward = toy();
    let mut backward = toy();
    backward.events.reverse();
    backward.shapes.reverse();
    backward.keys.tags.reverse();
    assert_eq!(lower(&forward, PROGRAM), lower(&backward, PROGRAM));
}

const KEY_OF: &str = include_str!("../../prelude/turtle_keys.goat");

#[test]
fn a_decoder_nothing_uses_adds_no_tags_to_the_numbering() {
    let with = goat_testkit::turtle::vocab();
    let without = Vocab {
        prelude: String::new(),
        events: Vec::new(),
        ..goat_testkit::turtle::vocab()
    };
    let source = "tag Ring(_)\nRing(1)";
    assert_eq!(lower(&with, source), lower(&without, source));
}

#[test]
fn a_decoder_a_program_calls_brings_its_tags() {
    let source = "match key_of(\"ArrowUp\") do Up then 1 else 2 done";
    let checked = check_with_vocab(KEY_OF, &goat_testkit::turtle::vocab(), source).expect("checks");
    let program = mono(&checked).expect("lowers");
    assert_eq!(verify(&program), Ok(()));
    let out = run(&program).expect("runs");
    assert_eq!(out.value, Value::Int(1));
}

#[test]
fn the_turtle_streams_the_scene_calls_it_always_has() {
    let turtle = goat_testkit::turtle::vocab();
    let source = "init = {n: 0}\n\
                  update = program(model, event) do match event do Tick(dt) then model done done\n\
                  draw = program(model) do [Line({x1: 0, y1: 0, x2: 1, y2: 1, color: \"red\"}), \
                  Polyline({points: [{x: 0, y: 0}], color: \"blue\"})] done\n";
    let program = lower(&turtle, source);
    let float = Wire::Float;
    let string = Wire::Str;
    assert_eq!(
        import(&program, "line"),
        [float, float, float, float, string]
    );
    assert_eq!(import(&program, "polyline_begin"), [string]);
    assert_eq!(import(&program, "vertex"), [float, float]);
    assert_eq!(import(&program, "polyline_end"), []);
}

#[test]
fn the_turtle_streams_circle_rect_and_text_as_single_scene_calls() {
    let source = "init = {n: 0}\n\
                  update = program(model, event) do match event do Tick(dt) then model done done\n\
                  draw = program(model) do [Circle({x: 0, y: 0, r: 1, color: \"red\"}), \
                  Rect({x: 0, y: 0, w: 1, h: 1, color: \"red\"}), \
                  Text({x: 0, y: 0, text: \"hi\", color: \"red\"})] done\n";
    let program = lower(&goat_testkit::turtle::vocab(), source);
    let float = Wire::Float;
    let string = Wire::Str;
    assert_eq!(import(&program, "circle"), [float, float, float, string]);
    assert_eq!(
        import(&program, "rect"),
        [float, float, float, float, string]
    );
    assert_eq!(import(&program, "text"), [float, float, string, string]);
}

#[test]
fn a_list_needs_the_prelude_that_declares_it() {
    let source = "init = {n: 0}\n\
                  update = program(m, e) do match e do Press then m done done\n\
                  draw = program(m) do [] done";
    let vocab = toy();
    let errors = check_with_vocab("", &vocab, source)
        .err()
        .expect("an error");
    assert!(
        errors[0]
            .message
            .contains("tag List = Empty | Link(_, List)"),
        "{errors:?}"
    );
    let program = lower(&vocab, source);
    assert!(program.interactive.is_some());
}
