//! A board's vocabulary (ADR 0052): `Tick`, `ButtonPressed` and `Missed` in,
//! and nothing drawn.

use goat_testkit::interface::{HostInterface, HostKind};

const COUNTER: &str = include_str!("../../examples/board/button_counter.goat");

fn errors(source: &str) -> Vec<(String, String)> {
    let Err(errors) = HostInterface::of(HostKind::Board).check(source) else {
        return Vec::new();
    };
    errors
        .into_iter()
        .map(|e| (source[e.span.start..e.span.end].to_string(), e.message))
        .collect()
}

fn program(arms: &str, picture: &str) -> String {
    format!(
        "init = {{n: 0}}\n\
         update = program(m, e) do match e do {arms} else m done done\n\
         draw = program(m) do {picture} done\n"
    )
}

#[test]
fn the_example_checks() {
    assert_eq!(errors(COUNTER), []);
}

#[test]
fn each_event_carries_its_number() {
    let arms = "Tick(dt) then {n: m.n + floor(dt)} \
                ButtonPressed(at) then {n: at} \
                Missed(lost) then {n: m.n + lost}";
    assert_eq!(errors(&program(arms, "[]")), []);
}

#[test]
fn an_event_no_board_sends_is_refused_where_it_is_named() {
    for tag in ["KeyDown", "Frame"] {
        let refused = errors(&program(&format!("{tag}(k) then m"), "[]"));
        assert!(
            refused.iter().any(|(at, _)| at.starts_with(tag)),
            "{tag}: {refused:?}"
        );
    }
}

#[test]
fn a_board_draws_nothing() {
    let refused = errors(&program("Tick(dt) then m", "[Line({x1: 0})]"));
    assert!(!refused.is_empty());
}

#[test]
fn a_program_may_not_declare_a_board_events_name() {
    let source = format!("tag Missed\n{}", program("Tick(dt) then m", "[]"));
    assert!(!errors(&source).is_empty());
}
