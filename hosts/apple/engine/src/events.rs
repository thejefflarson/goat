//! What the host tells an interactive program. The turtle and the canvas name
//! their events differently but build them the same way, so one event type
//! carries the vocabulary's tag.

use goat::hosts::detect::DetectedHost;
use goat::{EventValue, Payload};

/// The names of the events the host can send, in one vocabulary.
#[derive(Clone, Copy)]
pub struct Tags {
    tick: &'static str,
    key_down: &'static str,
    key_up: &'static str,
    pointer_move: &'static str,
    pointer_down: &'static str,
    pointer_up: &'static str,
}

const TURTLE: Tags = Tags {
    tick: "Tick",
    key_down: "KeyDown",
    key_up: "KeyUp",
    pointer_move: "PointerMove",
    pointer_down: "PointerDown",
    pointer_up: "PointerUp",
};

const CANVAS: Tags = Tags {
    tick: "Frame",
    key_down: "KeyPress",
    key_up: "KeyRelease",
    pointer_move: "MouseMove",
    pointer_down: "MousePress",
    pointer_up: "MouseRelease",
};

impl Tags {
    pub fn of(host: DetectedHost) -> Tags {
        match host {
            DetectedHost::Turtle => TURTLE,
            DetectedHost::Canvas => CANVAS,
        }
    }

    pub fn tick(self, milliseconds: f64) -> EventValue {
        EventValue::new(self.tick, Payload::Float(milliseconds))
    }

    pub fn key(self, key: &str, down: bool) -> EventValue {
        let tag = if down { self.key_down } else { self.key_up };
        EventValue::new(tag, Payload::Text(key.to_string()))
    }

    pub fn pointer(self, kind: Pointer, x: f64, y: f64) -> EventValue {
        let tag = match kind {
            Pointer::Move => self.pointer_move,
            Pointer::Down => self.pointer_down,
            Pointer::Up => self.pointer_up,
        };
        EventValue::new(tag, Payload::Point(x, y))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pointer {
    Move,
    Down,
    Up,
}
