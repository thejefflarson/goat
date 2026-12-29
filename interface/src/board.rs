//! A microcontroller's vocabulary (ADR 0052): the events its interrupt queue
//! sends `update`. A board draws nothing, so `draw` returns an empty list.

use goat_checker::Vocab;
use goat_checker::ty::Ty;
use goat_checker::vocab::EventTag;

pub fn vocab() -> Vocab {
    let event = |name: &str, payload: Ty| EventTag {
        name: name.to_string(),
        payload,
        decode: None,
    };
    Vocab {
        events: vec![
            event("Tick", Ty::Float),
            event("ButtonPressed", Ty::Int),
            event("Missed", Ty::Int),
        ],
        ..Vocab::empty()
    }
}
