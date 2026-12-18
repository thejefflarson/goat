//! The turtle host's vocabulary and `foreign` declarations: what the CLI and
//! the web player implement, and what a program is checked against when no
//! other host is named.

use goat_checker::Vocab;
use goat_checker::ty::{Group, Row, Ty};
use goat_checker::vocab::{Decode, EventTag, SceneCalls, ShapeTag, payload_list};

/// The `foreign` declarations of the turtle host.
pub const DECLARATIONS: &str = include_str!("../../prelude/turtle.goat");

/// The turtle's `key_of`, which decodes a browser `KeyboardEvent.key` into a `Key`.
const KEYS: &str = include_str!("../../prelude/turtle_keys.goat");

/// The built-in definitions every program starts with under the turtle host.
pub const PRELUDE: &str = concat!(
    include_str!("../../prelude/prelude.goat"),
    "\n",
    include_str!("../../prelude/turtle.goat"),
    "\n",
    include_str!("../../prelude/turtle_keys.goat"),
);

fn float(label: &str) -> (&str, Ty) {
    (label, Ty::Float)
}

fn record<const N: usize>(fields: [(&str, Ty); N]) -> Ty {
    Ty::Record(Row::of(fields.map(|(label, ty)| (label.to_string(), ty))))
}

pub fn vocab() -> Vocab {
    let keys = Group {
        name: "Key".into(),
        tags: ["Up", "Down", "Left", "Right"]
            .map(|tag| (tag.to_string(), Ty::Unit))
            .into_iter()
            .chain([("Other".to_string(), Ty::Str)])
            .collect(),
        recursive: false,
        params: 0,
    };
    let key = keys.instantiate(0);
    let point = || record([float("x"), float("y")]);
    let event = |name: &str, payload: Ty, decode: Option<Decode>| EventTag {
        name: name.to_string(),
        payload,
        decode,
    };
    let key_decode = || {
        Some(Decode {
            wire: Ty::Str,
            function: "key_of".to_string(),
        })
    };
    let shape = |name: &str, payload: Ty, scene: SceneCalls| ShapeTag {
        name: name.to_string(),
        payload,
        scene,
    };
    Vocab {
        events: vec![
            event("Tick", Ty::Float, None),
            event("KeyDown", key.clone(), key_decode()),
            event("KeyUp", key, key_decode()),
            event("PointerMove", point(), None),
            event("PointerDown", point(), None),
            event("PointerUp", point(), None),
        ],
        shapes: vec![
            shape(
                "Polyline",
                record([("points", payload_list(point())), ("color", Ty::Str)]),
                SceneCalls::Stream {
                    begin: "polyline_begin".to_string(),
                    element: "vertex".to_string(),
                    end: "polyline_end".to_string(),
                },
            ),
            shape(
                "Line",
                record([
                    float("x1"),
                    float("y1"),
                    float("x2"),
                    float("y2"),
                    ("color", Ty::Str),
                ]),
                SceneCalls::Call("line".to_string()),
            ),
            shape(
                "Circle",
                record([float("x"), float("y"), float("r"), ("color", Ty::Str)]),
                SceneCalls::Call("circle".to_string()),
            ),
            shape(
                "Rect",
                record([
                    float("x"),
                    float("y"),
                    float("w"),
                    float("h"),
                    ("color", Ty::Str),
                ]),
                SceneCalls::Call("rect".to_string()),
            ),
            shape(
                "Text",
                record([
                    float("x"),
                    float("y"),
                    ("text", Ty::Str),
                    ("color", Ty::Str),
                ]),
                SceneCalls::Call("text".to_string()),
            ),
        ],
        keys,
        prelude: KEYS.to_string(),
    }
}
