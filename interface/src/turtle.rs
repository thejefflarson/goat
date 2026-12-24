//! The turtle host's vocabulary and `foreign` declarations: what the CLI and
//! the web player implement, and what a program is checked against when no
//! other host is named.

use goat_checker::Vocab;
use goat_checker::ty::{Group, Row, Ty};
use goat_checker::vocab::{Decode, EventTag, RunOnce, SceneCalls, ShapeTag, payload_list};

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
        run_once: vec![RunOnce {
            module: goat_turtle::MODULE.to_string(),
            instead: "Line".to_string(),
        }],
    }
}

pub use goat_turtle::{Command, Stroke, TurtleHost};

#[cfg(test)]
mod tests {
    use super::*;
    use goat_abi::{Boundary, Host, HostValue};
    use goat_parser::cst::{Declaration, Goat, Node};
    use goat_parser::rule::Rule;
    use goat_turtle::{FUNCTIONS, MODULE};

    type Signature = (String, Vec<Boundary>, Boundary);

    /// The turtle's functions as [`DECLARATIONS`] declares them: the host-side
    /// name each `foreign` names, with its parameter and result types.
    fn declared_signatures() -> Vec<Signature> {
        let cst = goat_parser::interp::parse(DECLARATIONS).expect("the turtle declarations parse");
        let body = Goat::cast(cst.root())
            .and_then(|goat| goat.body())
            .expect("the turtle declarations are a block");
        body.declarations().filter_map(declared).collect()
    }

    fn declared(declaration: Declaration<'_>) -> Option<Signature> {
        let foreign = declaration
            .value()
            .filter(|v| v.is_rule(Rule::ForeignDecl))?;
        let mut parts = foreign.children().filter(|p| !p.is_rule(Rule::ForeignKw));
        let (module, name, signature) = (parts.next()?, parts.next()?, parts.next()?);
        let quoted = |node: Node<'_>| node.text().trim_matches('"').to_string();
        assert_eq!(
            quoted(module),
            MODULE,
            "the turtle declares only its own module"
        );
        let mut types = signature.children();
        let ret = types.next_back()?;
        let boundary = |node: Node<'_>| {
            Boundary::named(node.text()).expect("the turtle crosses only plain types")
        };
        Some((quoted(name), types.map(boundary).collect(), boundary(ret)))
    }

    /// goat_turtle hand-writes its signatures so the nested runtime build
    /// needs no parser; this keeps them in step with prelude/turtle.goat.
    #[test]
    fn the_turtle_answers_what_the_declarations_declare() {
        let host = TurtleHost::default();
        let answered: Vec<_> = FUNCTIONS
            .iter()
            .map(|name| (name.to_string(), host.signature(MODULE, name)))
            .collect();
        let declared: Vec<_> = declared_signatures()
            .into_iter()
            .map(|(name, params, ret)| (name, Some((params, ret))))
            .collect();
        assert_eq!(
            answered, declared,
            "goat_turtle's FUNCTIONS and signature_of (left) differ from prelude/turtle.goat's foreign declarations (right)"
        );
    }

    #[test]
    fn every_declared_function_is_one_the_turtle_answers() {
        let mut host = TurtleHost::default();
        for (name, params, _) in declared_signatures() {
            let args: Vec<_> = params
                .iter()
                .map(|param| match param {
                    Boundary::Number => HostValue::Number(1.0),
                    Boundary::Str => HostValue::Str("red".into()),
                    other => panic!("the turtle takes no {other:?}"),
                })
                .collect();
            assert_eq!(
                host.call(MODULE, &name, &args),
                Ok(HostValue::Unit),
                "{name}"
            );
        }
        assert_eq!(host.commands.len(), FUNCTIONS.len());
    }
}
