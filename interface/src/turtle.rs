//! The turtle host's vocabulary and `foreign` declarations: what the CLI and
//! the web player implement, and what a program is checked against when no
//! other host is named.

use goat_abi::{Boundary, Host, HostValue, check_color, number::format_number};
use goat_checker::Vocab;
use goat_checker::ty::{Group, Row, Ty};
use goat_checker::vocab::{Decode, EventTag, SceneCalls, ShapeTag, payload_list};
use goat_parser::cst::{Declaration, Goat, Node};
use goat_parser::rule::Rule;
use std::sync::OnceLock;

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

/// The module the turtle's `foreign` declarations name.
const MODULE: &str = "turtle";

/// A bound on a runaway program's memory, not on any honest drawing.
pub const MAX_COMMANDS: usize = 1_000_000;

/// One recorded turtle call. A turn is in degrees; the picture's y axis points
/// down, as in SVG.
#[derive(Debug, Clone, PartialEq)]
pub enum Command {
    Forward(f64),
    Back(f64),
    Left(f64),
    Right(f64),
    PenUp,
    PenDown,
    Color(String),
}

/// A run of pen-down moves in one color: the points the pen passed through.
#[derive(Debug, Clone, PartialEq)]
pub struct Stroke {
    pub color: String,
    pub points: Vec<(f64, f64)>,
}

/// The turtle every Rust host shares: it records the program's calls, and
/// [`TurtleHost::strokes`] replays them into the pen's trail, a pure function
/// of the log, so two runs that make the same calls draw the same picture. The
/// turtle starts at the origin facing up, pen down, drawing black.
#[derive(Debug, Default, PartialEq)]
pub struct TurtleHost {
    pub commands: Vec<Command>,
}

impl Host for TurtleHost {
    fn signature(&self, module: &str, name: &str) -> Option<(Vec<Boundary>, Boundary)> {
        if module != MODULE {
            return None;
        }
        signatures()
            .iter()
            .find(|(declared, _, _)| declared == name)
            .map(|(_, params, ret)| (params.clone(), ret.clone()))
    }

    fn call(&mut self, _: &str, name: &str, args: &[HostValue]) -> Result<HostValue, String> {
        if self.commands.len() >= MAX_COMMANDS {
            return Err(format!("the turtle drew more than {MAX_COMMANDS} commands"));
        }
        let command = match (name, args) {
            ("forward", [HostValue::Number(x)]) => Command::Forward(finite(name, *x)?),
            ("back", [HostValue::Number(x)]) => Command::Back(finite(name, *x)?),
            ("left", [HostValue::Number(x)]) => Command::Left(finite(name, *x)?),
            ("right", [HostValue::Number(x)]) => Command::Right(finite(name, *x)?),
            ("pen-up", []) => Command::PenUp,
            ("pen-down", []) => Command::PenDown,
            ("color", [HostValue::Str(text)]) => {
                check_color(text)?;
                Command::Color(text.clone())
            }
            _ => return Err(format!("bad call to turtle.{name}")),
        };
        self.commands.push(command);
        Ok(HostValue::Unit)
    }
}

fn finite(name: &str, x: f64) -> Result<f64, String> {
    if x.is_finite() {
        Ok(x)
    } else {
        Err(format!(
            "{name} needs a real number, not {}",
            format_number(x)
        ))
    }
}

impl TurtleHost {
    /// The pen's trail: a run of pen-down moves in one color is one stroke.
    pub fn strokes(&self) -> Vec<Stroke> {
        let (mut x, mut y, mut heading) = (0.0_f64, 0.0_f64, 0.0_f64);
        let (mut pen_down, mut color, mut open) = (true, "black", false);
        let mut strokes: Vec<Stroke> = Vec::new();
        for command in &self.commands {
            match command {
                Command::Forward(d) | Command::Back(d) => {
                    let distance = if matches!(command, Command::Back(_)) {
                        -d
                    } else {
                        *d
                    };
                    let angle = heading.to_radians();
                    let (to_x, to_y) = (x + distance * angle.sin(), y - distance * angle.cos());
                    if pen_down {
                        if !open {
                            strokes.push(Stroke {
                                color: color.to_string(),
                                points: vec![(x, y)],
                            });
                            open = true;
                        }
                        strokes
                            .last_mut()
                            .expect("an open stroke")
                            .points
                            .push((to_x, to_y));
                    }
                    (x, y) = (to_x, to_y);
                }
                Command::Left(degrees) => heading = (heading - degrees).rem_euclid(360.0),
                Command::Right(degrees) => heading = (heading + degrees).rem_euclid(360.0),
                Command::PenUp => (pen_down, open) = (false, false),
                Command::PenDown => pen_down = true,
                Command::Color(name) => (color, open) = (name, false),
            }
        }
        strokes
    }
}

type Signature = (String, Vec<Boundary>, Boundary);

/// The turtle's functions as [`DECLARATIONS`] declares them: the host-side name
/// each `foreign` names, with its parameter and result types.
fn signatures() -> &'static [Signature] {
    static SIGNATURES: OnceLock<Vec<Signature>> = OnceLock::new();
    SIGNATURES.get_or_init(|| {
        let cst = goat_parser::interp::parse(DECLARATIONS).expect("the turtle declarations parse");
        let body = Goat::cast(cst.root())
            .and_then(|goat| goat.body())
            .expect("the turtle declarations are a block");
        body.declarations().filter_map(declared).collect()
    })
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
    let boundary =
        |node: Node<'_>| Boundary::named(node.text()).expect("the turtle crosses only plain types");
    Some((quoted(name), types.map(boundary).collect(), boundary(ret)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use Boundary::{Number, Str, Unit};

    fn call(host: &mut TurtleHost, name: &str, args: &[HostValue]) -> Result<HostValue, String> {
        host.call(MODULE, name, args)
    }

    #[test]
    fn bad_arguments_are_refused() {
        let mut host = TurtleHost::default();
        assert!(call(&mut host, "forward", &[HostValue::Number(f64::NAN)]).is_err());
        assert!(call(&mut host, "left", &[HostValue::Number(f64::INFINITY)]).is_err());
        for bad in ["", "re d", "\"/><script>", &"x".repeat(33)] {
            let arg = [HostValue::Str(bad.into())];
            assert!(call(&mut host, "color", &arg).is_err(), "{bad:?}");
        }
        assert!(call(&mut host, "sideways", &[]).is_err());
        assert!(host.commands.is_empty());
    }

    #[test]
    fn a_runaway_program_is_stopped() {
        let mut host = TurtleHost {
            commands: vec![Command::PenUp; MAX_COMMANDS],
        };
        assert!(call(&mut host, "pen-up", &[]).is_err());
    }

    #[test]
    fn only_the_turtle_commands_are_provided() {
        let host = TurtleHost::default();
        assert_eq!(host.signature("turtle", "color"), Some((vec![Str], Unit)));
        assert_eq!(host.signature("turtle", "pen-up"), Some((vec![], Unit)));
        assert_eq!(host.signature("turtle", "jump"), None);
        assert_eq!(host.signature("other", "forward"), None);
    }

    #[test]
    fn the_signatures_are_read_from_the_declarations() {
        let host = TurtleHost::default();
        let declared: Vec<_> = DECLARATIONS
            .lines()
            .filter(|line| line.contains("= foreign"))
            .collect();
        assert_eq!(signatures().len(), declared.len());
        assert_eq!(
            host.signature("turtle", "forward"),
            Some((vec![Number], Unit))
        );
    }

    #[test]
    fn every_declared_function_is_one_the_turtle_answers() {
        let mut host = TurtleHost::default();
        for (name, params, _) in signatures() {
            let args: Vec<_> = params
                .iter()
                .map(|param| match param {
                    Number => HostValue::Number(1.0),
                    Str => HostValue::Str("red".into()),
                    other => panic!("the turtle takes no {other:?}"),
                })
                .collect();
            assert_eq!(call(&mut host, name, &args), Ok(HostValue::Unit), "{name}");
        }
        assert_eq!(host.commands.len(), signatures().len());
    }
}
