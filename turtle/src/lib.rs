//! The turtle host every Rust host shares: it records the program's calls, and
//! replays them into the pen's trail. It depends on the host contract and
//! nothing else, so a native binary links it without a compiler; the
//! `foreign` declarations it answers live in `prelude/turtle.goat`, and
//! `goat_interface` checks that [`FUNCTIONS`] and [`signature_of`] agree with
//! them.

use goat_abi::{Boundary, Host, HostValue, check_color, number::format_number};

/// The module the turtle's `foreign` declarations name.
pub const MODULE: &str = "turtle";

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
        signature_of(name)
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

/// The functions the turtle provides, in the order `prelude/turtle.goat`
/// declares them.
pub const FUNCTIONS: [&str; 7] = [
    "forward", "back", "left", "right", "pen-up", "pen-down", "color",
];

/// The type of the turtle function `name`.
pub fn signature_of(name: &str) -> Option<(Vec<Boundary>, Boundary)> {
    let (params, ret) = match name {
        "forward" | "back" | "left" | "right" => (vec![Boundary::Number], Boundary::Unit),
        "pen-up" | "pen-down" => (vec![], Boundary::Unit),
        "color" => (vec![Boundary::Str], Boundary::Unit),
        _ => return None,
    };
    Some((params, ret))
}

#[cfg(test)]
mod tests {
    use super::*;
    use Boundary::{Str, Unit};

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
}
