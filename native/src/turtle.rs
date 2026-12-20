//! The headless turtle's picture: an SVG replayed from the command log of the
//! shared [`TurtleHost`]. The SVG is a pure function of the log, so two runs
//! that make the same calls draw byte-identical pictures.

pub use goat::hosts::turtle::{Command, Stroke, TurtleHost};
use std::fmt::Write;
use std::path::Path;

const MARGIN: f64 = 10.0;
const EMPTY_VIEW_BOX: &str = "-50 -50 100 100";

/// Reports what a finished run drew, as `goat run` does: with `out`, the
/// SVG is saved there; without it, a drawing earns a hint. False when the
/// process should exit non-zero.
pub fn finish(host: &TurtleHost, out: Option<&Path>) -> bool {
    match out {
        Some(_) if host.commands.is_empty() => {
            eprintln!("goat: the program used no turtle commands, so no SVG was written");
            false
        }
        Some(path) => match std::fs::write(path, to_svg(host)) {
            Ok(()) => {
                eprintln!("goat: wrote {}", path.display());
                true
            }
            Err(e) => {
                eprintln!("goat: cannot write {}: {e}", path.display());
                false
            }
        },
        None => {
            if !host.commands.is_empty() {
                eprintln!("goat: the turtle drew something; pass -o FILE.svg to save it");
            }
            true
        }
    }
}

pub fn to_svg(host: &TurtleHost) -> String {
    let strokes = host.strokes();
    let mut svg = format!(
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"{}\">\n\
         <g fill=\"none\" stroke-width=\"1\" stroke-linecap=\"round\" stroke-linejoin=\"round\">\n",
        view_box(&strokes)
    );
    for stroke in &strokes {
        let points: Vec<String> = stroke
            .points
            .iter()
            .map(|&(x, y)| format!("{},{}", number(x), number(y)))
            .collect();
        writeln!(
            svg,
            "<polyline stroke=\"{}\" points=\"{}\"/>",
            stroke.color,
            points.join(" ")
        )
        .expect("writing to a String");
    }
    svg.push_str("</g>\n</svg>\n");
    svg
}

fn view_box(strokes: &[Stroke]) -> String {
    let mut points = strokes.iter().flat_map(|s| s.points.iter());
    let Some(&(x, y)) = points.next() else {
        return EMPTY_VIEW_BOX.to_string();
    };
    let (mut min_x, mut max_x, mut min_y, mut max_y) = (x, x, y, y);
    for &(x, y) in points {
        (min_x, max_x) = (min_x.min(x), max_x.max(x));
        (min_y, max_y) = (min_y.min(y), max_y.max(y));
    }
    format!(
        "{} {} {} {}",
        number(min_x - MARGIN),
        number(min_y - MARGIN),
        number(max_x - min_x + 2.0 * MARGIN),
        number(max_y - min_y + 2.0 * MARGIN),
    )
}

/// Three decimals, trailing zeros dropped, and no `-0`: enough to be exact on
/// the right angles kids draw and steady across platforms' `sin` and `cos`.
fn number(x: f64) -> String {
    let fixed = format!("{x:.3}");
    let trimmed = fixed.trim_end_matches('0').trim_end_matches('.');
    if trimmed == "-0" { "0" } else { trimmed }.to_string()
}

#[cfg(test)]
mod tests {
    use super::*;
    use goat::{Host, HostValue};

    fn call(host: &mut TurtleHost, name: &str, args: &[HostValue]) -> Result<HostValue, String> {
        host.call("turtle", name, args)
    }

    fn n(x: f64) -> HostValue {
        HostValue::Number(x)
    }

    #[test]
    fn numbers_print_short_and_never_negative_zero() {
        assert_eq!(number(100.0), "100");
        assert_eq!(number(0.0), "0");
        assert_eq!(number(-0.0004), "0");
        assert_eq!(number(1.23456), "1.235");
        assert_eq!(number(-2.5), "-2.5");
    }

    #[test]
    fn a_right_angle_lands_exactly() {
        let mut host = TurtleHost::default();
        call(&mut host, "forward", &[n(10.0)]).unwrap();
        call(&mut host, "right", &[n(90.0)]).unwrap();
        call(&mut host, "forward", &[n(10.0)]).unwrap();
        assert!(to_svg(&host).contains("points=\"0,0 0,-10 10,-10\""));
    }

    #[test]
    fn a_pen_up_move_draws_nothing_and_color_starts_a_new_stroke() {
        let mut host = TurtleHost::default();
        call(&mut host, "pen-up", &[]).unwrap();
        call(&mut host, "forward", &[n(5.0)]).unwrap();
        call(&mut host, "pen-down", &[]).unwrap();
        call(&mut host, "color", &[HostValue::Str("red".into())]).unwrap();
        call(&mut host, "forward", &[n(5.0)]).unwrap();
        call(&mut host, "color", &[HostValue::Str("#00f".into())]).unwrap();
        call(&mut host, "back", &[n(5.0)]).unwrap();
        let svg = to_svg(&host);
        assert!(svg.contains("<polyline stroke=\"red\" points=\"0,-5 0,-10\"/>"));
        assert!(svg.contains("<polyline stroke=\"#00f\" points=\"0,-10 0,-5\"/>"));
        assert_eq!(svg.matches("<polyline").count(), 2);
    }

    #[test]
    fn an_empty_drawing_is_still_a_valid_svg() {
        let svg = to_svg(&TurtleHost::default());
        assert!(svg.contains(&format!("viewBox=\"{EMPTY_VIEW_BOX}\"")));
        assert!(!svg.contains("<polyline"));
    }
}
