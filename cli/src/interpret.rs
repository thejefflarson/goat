//! `goat run FILE --interpret`: the MIR reference interpreter as an engine, for programs that run once
//! and print. It answers no host calls, so a turtle command is a trap.

use goat::{HostInterface, HostKind, Profile};
use goat_mir::{Piece, Value};

/// Run `source` under the interpreter and return the lines it prints, then its final value.
pub fn run(source: &str, host: HostKind) -> Result<Vec<String>, String> {
    let host = HostInterface::of(host);
    let render = |errors: Vec<goat::GoatError>| {
        let rendered: Vec<String> = errors
            .iter()
            .map(|e| e.render(source, host.prelude()))
            .collect();
        rendered.join("\n")
    };
    let checked = host.check(source).map_err(render)?;
    if checked.interactive.is_some() {
        return Err(
            "--interpret runs a program once through: drop it to run an interactive program"
                .to_string(),
        );
    }
    let tasks = goat_mir::Tasks::Caught;
    let program = goat_mir::mono_with(&checked, Profile::Desktop, tasks).map_err(render)?;
    let outcome = goat_mir::run(&program).map_err(|e| format!("trap: {e:?}"))?;
    let mut lines: Vec<String> = outcome
        .printed
        .iter()
        .map(|line| line.iter().map(piece_text).collect())
        .collect();
    match outcome.value {
        Value::Int(n) => lines.push(n.to_string()),
        Value::Float(x) => lines.push(goat::format_number(x)),
        Value::Bool(b) => lines.push(goat::format_bool(b).to_string()),
        Value::Unit => {}
        Value::Ptr(_) => lines.extend(
            outcome
                .root_string
                .map(|bytes| String::from_utf8_lossy(&bytes).into_owned()),
        ),
    }
    Ok(lines)
}

fn piece_text(piece: &Piece) -> String {
    match piece {
        Piece::Number(x) => goat::format_number(*x),
        Piece::Int(n) => n.to_string(),
        Piece::Text(bytes) => String::from_utf8_lossy(bytes).into_owned(),
    }
}
