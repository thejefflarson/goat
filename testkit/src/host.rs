//! A host for MIR tests that records every call it gets.

use goat_checker::hir::Boundary;
use goat_mir::*;

/// A host that records every call it gets, in order, and answers `Unit` to
/// `forward` and `say`, twice its argument to `double`, and a fresh
/// `"<arg>!"` to `shout`.
#[derive(Default)]
pub struct Recorder {
    pub calls: Vec<(String, Vec<HostValue>)>,
}

impl Host for Recorder {
    fn signature(&self, _: &str, _: &str) -> Option<(Vec<Boundary>, Boundary)> {
        None
    }

    fn call(&mut self, _: &str, name: &str, args: &[HostValue]) -> Result<HostValue, String> {
        self.calls.push((name.to_string(), args.to_vec()));
        match (name, args) {
            ("forward" | "say", _) => Ok(HostValue::Unit),
            ("double", [HostValue::Number(x)]) => Ok(HostValue::Number(x * 2.0)),
            ("shout", [HostValue::Str(s)]) => Ok(HostValue::Str(format!("{s}!"))),
            ("greet", []) => Ok(HostValue::Str("hi".into())),
            _ => Err(format!("unexpected call to {name}")),
        }
    }
}
