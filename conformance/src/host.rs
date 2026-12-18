//! A host with a handful of functions in module `test`, used by both the
//! interpreter and wasmtime so a program that calls them runs the same on each.
//! Every call is recorded in `log`, which is how a test sees the order and
//! count of calls whose result is `Unit`.

use goat::Boundary::{self, Bool, Foreign, Int, Number, Str, Unit};
use goat::{Host, HostValue};
use std::collections::BTreeSet;

#[derive(Default)]
pub struct TestHost {
    pub log: Vec<String>,
    /// The `test.token` handles handed out and not yet released.
    pub tokens: BTreeSet<i32>,
    next_token: i32,
}

impl Host for TestHost {
    fn signature(&self, module: &str, name: &str) -> Option<(Vec<Boundary>, Boundary)> {
        if module != "test" {
            return None;
        }
        Some(match name {
            "note" => (vec![Number], Unit),
            "double" => (vec![Number], Number),
            "count" => (vec![], Int),
            "bump" => (vec![Int], Int),
            "negate" => (vec![Bool], Bool),
            "say" => (vec![Str], Unit),
            "shout" => (vec![Str], Str),
            "greeting" => (vec![], Str),
            "nothing" => (vec![], Str),
            "mix" => (vec![Number, Bool, Str], Number),
            "afterunit" => (vec![Unit, Number, Str], Number),
            "open" => (vec![], Foreign("test.token".into())),
            "number" => (vec![Foreign("test.token".into())], Number),
            "token-drop" => (vec![Foreign("test.token".into())], Unit),
            _ => return None,
        })
    }

    fn call(&mut self, _: &str, name: &str, args: &[HostValue]) -> Result<HostValue, String> {
        use HostValue as V;
        let shown = |v: &V| match v {
            V::Number(x) => goat::format_number(*x),
            V::Int(n) => n.to_string(),
            V::Bool(b) => b.to_string(),
            V::Unit => "unit".into(),
            V::Str(s) => format!("{s:?}"),
            V::Foreign(n) => format!("handle {n}"),
        };
        let line: Vec<String> = args.iter().map(shown).collect();
        self.log.push(format!("{name}({})", line.join(", ")));
        Ok(match (name, args) {
            ("note", _) | ("say", _) => V::Unit,
            ("double", [V::Number(x)]) => V::Number(x * 2.0),
            ("count", []) => V::Int(7),
            ("bump", [V::Int(n)]) => V::Int(n + 1),
            ("negate", [V::Bool(b)]) => V::Bool(!b),
            ("open", []) => {
                self.next_token += 1;
                self.tokens.insert(self.next_token);
                V::Foreign(self.next_token)
            }
            ("number", [V::Foreign(n)]) => V::Number(f64::from(*n)),
            ("token-drop", [V::Foreign(n)]) => {
                if !self.tokens.remove(n) {
                    return Err(format!("token {n} released twice or never handed out"));
                }
                V::Unit
            }
            ("shout", [V::Str(s)]) => V::Str(format!("{}!", s.to_uppercase())),
            ("greeting", []) => V::Str("hello from the host".into()),
            ("nothing", []) => V::Str(String::new()),
            ("mix", [V::Number(x), V::Bool(b), V::Str(s)]) => {
                V::Number(x + f64::from(*b) + s.len() as f64)
            }
            ("afterunit", [V::Unit, V::Number(x), V::Str(s)]) => V::Number(x + s.len() as f64),
            _ => return Err(format!("bad call to test.{name}")),
        })
    }
}
