//! The constraints a type variable can carry live in `goat_unify`; this module adds the
//! plain-language message for a violation.

use crate::ty::{Names, Ty, show};
pub use goat_unify::types::kinds::*;

pub trait ViolationMessage {
    /// The plain-language message for a type that failed `kind`. `whole` is the
    /// type the constraint was applied to; `op` is the operator that applied
    /// it, when the failure is found at the operator rather than later.
    fn message(&self, whole: &Ty, names: &Names, op: Option<&str>) -> String;
}

impl ViolationMessage for Violation {
    fn message(&self, whole: &Ty, names: &Names, op: Option<&str>) -> String {
        if self.offender == Offender::Both {
            return "this would have to be both a number and a string or list".into();
        }
        let whole_text = show(whole, names);
        match self.kind {
            Kind::Eq => {
                let with = op.map_or_else(String::new, |op| format!(" with `{op}`"));
                if matches!(whole, Ty::Func(..)) {
                    format!("can't compare functions{with}")
                } else {
                    format!("can't compare `{whole_text}`{with}: it has a function inside")
                }
            }
            Kind::Numeric | Kind::Quot => {
                let op = op.map_or_else(|| "arithmetic".to_string(), |op| format!("`{op}`"));
                format!("{op} needs numbers or records of numbers, but this is `{whole_text}`")
            }
            Kind::Ordered | Kind::Literal => match op {
                Some("/") => {
                    format!("`/` needs numbers or records of numbers, but this is `{whole_text}`")
                }
                _ => format!("type mismatch: expected `Number`, found `{whole_text}`"),
            },
            Kind::Appendable => {
                format!("`join` needs strings or lists, but this is `{whole_text}`")
            }
        }
    }
}
