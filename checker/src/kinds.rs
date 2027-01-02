//! The constraints a type variable can carry live in `goat_unify`; this module adds the
//! plain-language message for a violation.

use crate::error::{ErrorKind, GoatError, mismatch_message};
use crate::hir::Span;
use crate::ty::{Names, Ty, show};
pub use goat_unify::types::kinds::*;

/// `/` is the only thing that refuses an `Int`, and `Int` and `Float` both read `Number`, so this
/// names neither.
pub const WHOLE_FOR_FRACTION: &str = "type mismatch: `/` needs a number that can have a fraction, \
    but this one also has to be a whole number. Multiply a whole number by `1.0` before you divide \
    it, or use `round`, `floor` or `truncate` where a whole number is needed";

/// The plain-language message for a type that failed `kind`. `whole` is the
/// type the constraint was applied to; `op` is the operator that applied
/// it, when the failure is found at the operator rather than later.
pub fn violation_message(
    violation: &Violation,
    whole: &Ty,
    names: &Names,
    op: Option<&str>,
) -> String {
    describe_violation(violation, whole, names, op).1
}

/// The error for a type that failed its kind, tagged [`ErrorKind::Mismatch`]
/// when the message reports a plain type mismatch.
pub fn violation_error(
    span: Span,
    violation: &Violation,
    whole: &Ty,
    names: &Names,
    op: Option<&str>,
) -> GoatError {
    let (kind, message) = describe_violation(violation, whole, names, op);
    GoatError::new(span, message).of_kind(kind)
}

/// The error kind and message for a type that failed its kind.
pub fn describe_violation(
    violation: &Violation,
    whole: &Ty,
    names: &Names,
    op: Option<&str>,
) -> (ErrorKind, String) {
    let other = |message: String| (ErrorKind::Other, message);
    if violation.offender == Offender::Both {
        return other("this would have to be both a number and a string or list".into());
    }
    let whole_text = show(whole, names);
    match violation.kind {
        Kind::Eq => {
            let with = op.map_or_else(String::new, |op| format!(" with `{op}`"));
            if matches!(whole, Ty::Func(..)) {
                other(format!("can't compare functions{with}"))
            } else {
                other(format!(
                    "can't compare `{whole_text}`{with}: it has a function inside"
                ))
            }
        }
        Kind::Quot if violation.offender == Offender::Type(Ty::Int) => {
            other(WHOLE_FOR_FRACTION.into())
        }
        Kind::Numeric | Kind::Quot => {
            let op = op.map_or_else(|| "arithmetic".to_string(), |op| format!("`{op}`"));
            other(format!(
                "{op} needs numbers or records of numbers, but this is `{whole_text}`"
            ))
        }
        Kind::Ordered | Kind::Literal => match op {
            Some("/") => other(format!(
                "`/` needs numbers or records of numbers, but this is `{whole_text}`"
            )),
            _ => (ErrorKind::Mismatch, mismatch_message("Number", &whole_text)),
        },
        Kind::Appendable => other(format!(
            "`join` needs strings or lists, but this is `{whole_text}`"
        )),
    }
}
