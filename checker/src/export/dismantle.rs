//! Frees a certificate's term and derivation from a list on the heap. Each is as deep as the
//! program is long, which the drop the compiler writes would free with a call for each level.

use goat_cert::Deriv;
use goat_cert::syntax::{Exp, Field};

pub(super) fn dismantle(exp: Exp, deriv: Deriv) {
    dismantle_term(exp);
    dismantle_derivation(deriv);
}

fn dismantle_term(exp: Exp) {
    let mut left = vec![exp];
    let value = |field: Field| field.value;
    while let Some(exp) = left.pop() {
        match exp {
            Exp::Bvar(_)
            | Exp::Fvar(_)
            | Exp::Num(_)
            | Exp::Dec
            | Exp::True
            | Exp::False
            | Exp::Unit
            | Exp::Str(_) => {}
            Exp::Abs(e)
            | Exp::Proj(e, _)
            | Exp::ToFloat(e)
            | Exp::Con(_, _, e)
            | Exp::Restrict(e, _)
            | Exp::Fold(e)
            | Exp::Unfold(e) => left.push(*e),
            Exp::App(a, b) | Exp::Let(a, b) | Exp::Bin(a, _, b) | Exp::Spread(a, _, b) => {
                left.extend([*a, *b]);
            }
            Exp::Ite(a, b, c) => left.extend([*a, *b, *c]),
            Exp::Letrec(fields, body) => {
                left.extend(fields.into_iter().map(value));
                left.push(*body);
            }
            Exp::Rec(fields) => left.extend(fields.into_iter().map(value)),
            Exp::Match(_, scrutinee, arms) => {
                left.push(*scrutinee);
                left.extend(arms.cases.into_iter().map(|(_, body)| body));
                left.extend(arms.default.map(|body| *body));
            }
        }
    }
}

fn dismantle_derivation(deriv: Deriv) {
    let mut left = vec![deriv];
    while let Some(deriv) = left.pop() {
        match deriv {
            Deriv::Var { .. }
            | Deriv::Num(_)
            | Deriv::Dec
            | Deriv::True
            | Deriv::False
            | Deriv::Unit
            | Deriv::Str => {}
            Deriv::Abs { body: d, .. }
            | Deriv::Proj(d)
            | Deriv::Conv { inner: d, .. }
            | Deriv::ToFloat(d)
            | Deriv::Restrict(d)
            | Deriv::Con { inner: d, .. } => left.push(*d),
            Deriv::App(a, b)
            | Deriv::Bin(a, b)
            | Deriv::Spread(a, b)
            | Deriv::SpreadL(a, b)
            | Deriv::Let {
                value: a, body: b, ..
            }
            | Deriv::LetMono {
                value: a, body: b, ..
            } => left.extend([*a, *b]),
            Deriv::If(a, b, c) => left.extend([*a, *b, *c]),
            Deriv::Letrec { fields, body, .. } => {
                left.extend(fields);
                left.push(*body);
            }
            Deriv::Record(fields) | Deriv::Obj { fields, .. } => left.extend(fields),
            Deriv::Match {
                scrutinee,
                arms,
                default,
                ..
            } => {
                left.push(*scrutinee);
                left.extend(arms.into_iter().map(|arm| arm.body));
                left.extend(default.map(|body| *body));
            }
        }
    }
}
