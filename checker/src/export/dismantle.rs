//! Frees a certificate's term and derivation from a list on the heap. Both are as deep as the
//! program is long or a call is wide, which the drop the compiler writes would free with a call
//! for each level.

use goat_cert::Deriv;
use goat_cert::syntax::Exp;

pub(super) fn dismantle(exp: Exp, deriv: Deriv) {
    term(exp);
    derivation(deriv);
}

fn term(exp: Exp) {
    let mut left = vec![exp];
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
            Exp::Rec(fields) => left.extend(fields.into_iter().map(|field| field.value)),
            Exp::Letrec(fields, body) => {
                left.extend(fields.into_iter().map(|field| field.value));
                left.push(*body);
            }
            Exp::Match(_, scrutinee, arms) => {
                left.push(*scrutinee);
                left.extend(arms.cases.into_iter().map(|(_, body)| body));
                left.extend(arms.default.map(|e| *e));
            }
        }
    }
}

fn derivation(deriv: Deriv) {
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
            Deriv::Abs { body: inner, .. }
            | Deriv::Proj(inner)
            | Deriv::Conv { inner, .. }
            | Deriv::ToFloat(inner)
            | Deriv::Restrict(inner)
            | Deriv::Con { inner, .. } => left.push(*inner),
            Deriv::App(a, b) | Deriv::Bin(a, b) | Deriv::Spread(a, b) | Deriv::SpreadL(a, b) => {
                left.extend([*a, *b])
            }
            Deriv::If(a, b, c) => left.extend([*a, *b, *c]),
            Deriv::Let { value, body, .. } | Deriv::LetMono { value, body, .. } => {
                left.extend([*value, *body]);
            }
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
                left.extend(default.map(|d| *d));
            }
        }
    }
}
