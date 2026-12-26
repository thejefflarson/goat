//! Frees a certificate's term and derivation by looping down their spines, the parts `goat_cert`
//! walks with a loop. Each is as long as the program, which the drop the compiler writes would
//! free with a call for each level.

use goat_cert::Deriv;
use goat_cert::syntax::Exp;

pub(super) fn dismantle(exp: Exp, deriv: Deriv) {
    term(exp);
    derivation(deriv);
}

/// Loops down the spine and calls itself for what a binder holds, which may be a long function.
fn term(mut exp: Exp) {
    loop {
        exp = match exp {
            Exp::Abs(spine) | Exp::App(spine, _) => *spine,
            Exp::Let(value, spine) => {
                term(*value);
                *spine
            }
            Exp::Letrec(fields, spine) => {
                fields.into_iter().for_each(|field| term(field.value));
                *spine
            }
            _ => return,
        };
    }
}

fn derivation(mut deriv: Deriv) {
    loop {
        deriv = match deriv {
            Deriv::Abs { body: spine, .. }
            | Deriv::Conv { inner: spine, .. }
            | Deriv::App(spine, _) => *spine,
            Deriv::Let {
                value, body: spine, ..
            }
            | Deriv::LetMono {
                value, body: spine, ..
            } => {
                derivation(*value);
                *spine
            }
            Deriv::Letrec {
                fields,
                body: spine,
                ..
            } => {
                fields.into_iter().for_each(derivation);
                *spine
            }
            _ => return,
        };
    }
}
