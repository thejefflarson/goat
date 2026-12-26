//! Frees a certificate's term and derivation by looping down their spines, the parts `goat_cert`
//! walks with a loop. Each is as long as the program, which the drop the compiler writes would
//! free with a call for each level.

use goat_cert::Deriv;
use goat_cert::syntax::Exp;

pub(super) fn dismantle(exp: Exp, deriv: Deriv) {
    let mut next = Some(exp);
    while let Some(exp) = next {
        next = match exp {
            Exp::Abs(spine) | Exp::App(spine, _) => Some(*spine),
            Exp::Let(_, spine) | Exp::Letrec(_, spine) => Some(*spine),
            _ => None,
        };
    }
    let mut next = Some(deriv);
    while let Some(deriv) = next {
        next = match deriv {
            Deriv::Abs { body: spine, .. }
            | Deriv::Let { body: spine, .. }
            | Deriv::LetMono { body: spine, .. }
            | Deriv::Letrec { body: spine, .. }
            | Deriv::Conv { inner: spine, .. }
            | Deriv::App(spine, _) => Some(*spine),
            _ => None,
        };
    }
}
