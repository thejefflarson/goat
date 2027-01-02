//! Builders both certificate test files share.
#![allow(dead_code)]

use goat_cert::syntax::*;
use goat_cert::{TreeCert as Cert, TreeDeriv as Deriv};

pub const TA: Atom = 1;
pub const XA: Atom = 2;
pub const L0: Label = 0;
pub const L1: Label = 1;

pub fn bx<T>(t: T) -> Box<T> {
    Box::new(t)
}

pub fn field(label: Label, value: Exp) -> Field {
    Field {
        label,
        value,
        method: false,
    }
}

pub fn var() -> Deriv {
    Deriv::Var {
        cs: vec![],
        cr: vec![],
    }
}

pub fn app(f: Deriv, a: Deriv) -> Deriv {
    Deriv::App(bx(f), bx(a))
}

pub fn no_host(exp: Exp, ty: Typ, deriv: Deriv) -> Cert {
    Cert {
        host: vec![],
        exp,
        ty,
        deriv,
    }
}

pub fn rejected(cert: &Cert, rule: &str) {
    match cert.check() {
        Ok(()) => panic!("a forged certificate verified"),
        Err(e) => assert_eq!(e.rule.to_string(), rule, "{e}"),
    }
}
