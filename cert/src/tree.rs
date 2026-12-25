//! A certificate with its types and rows written out. The exporter and the tests build this form,
//! and `tabulate` lists each type once. Nothing here is trusted: `check` judges the result.

use crate::Rule;
use crate::cert::{ArmDeriv, Cert, CertError, Deriv};
use crate::env::Scheme;
use crate::syntax::*;
use crate::table::{Id, Node, Res};
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::Arc;

pub type TreeDeriv = Deriv<Typ, Row>;

pub type TreeArm = ArmDeriv<Typ, Row>;

#[derive(Clone, Debug)]
pub struct TreeCert {
    pub host: Vec<(Atom, Scheme)>,
    pub exp: Exp,
    pub ty: Typ,
    pub deriv: TreeDeriv,
}

impl TreeCert {
    /// The certificate to verify: this one with each type listed once.
    pub fn tabulate(self) -> Res<Cert> {
        let mut lister = Lister::default();
        let ty = lister.typ(&self.ty)?;
        let deriv = lister.deriv(&self.deriv)?;
        Ok(Cert {
            host: self.host,
            nodes: lister.nodes,
            exp: self.exp,
            ty,
            deriv,
        })
    }

    /// Tabulates and verifies. The term and the host's schemes move to the table's certificate.
    pub fn verify(self) -> Result<(), CertError> {
        crate::check(&self.tabulate()?)
    }

    /// [`TreeCert::verify`] on a copy, for a caller that goes on using this one.
    pub fn check(&self) -> Result<(), CertError> {
        self.clone().verify()
    }
}

/// The table being listed. A shared type or row is listed once, found by its address, so that
/// listing costs as much as the memory the certificate takes and not as much as the types written
/// out. The addresses stay good while the certificate being listed is borrowed.
#[derive(Default)]
struct Lister {
    nodes: Vec<Node>,
    listed: MixMap<Node, Id>,
    typs: MixMap<*const Typ, Id>,
    rows: MixMap<*const Row, Id>,
}

pub type MixMap<K, V> = HashMap<K, V, BuildHasherDefault<Mix>>;

/// Multiply and rotate, a word at a time: the keys are types this compiler wrote, so nothing
/// chooses them to collide.
#[derive(Default)]
pub struct Mix(u64);

impl Hasher for Mix {
    /// The table picks a bucket by the low bits, which multiplying leaves the weakest.
    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }

    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
    }

    fn write_u32(&mut self, word: u32) {
        self.write_u64(u64::from(word));
    }

    fn write_usize(&mut self, word: usize) {
        self.write_u64(word as u64);
    }

    fn write_isize(&mut self, word: isize) {
        self.write_u64(word as u64);
    }

    fn write_u64(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

impl Lister {
    fn intern(&mut self, node: Node) -> Res<Id> {
        if let Some(&id) = self.listed.get(&node) {
            return Ok(id);
        }
        let Ok(id) = Id::try_from(self.nodes.len()) else {
            return Err(CertError {
                rule: Rule::Vtyping,
                why: "the type table is full",
            });
        };
        self.nodes.push(node.clone());
        self.listed.insert(node, id);
        Ok(id)
    }

    fn shared_typ(&mut self, t: &Arc<Typ>) -> Res<Id> {
        if Arc::strong_count(t) == 1 {
            return self.typ(t);
        }
        if let Some(&id) = self.typs.get(&Arc::as_ptr(t)) {
            return Ok(id);
        }
        let id = self.typ(t)?;
        self.typs.insert(Arc::as_ptr(t), id);
        Ok(id)
    }

    fn shared_row(&mut self, r: &Arc<Row>) -> Res<Id> {
        if Arc::strong_count(r) == 1 {
            return self.row(r);
        }
        if let Some(&id) = self.rows.get(&Arc::as_ptr(r)) {
            return Ok(id);
        }
        let id = self.row(r)?;
        self.rows.insert(Arc::as_ptr(r), id);
        Ok(id)
    }

    fn typ(&mut self, t: &Typ) -> Res<Id> {
        let node = match t {
            Typ::Int => Node::Int,
            Typ::Float => Node::Float,
            Typ::Bool => Node::Bool,
            Typ::Unit => Node::Unit,
            Typ::String => Node::String,
            Typ::Var(a) => Node::Var(*a),
            Typ::Bvar(k) => Node::Bvar(*k),
            Typ::Arrow(a, b) => Node::Arrow(self.shared_typ(a)?, self.shared_typ(b)?),
            Typ::Record(r) => Node::Record(self.shared_row(r)?),
            Typ::Mu(b) => Node::Mu(self.shared_typ(b)?),
            Typ::Grp(w, a) => Node::Grp(Arc::clone(w), self.shared_typ(a)?),
        };
        self.intern(node)
    }

    fn row(&mut self, r: &Row) -> Res<Id> {
        let node = match r {
            Row::Empty => Node::Empty,
            Row::Var(a) => Node::RowVar(*a),
            Row::Ext(l, t, rest) => Node::Ext(*l, self.shared_typ(t)?, self.shared_row(rest)?),
            Row::Maybe(l, p, t, rest) => Node::Maybe(
                *l,
                self.shared_typ(p)?,
                self.shared_typ(t)?,
                self.shared_row(rest)?,
            ),
        };
        self.intern(node)
    }

    fn typs(&mut self, ts: &[Typ]) -> Res<Vec<Id>> {
        ts.iter().map(|t| self.typ(t)).collect()
    }

    fn boxed(&mut self, d: &TreeDeriv) -> Res<Box<Deriv>> {
        self.deriv(d).map(Box::new)
    }

    fn derivs(&mut self, ds: &[TreeDeriv]) -> Res<Vec<Deriv>> {
        ds.iter().map(|d| self.deriv(d)).collect()
    }

    fn deriv(&mut self, d: &TreeDeriv) -> Res<Deriv> {
        Ok(match d {
            Deriv::Var { cs, cr } => Deriv::Var {
                cs: cs
                    .iter()
                    .map(|(a, t)| Ok((*a, self.typ(t)?)))
                    .collect::<Res<_>>()?,
                cr: cr
                    .iter()
                    .map(|(a, r)| Ok((*a, self.row(r)?)))
                    .collect::<Res<_>>()?,
            },
            Deriv::Num(t) => Deriv::Num(self.typ(t)?),
            Deriv::Dec => Deriv::Dec,
            Deriv::True => Deriv::True,
            Deriv::False => Deriv::False,
            Deriv::Unit => Deriv::Unit,
            Deriv::Str => Deriv::Str,
            Deriv::Abs { x, t1, body } => Deriv::Abs {
                x: *x,
                t1: self.typ(t1)?,
                body: self.boxed(body)?,
            },
            Deriv::App(f, a) => Deriv::App(self.boxed(f)?, self.boxed(a)?),
            Deriv::Let {
                t1,
                tm,
                ks,
                rks,
                x,
                value,
                body,
            } => Deriv::Let {
                t1: self.typ(t1)?,
                tm: self.typ(tm)?,
                ks: ks.clone(),
                rks: rks.clone(),
                x: *x,
                value: self.boxed(value)?,
                body: self.boxed(body)?,
            },
            Deriv::LetMono { x, value, body } => Deriv::LetMono {
                x: *x,
                value: self.boxed(value)?,
                body: self.boxed(body)?,
            },
            Deriv::Letrec {
                row,
                ks,
                rks,
                p,
                q,
                fields,
                body,
            } => Deriv::Letrec {
                row: self.row(row)?,
                ks: ks.clone(),
                rks: rks.clone(),
                p: *p,
                q: *q,
                fields: self.derivs(fields)?,
                body: self.boxed(body)?,
            },
            Deriv::Record(fields) => Deriv::Record(self.derivs(fields)?),
            Deriv::Obj { rt, fuel, fields } => Deriv::Obj {
                rt: self.row(rt)?,
                fuel: fuel.clone(),
                fields: self.derivs(fields)?,
            },
            Deriv::Proj(a) => Deriv::Proj(self.boxed(a)?),
            Deriv::Conv { to, inner } => Deriv::Conv {
                to: self.typ(to)?,
                inner: self.boxed(inner)?,
            },
            Deriv::If(c, a, b) => Deriv::If(self.boxed(c)?, self.boxed(a)?, self.boxed(b)?),
            Deriv::ToFloat(a) => Deriv::ToFloat(self.boxed(a)?),
            Deriv::Bin(a, b) => Deriv::Bin(self.boxed(a)?, self.boxed(b)?),
            Deriv::Spread(a, b) => Deriv::Spread(self.boxed(a)?, self.boxed(b)?),
            Deriv::SpreadL(a, b) => Deriv::SpreadL(self.boxed(a)?, self.boxed(b)?),
            Deriv::Restrict(a) => Deriv::Restrict(self.boxed(a)?),
            Deriv::Fold { mu_body, inner } => Deriv::Fold {
                mu_body: self.typ(mu_body)?,
                inner: self.boxed(inner)?,
            },
            Deriv::Unfold { mu_body, inner } => Deriv::Unfold {
                mu_body: self.typ(mu_body)?,
                inner: self.boxed(inner)?,
            },
            Deriv::Con { ts, inner } => Deriv::Con {
                ts: self.typs(ts)?,
                inner: self.boxed(inner)?,
            },
            Deriv::Match {
                ts,
                result,
                scrutinee,
                arms,
                default,
            } => Deriv::Match {
                ts: self.typs(ts)?,
                result: self.typ(result)?,
                scrutinee: self.boxed(scrutinee)?,
                arms: arms
                    .iter()
                    .map(|arm| {
                        Ok(ArmDeriv {
                            x: arm.x,
                            body: self.deriv(&arm.body)?,
                        })
                    })
                    .collect::<Res<_>>()?,
                default: match default {
                    Some(d) => Some(self.boxed(d)?),
                    None => None,
                },
            },
        })
    }
}
