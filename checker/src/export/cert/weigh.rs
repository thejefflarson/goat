//! How much there is to verify in a certificate: `goat_cert` walks every type a derivation
//! writes, once for each copy, so the time it takes follows their size as trees.

use super::*;

#[derive(Default)]
struct Weights {
    /// The size of each shared part, by its address.
    types: HashMap<*const CTyp, u64>,
    rows: HashMap<*const CRow, u64>,
}

impl Weights {
    fn shared_type(&mut self, t: &Arc<CTyp>) -> u64 {
        if let Some(weight) = self.types.get(&Arc::as_ptr(t)) {
            return *weight;
        }
        let weight = self.typ(t);
        self.types.insert(Arc::as_ptr(t), weight);
        weight
    }

    fn shared_row(&mut self, row: &Arc<CRow>) -> u64 {
        if let Some(weight) = self.rows.get(&Arc::as_ptr(row)) {
            return *weight;
        }
        let weight = self.row(row);
        self.rows.insert(Arc::as_ptr(row), weight);
        weight
    }

    fn typ(&mut self, t: &CTyp) -> u64 {
        let parts = match t {
            CTyp::Arrow(a, b) => self.shared_type(a).saturating_add(self.shared_type(b)),
            CTyp::Record(row) => self.shared_row(row),
            CTyp::Mu(body) => self.shared_type(body),
            CTyp::Grp(_, spine) => self.shared_type(spine),
            _ => 0,
        };
        parts.saturating_add(1)
    }

    fn row(&mut self, row: &CRow) -> u64 {
        let parts = match row {
            CRow::Ext(_, t, rest) => self.shared_type(t).saturating_add(self.shared_row(rest)),
            CRow::Maybe(_, p, t, rest) => self
                .shared_type(p)
                .saturating_add(self.shared_type(t))
                .saturating_add(self.shared_row(rest)),
            CRow::Empty | CRow::Var(_) => 0,
        };
        parts.saturating_add(1)
    }

    fn types<'t>(&mut self, ts: impl IntoIterator<Item = &'t CTyp>) -> u64 {
        ts.into_iter()
            .fold(0, |sum, t| sum.saturating_add(self.typ(t)))
    }

    fn derivs<'d>(&mut self, derivs: impl IntoIterator<Item = &'d Deriv>) -> u64 {
        derivs
            .into_iter()
            .fold(0, |sum, d| sum.saturating_add(self.deriv(d)))
    }

    fn deriv(&mut self, deriv: &Deriv) -> u64 {
        let (here, below) = match deriv {
            Deriv::Var { cs, cr } => {
                let rows = cr
                    .iter()
                    .fold(0, |sum: u64, (_, r)| sum.saturating_add(self.row(r)));
                (
                    self.types(cs.iter().map(|(_, t)| t)).saturating_add(rows),
                    0,
                )
            }
            Deriv::Num(t) => (self.typ(t), 0),
            Deriv::Dec | Deriv::True | Deriv::False | Deriv::Unit | Deriv::Str => (0, 0),
            Deriv::Abs { t1, body, .. } => (self.typ(t1), self.deriv(body)),
            Deriv::Let {
                t1,
                tm,
                value,
                body,
                ..
            } => (self.types([t1, tm]), self.derivs([&**value, &**body])),
            Deriv::LetMono { value, body, .. } => (0, self.derivs([&**value, &**body])),
            Deriv::Letrec {
                row, fields, body, ..
            } => (self.row(row), self.derivs(fields.iter().chain([&**body]))),
            Deriv::Record(fields) => (0, self.derivs(fields)),
            Deriv::Obj { rt, fields, .. } => (self.row(rt), self.derivs(fields)),
            Deriv::Proj(d) | Deriv::ToFloat(d) | Deriv::Restrict(d) => (0, self.deriv(d)),
            Deriv::Conv { to, inner } => (self.typ(to), self.deriv(inner)),
            Deriv::If(a, b, c) => (0, self.derivs([&**a, &**b, &**c])),
            Deriv::App(a, b) | Deriv::Bin(a, b) | Deriv::Spread(a, b) | Deriv::SpreadL(a, b) => {
                (0, self.derivs([&**a, &**b]))
            }
            Deriv::Fold { mu_body, inner } | Deriv::Unfold { mu_body, inner } => {
                (self.typ(mu_body), self.deriv(inner))
            }
            Deriv::Con { ts, inner } => (self.types(ts), self.deriv(inner)),
            Deriv::Match {
                ts,
                result,
                scrutinee,
                arms,
                default,
            } => (
                self.types(ts.iter().chain([result])),
                self.derivs(
                    arms.iter()
                        .map(|arm| &arm.body)
                        .chain(default.as_deref())
                        .chain([&**scrutinee]),
                ),
            ),
        };
        here.saturating_add(below)
    }
}

/// The nodes of every type `deriv` writes, each copy counted.
pub(super) fn weigh(deriv: &Deriv) -> u64 {
    Weights::default().deriv(deriv)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_shared_type_is_weighed_once_for_each_copy() {
        let pair = |t: Arc<CTyp>| CTyp::Arrow(t.clone(), t);
        let thrice = pair(Arc::new(pair(Arc::new(pair(Arc::new(CTyp::Int))))));
        assert_eq!(weigh(&Deriv::Num(thrice.clone())), 15);
        let both = Deriv::App(
            Box::new(Deriv::Num(thrice.clone())),
            Box::new(Deriv::Num(thrice)),
        );
        assert_eq!(weigh(&both), 30);
    }
}
