//! The unverified certificate checker: `check` follows `vtyping` rule for rule. A derivation
//! node is read against the term node it types, the conclusion type of each premise is computed
//! and compared with the shape the rule expects, and the rule's side conditions are decided.
//! `typing` quantifies over every fresh atom for a binder where `vtyping` opens at the one atom
//! the certificate names; a bound variable is resolved through the stack of those atoms, which
//! is the same as opening the body there.

use crate::cert::{ArmDeriv, Cert, CertError, Deriv};
use crate::env::*;
use crate::syntax::*;
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

type Res<T> = Result<T, CertError>;

fn fail<T>(rule: &'static str, why: &'static str) -> Res<T> {
    Err(CertError { rule, why })
}

fn ensure(ok: bool, rule: &'static str, why: &'static str) -> Res<()> {
    if ok { Ok(()) } else { fail(rule, why) }
}

/// The typing context. Every extension checks that the name is new, so it stays `uniq`.
#[derive(Default)]
struct Ctx {
    entries: Vec<(Atom, Arc<Scheme>)>,
    index: HashMap<Atom, usize>,
}

impl Ctx {
    fn push(&mut self, x: Atom, s: Scheme) -> bool {
        if self.index.contains_key(&x) {
            return false;
        }
        self.index.insert(x, self.entries.len());
        self.entries.push((x, Arc::new(s)));
        true
    }

    fn pop(&mut self) {
        if let Some((x, _)) = self.entries.pop() {
            self.index.remove(&x);
        }
    }

    fn get(&self, x: Atom) -> Option<Arc<Scheme>> {
        self.index.get(&x).map(|&i| self.entries[i].1.clone())
    }

    fn ftv(&self) -> BTreeSet<Atom> {
        let mut out = BTreeSet::new();
        for (_, s) in &self.entries {
            s.ftv(&mut out);
        }
        out
    }

    fn frv(&self) -> BTreeSet<Atom> {
        let mut out = BTreeSet::new();
        for (_, s) in &self.entries {
            s.frv(&mut out);
        }
        out
    }
}

fn first<A>(l: &[(Atom, A)], a: Atom) -> Option<&A> {
    l.iter().find(|(b, _)| *b == a).map(|(_, v)| v)
}

/// Simultaneous substitution of the instantiation `cs`, `cr` (the first entry for a variable
/// wins; other variables stay).
fn ap_typ(cs: &[(Atom, Typ)], cr: &[(Atom, Row)], t: &Typ) -> Typ {
    match t {
        Typ::Var(a) => first(cs, *a).cloned().unwrap_or_else(|| t.clone()),
        Typ::Arrow(a, b) => Typ::arrow(ap_typ(cs, cr, a), ap_typ(cs, cr, b)),
        Typ::Record(r) => Typ::record(ap_row(cs, cr, r)),
        Typ::Mu(b) => Typ::mu(ap_typ(cs, cr, b)),
        Typ::Grp(w, a) => Typ::grp(w, ap_typ(cs, cr, a)),
        Typ::Int | Typ::Float | Typ::Bool | Typ::Unit | Typ::String | Typ::Bvar(_) => t.clone(),
    }
}

fn ap_row(cs: &[(Atom, Typ)], cr: &[(Atom, Row)], r: &Row) -> Row {
    match r {
        Row::Empty => Row::Empty,
        Row::Var(v) => first(cr, *v).cloned().unwrap_or_else(|| r.clone()),
        Row::Ext(l, t, rest) => Row::ext(*l, ap_typ(cs, cr, t), ap_row(cs, cr, rest)),
        Row::Maybe(l, p, t, rest) => Row::maybe(
            *l,
            ap_typ(cs, cr, p),
            ap_typ(cs, cr, t),
            ap_row(cs, cr, rest),
        ),
    }
}

/// `vinst D s cs cr`: the maps move only quantified variables, each image has its variable's
/// sort or row kind and is locally closed.
fn vinst(d: &Denv, s: &Scheme, cs: &[(Atom, Typ)], cr: &[(Atom, Row)]) -> bool {
    cs.iter().all(|(a, t)| s.tq.contains(a) && lct(0, t))
        && cr.iter().all(|(r, row)| s.rq.contains(r) && lcr(0, row))
        && s.tq.iter().all(|&a| {
            let t = first(cs, a).cloned().unwrap_or(Typ::Var(a));
            sat(d, sortfn(&s.sk, a), &t)
        })
        && s.rq.iter().all(|&r| {
            let row = first(cr, r).cloned().unwrap_or(Row::Var(r));
            rkok_list(d, &s.rk, r, &row)
        })
}

/// `lit_pinned e V k`: unless the term is a function or a numeral, no quantified variable has
/// the sort `Literal`.
fn lit_pinned(e: &Exp, vt: &BTreeSet<Atom>, ks: &CSort) -> bool {
    let_open(e) || vt.iter().all(|&a| sortfn(ks, a) != Sort::Literal)
}

fn labels_distinct(fs: &[Field]) -> bool {
    fs.iter()
        .enumerate()
        .all(|(i, f)| !fs[..i].iter().any(|g| g.label == f.label))
}

/// `fn_group`: functions under distinct labels.
fn fn_group(fs: &[Field]) -> bool {
    labels_distinct(fs)
        && fs
            .iter()
            .all(|f| !f.method && matches!(f.value, Exp::Abs(_)))
}

/// What a match's arms share: the group, its parameters and the result type.
struct MatchAt<'a> {
    w: &'a Group,
    ts: &'a [Typ],
    result: &'a Typ,
}

struct Checker {
    ctx: Ctx,
    /// The atoms the enclosing binders opened at, innermost last.
    scope: Vec<Atom>,
}

impl Checker {
    fn atom_of(&self, e: &Exp, rule: &'static str) -> Res<Atom> {
        match e {
            Exp::Fvar(a) => Ok(*a),
            Exp::Bvar(i) => match self.scope.len().checked_sub(*i as usize + 1) {
                Some(at) => Ok(self.scope[at]),
                None => fail(rule, "a bound variable has no binder"),
            },
            _ => fail(rule, "not a variable"),
        }
    }

    /// Runs `body` with `x` bound at `s`, and as the innermost binder: the premise
    /// `x notin dom G` and the opening of the body at `x`.
    fn binder<R>(
        &mut self,
        rule: &'static str,
        x: Atom,
        s: Scheme,
        body: impl FnOnce(&mut Self) -> Res<R>,
    ) -> Res<R> {
        ensure(self.ctx.push(x, s), rule, "the binder's atom is not fresh")?;
        self.scope.push(x);
        let out = body(self);
        self.scope.pop();
        self.ctx.pop();
        out
    }

    /// The variables of `t` that are free in neither `pin` nor the context.
    fn quantified(&self, t: &Typ, pin: Option<&Typ>) -> (BTreeSet<Atom>, BTreeSet<Atom>) {
        let (mut vt, mut vr) = (BTreeSet::new(), BTreeSet::new());
        ftv_typ(t, &mut vt);
        frv_typ(t, &mut vr);
        let (mut bound_t, mut bound_r) = (self.ctx.ftv(), self.ctx.frv());
        if let Some(pin) = pin {
            ftv_typ(pin, &mut bound_t);
            frv_typ(pin, &mut bound_r);
        }
        (
            vt.difference(&bound_t).copied().collect(),
            vr.difference(&bound_r).copied().collect(),
        )
    }

    fn infer(&mut self, d: &Denv, e: &Exp, dv: &Deriv) -> Res<Typ> {
        if let Deriv::Conv { to, inner } = dv {
            let t = self.infer(d, e, inner)?;
            ensure(teq_d(d, &t, to), "V_Conv", "the types are not convertible")?;
            return Ok(to.clone());
        }
        match (e, dv) {
            (Exp::Bvar(_) | Exp::Fvar(_), Deriv::Var { cs, cr }) => {
                let x = self.atom_of(e, "V_Var")?;
                let Some(s) = self.ctx.get(x) else {
                    return fail("V_Var", "the name is not bound");
                };
                ensure(
                    vinst(d, &s, cs, cr),
                    "V_Var",
                    "the instantiation is not one of the scheme",
                )?;
                Ok(ap_typ(cs, cr, &s.body))
            }
            (Exp::Num(_), Deriv::Num(t)) => {
                ensure(
                    sat(d, Sort::Literal, t),
                    "V_Num",
                    "the type is not a Literal",
                )?;
                Ok(t.clone())
            }
            (Exp::Dec, Deriv::Dec) => Ok(Typ::Float),
            (Exp::True, Deriv::True) | (Exp::False, Deriv::False) => Ok(Typ::Bool),
            (Exp::Unit, Deriv::Unit) => Ok(Typ::Unit),
            (Exp::Str(_), Deriv::Str) => Ok(Typ::String),
            (Exp::Abs(body), Deriv::Abs { x, t1, body: bd }) => {
                let t2 = self.binder("V_Abs", *x, Scheme::mono(t1.clone()), |s| {
                    s.infer(d, body, bd)
                })?;
                Ok(Typ::arrow(t1.clone(), t2))
            }
            (Exp::App(f, a), Deriv::App(fd, ad)) => {
                let Typ::Arrow(t1, t2) = self.infer(d, f, fd)? else {
                    return fail("V_App", "the callee is not a function");
                };
                let arg = self.infer(d, a, ad)?;
                ensure(
                    arg == *t1,
                    "V_App",
                    "the argument's type is not the parameter's",
                )?;
                Ok((*t2).clone())
            }
            (
                Exp::Let(e1, e2),
                Deriv::Let {
                    t1,
                    tm,
                    ks,
                    rks,
                    x,
                    value,
                    body,
                },
            ) => {
                ensure(is_gen_value(e1), "V_Let", "the bound term is not a value")?;
                let (vt, vr) = self.quantified(t1, Some(tm));
                ensure(
                    lit_pinned(e1, &vt, ks),
                    "V_Let",
                    "a quantified variable is Literal",
                )?;
                let inner = gen_env(d, &vt, &vr, ks, rks);
                let got = self.infer(&inner, e1, value)?;
                ensure(
                    got == *t1,
                    "V_Let",
                    "the bound term's type is not the one generalized",
                )?;
                let scheme = Scheme {
                    tq: vt,
                    rq: vr,
                    body: t1.clone(),
                    sk: ks.clone(),
                    rk: rks.clone(),
                };
                self.binder("V_Let", *x, scheme, |s| s.infer(d, e2, body))
            }
            (Exp::Let(e1, e2), Deriv::LetMono { x, value, body }) => {
                let t1 = self.infer(d, e1, value)?;
                self.binder("V_LetMono", *x, Scheme::mono(t1), |s| s.infer(d, e2, body))
            }
            (
                Exp::Letrec(fs, e2),
                Deriv::Letrec {
                    row,
                    ks,
                    rks,
                    p,
                    q,
                    fields,
                    body,
                },
            ) => {
                ensure(
                    fn_group(fs),
                    "V_Letrec",
                    "the group is not a run of functions",
                )?;
                let group = Typ::record(row.clone());
                let (vt, vr) = self.quantified(&group, None);
                let inner = gen_env(d, &vt, &vr, ks, rks);
                let got = self.binder("V_Letrec", *p, Scheme::mono(group.clone()), |s| {
                    s.infer_fields("V_Letrec", &inner, fs, fields)
                })?;
                ensure(
                    got == *row,
                    "V_Letrec",
                    "the fields' row is not the group's",
                )?;
                let scheme = Scheme {
                    tq: vt,
                    rq: vr,
                    body: group,
                    sk: ks.clone(),
                    rk: rks.clone(),
                };
                self.binder("V_Letrec", *q, scheme, |s| s.infer(d, e2, body))
            }
            (Exp::Rec(fs), Deriv::Record(fields)) => {
                ensure(
                    fs.iter().all(|f| !f.method),
                    "V_Record",
                    "a field is a method",
                )?;
                ensure(labels_distinct(fs), "V_Record", "a label repeats")?;
                let row = self.infer_fields("V_Record", d, fs, fields)?;
                Ok(Typ::record(row))
            }
            (Exp::Rec(fs), Deriv::Obj { rt, fuel, fields }) => {
                ensure(labels_distinct(fs), "V_Obj", "a label repeats")?;
                let row = self.infer_fields("V_Obj", d, fs, fields)?;
                let shared = row_tail_with(&row, rt);
                let methods = fs.iter().filter(|f| f.method).count();
                ensure(methods == fuel.len(), "V_Obj", "a method has no fuel")?;
                let mut fuel = fuel.iter();
                let mut at = &row;
                for f in fs {
                    let (Row::Ext(_, t, rest) | Row::Maybe(_, _, t, rest)) = at else {
                        return fail("V_Obj", "the row is shorter than the fields");
                    };
                    if f.method {
                        let n = fuel.next().copied().unwrap_or(0);
                        ensure(
                            meth_receiver(d, n, t, &shared),
                            "V_Obj",
                            "a method does not take the shared receiver",
                        )?;
                    }
                    at = rest;
                }
                Ok(Typ::record(row))
            }
            (Exp::Proj(e1, l), Deriv::Proj(d1)) => {
                let Typ::Record(r) = self.infer(d, e1, d1)? else {
                    return fail("V_Proj", "not a record");
                };
                match &*r {
                    Row::Ext(l2, t, _) if l2 == l => Ok((**t).clone()),
                    _ => fail("V_Proj", "the field is not the row's first entry"),
                }
            }
            (Exp::Ite(c, a, b), Deriv::If(cd, ad, bd)) => {
                let tc = self.infer(d, c, cd)?;
                ensure(tc == Typ::Bool, "V_If", "the condition is not a Bool")?;
                let ta = self.infer(d, a, ad)?;
                let tb = self.infer(d, b, bd)?;
                ensure(ta == tb, "V_If", "the branches differ")?;
                Ok(ta)
            }
            (Exp::ToFloat(e1), Deriv::ToFloat(d1)) => {
                let a = self.infer(d, e1, d1)?;
                ensure(
                    sat(d, Sort::Literal, &a),
                    "V_ToFloat",
                    "the operand is not a Literal",
                )?;
                Ok(Typ::Float)
            }
            (Exp::Bin(a, o, b), Deriv::Bin(ad, bd)) => {
                let ta = self.infer(d, a, ad)?;
                let tb = self.infer(d, b, bd)?;
                match bin_sig(d, *o, &ta, &tb) {
                    Some(r) => Ok(r),
                    None => fail("V_Bin", "no signature of the operator fits"),
                }
            }
            (Exp::Spread(e1, l, e2), Deriv::Spread(d1, d2)) => {
                let Typ::Record(r) = self.infer(d, e1, d1)? else {
                    return fail("V_Spread", "the base is not a record");
                };
                let Row::Maybe(l2, _, t, rest) = &*r else {
                    return fail("V_Spread", "the base's row has no Maybe entry first");
                };
                ensure(l2 == l, "V_Spread", "the entry is another label")?;
                let v = self.infer(d, e2, d2)?;
                ensure(v == **t, "V_Spread", "the value's type is not the entry's")?;
                Ok(Typ::record(Row::Ext(*l, t.clone(), rest.clone())))
            }
            (Exp::Spread(e1, l, e2), Deriv::SpreadL(d1, d2)) => {
                let Typ::Record(r) = self.infer(d, e1, d1)? else {
                    return fail("V_SpreadL", "the base is not a record");
                };
                ensure(
                    rlacks_d(d, *l, &r),
                    "V_SpreadL",
                    "the base's row may have the label",
                )?;
                let v = self.infer(d, e2, d2)?;
                Ok(Typ::record(Row::ext(*l, v, (*r).clone())))
            }
            (Exp::Restrict(e1, l), Deriv::Restrict(d1)) => {
                let Typ::Record(r) = self.infer(d, e1, d1)? else {
                    return fail("V_Restrict", "not a record");
                };
                match rm(*l, &r) {
                    Some((_, rest)) => Ok(Typ::record(rest)),
                    None => fail("V_Restrict", "the row has no such field"),
                }
            }
            (Exp::Fold(e1), Deriv::Fold { body, inner }) => {
                let mu = Typ::mu(body.clone());
                ensure(
                    lct(0, &mu) && guarded(body),
                    "V_Fold",
                    "the recursive type is not guarded",
                )?;
                let t = self.infer(d, e1, inner)?;
                ensure(
                    t == open_typ(0, &mu, body),
                    "V_Fold",
                    "the operand is not the unrolling",
                )?;
                Ok(mu)
            }
            (Exp::Unfold(e1), Deriv::Unfold { body, inner }) => {
                let mu = Typ::mu(body.clone());
                ensure(
                    lct(0, &mu) && guarded(body),
                    "V_Unfold",
                    "the recursive type is not guarded",
                )?;
                let t = self.infer(d, e1, inner)?;
                ensure(t == mu, "V_Unfold", "the operand is not the recursive type")?;
                Ok(open_typ(0, &mu, body))
            }
            (Exp::Con(w, tg, e1), Deriv::Con { ts, inner }) => {
                ensure(
                    (*tg as usize) < w.tags.len(),
                    "V_Con",
                    "the tag is not the group's",
                )?;
                let t = self.infer(d, e1, inner)?;
                ensure(
                    t == tag_payload(w, ts, *tg),
                    "V_Con",
                    "the payload has the wrong type",
                )?;
                Ok(Typ::grp(w, spine(ts)))
            }
            (
                Exp::Match(w, e1, arms),
                Deriv::Match {
                    ts,
                    result,
                    scrutinee,
                    arms: ads,
                    default,
                },
            ) => {
                let t = self.infer(d, e1, scrutinee)?;
                ensure(
                    t == Typ::grp(w, spine(ts)),
                    "V_Match",
                    "the scrutinee is not the group",
                )?;
                ensure(arms_wf(w, arms), "V_Match", "the arms are not well formed")?;
                let at = MatchAt { w, ts, result };
                self.varms(d, &at, arms, ads, default.as_deref())?;
                Ok(result.clone())
            }
            _ => fail("vtyping", "the derivation does not fit the term"),
        }
    }

    /// `vfield_typing`: the fields, each at its derivation, and the row they build.
    fn infer_fields(
        &mut self,
        rule: &'static str,
        d: &Denv,
        fs: &[Field],
        derivs: &[Deriv],
    ) -> Res<Row> {
        ensure(fs.len() == derivs.len(), rule, "a field has no derivation")?;
        let mut types = Vec::with_capacity(fs.len());
        for (f, dv) in fs.iter().zip(derivs) {
            types.push(self.infer(d, &f.value, dv)?);
        }
        Ok(fs
            .iter()
            .zip(types)
            .rev()
            .fold(Row::Empty, |rest, (f, t)| Row::ext(f.label, t, rest)))
    }

    /// `varms`: each arm's body at the payload of its tag, and the else, all at `result`.
    fn varms(
        &mut self,
        d: &Denv,
        at: &MatchAt,
        arms: &Arms,
        ads: &[ArmDeriv],
        default: Option<&Deriv>,
    ) -> Res<()> {
        ensure(
            arms.cases.len() == ads.len(),
            "V_Match",
            "an arm has no derivation",
        )?;
        for ((tg, body), arm) in arms.cases.iter().zip(ads) {
            let payload = Scheme::mono(tag_payload(at.w, at.ts, *tg));
            let t = self.binder("VA_cons", arm.x, payload, |s| s.infer(d, body, &arm.body))?;
            ensure(
                t == *at.result,
                "VA_cons",
                "the arm's type is not the match's",
            )?;
        }
        match (&arms.default, default) {
            (None, None) => Ok(()),
            (Some(e), Some(dv)) => {
                let t = self.infer(d, e, dv)?;
                ensure(
                    t == *at.result,
                    "VA_else",
                    "the else's type is not the match's",
                )
            }
            _ => fail("V_Match", "the else and its derivation disagree"),
        }
    }
}

/// Verifies `cert`: the host names are at host types and distinct, the term is closed over them,
/// and the derivation concludes the certificate's type in the context of the host names.
pub fn check(cert: &Cert) -> Result<(), CertError> {
    let mut checker = Checker {
        ctx: Ctx::default(),
        scope: Vec::new(),
    };
    for (x, t) in &cert.host {
        ensure(host_ty(t), "host", "a host name is not at a host type")?;
        ensure(
            checker.ctx.push(*x, Scheme::mono(t.clone())),
            "host",
            "a host name repeats",
        )?;
    }
    let names = |a: Atom| checker.ctx.index.contains_key(&a);
    ensure(
        cert.exp.closed_over(0, &names),
        "program",
        "the term is not closed over the host names",
    )?;
    let t = checker.infer(&Denv::default(), &cert.exp, &cert.deriv)?;
    ensure(
        t == cert.ty,
        "program",
        "the derivation concludes another type",
    )
}
