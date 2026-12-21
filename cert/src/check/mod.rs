//! The certificate checker: `check` follows `vtyping` rule for rule, and is verified against
//! `spec/` where it says so. A derivation node is read against the term node it types, the
//! conclusion type of each premise is computed and compared with the shape the rule expects, and
//! the rule's side conditions are decided. `typing` quantifies over every fresh atom for a binder
//! where `vtyping` opens at the one atom the certificate names; a bound variable is resolved
//! through the stack of those atoms, which is the same as opening the body there (`bridge::op`).
//!
//! `infer` is proved sound: whenever it returns a type, the judgement has a derivation in
//! `spec::valid`.

use crate::cert::{ArmDeriv, Cert, CertError, Deriv, Rule};
use crate::env::*;
use crate::syntax::*;
use crate::trusted::*;
#[cfg(verus_keep_ghost)]
use crate::{bridge::*, spec, view::*};
use std::collections::BTreeSet;
use std::sync::Arc;
use vstd::prelude::*;

mod ctx;
mod inst;
mod records;
mod tags;

pub use ctx::Ctx;
use inst::*;

verus! {

pub type Res<T> = Result<T, CertError>;

#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(dead_code)]
pub struct ExCertError(CertError);

#[verifier::external_body]
pub(super) fn fail<T>(rule: Rule, why: &'static str) -> (r: Res<T>)
    ensures
        r is Err,
{
    Err(CertError { rule, why })
}

pub(super) fn ensure(ok: bool, rule: Rule, why: &'static str) -> (r: Res<()>)
    ensures
        r is Ok ==> ok,
{
    if ok {
        Ok(())
    } else {
        fail(rule, why)
    }
}

pub struct Checker {
    pub ctx: Ctx,
    /// The atoms the enclosing binders opened at, innermost last.
    pub scope: Vec<Atom>,
    /// The free names the term may mention beyond its binders: the host names.
    pub hosts: Ghost<Set<nat>>,
}

impl Checker {
    pub open spec fn sc(&self) -> Seq<nat> {
        self.scope@.map_values(|a: u32| a as nat)
    }

    /// The context has no repeated name, and holds every host name and every binder's atom.
    pub open spec fn inv(&self) -> bool {
        &&& spec::uniq(self.ctx@)
        &&& self.hosts@.subset_of(spec::dom(self.ctx@))
        &&& forall|i: int| 0 <= i < self.scope@.len() ==> spec::dom(self.ctx@).contains(self.sc()[i])
    }

    /// The atom a variable term stands for: a free name, or the binder an index reaches.
    pub(super) fn atom_of(&self, e: &Exp, rule: Rule) -> (r: Res<Atom>)
        requires
            closed(e@, self.scope.len() as nat, self.hosts@),
        ensures
            r is Ok ==> op(e@, 0, self.sc()) == spec::SExp::Fvar(r->Ok_0 as nat),
    {
        match e {
            Exp::Fvar(a) => Ok(*a),
            Exp::Bvar(i) => {
                if (*i as usize) < self.scope.len() {
                    let at = self.scope.len() - 1 - *i as usize;
                    Ok(self.scope[at])
                } else {
                    fail(rule, "a bound variable has no binder")
                }
            },
            _ => fail(rule, "not a variable"),
        }
    }

    /// Opens a binder at `x`: the premise `x notin dom G` and the opening of the body at `x`.
    pub(super) fn enter(&mut self, rule: Rule, x: Atom, s: Scheme) -> (r: Res<()>)
        requires
            old(self).inv(),
        ensures
            final(self).hosts == old(self).hosts,
            match r {
                Ok(_) => {
                    &&& final(self).ctx@ == spec::cons_ctx(x as nat, s@, old(self).ctx@)
                    &&& final(self).sc() == old(self).sc().push(x as nat)
                    &&& final(self).scope@ == old(self).scope@.push(x)
                    &&& final(self).scope.len() == old(self).scope.len() + 1
                    &&& !spec::dom(old(self).ctx@).contains(x as nat)
                    &&& final(self).inv()
                },
                Err(_) => final(self).ctx@ == old(self).ctx@ && final(self).scope@ == old(self).scope@,
            },
    {
        let ghost g = self.ctx@;
        let ghost sc0 = self.sc();
        if !self.ctx.push(x, s) {
            return fail(rule, "the binder's atom is not fresh");
        }
        self.scope.push(x);
        proof {
            lemma_dom_cons(x as nat, s@, g);
            lemma_uniq_cons(x as nat, s@, g);
            assert(self.sc() =~= sc0.push(x as nat));
            assert forall|i: int| 0 <= i < self.scope@.len() implies spec::dom(self.ctx@).contains(
                #[trigger] self.sc()[i],
            ) by {
                if i < sc0.len() {
                    assert(self.sc()[i] == sc0[i]);
                }
            }
        }
        Ok(())
    }

    pub(super) fn leave(&mut self)
        requires
            old(self).ctx@.len() > 0,
            old(self).scope.len() > 0,
        ensures
            final(self).hosts == old(self).hosts,
            final(self).ctx@ == old(self).ctx@.drop_first(),
            final(self).scope@ == old(self).scope@.drop_last(),
    {
        self.ctx.pop();
        let _ = self.scope.pop();
    }

    /// The variables of `t` that are free in neither `pin` nor the context.
    pub(super) fn quantified(&self, t: &Typ, pin: Option<&Typ>) -> (r: (BTreeSet<Atom>, BTreeSet<Atom>))
        ensures
            match pin {
                Some(tm) => {
                    &&& nat_set(r.0@) == spec::ftv_typ(t@).difference(
                        spec::ftv_ctx(spec::pin_ctx(tm@, self.ctx@)),
                    )
                    &&& nat_set(r.1@) == spec::frv_typ(t@).difference(
                        spec::frv_ctx(spec::pin_ctx(tm@, self.ctx@)),
                    )
                },
                None => {
                    &&& nat_set(r.0@) == spec::ftv_typ(t@).difference(spec::ftv_ctx(self.ctx@))
                    &&& nat_set(r.1@) == spec::frv_typ(t@).difference(spec::frv_ctx(self.ctx@))
                },
            },
    {
        let mut vars_t = set_new();
        let mut vars_r = set_new();
        ftv_typ(t, &mut vars_t);
        frv_typ(t, &mut vars_r);
        let mut bound_t = self.ctx.ftv();
        let mut bound_r = self.ctx.frv();
        let ghost ctx_t = bound_t@;
        let ghost ctx_r = bound_r@;
        if let Some(pin) = pin {
            ftv_typ(pin, &mut bound_t);
            frv_typ(pin, &mut bound_r);
            proof {
                lemma_pin_ctx(pin@, self.ctx@);
            }
        }
        let mut vt = set_new();
        let mut vr = set_new();
        set_add_minus(&mut vt, &vars_t, &bound_t);
        set_add_minus(&mut vr, &vars_r, &bound_r);
        proof {
            lemma_nat_set_empty();
            lemma_nat_set_union(Set::<u32>::empty(), vars_t@.difference(bound_t@));
            lemma_nat_set_union(Set::<u32>::empty(), vars_r@.difference(bound_r@));
            lemma_nat_set_difference(vars_t@, bound_t@);
            lemma_nat_set_difference(vars_r@, bound_r@);
            assert(nat_set(vars_t@) =~= spec::ftv_typ(t@));
            assert(nat_set(vars_r@) =~= spec::frv_typ(t@));
            assert(nat_set(vt@) =~= nat_set(vars_t@).difference(nat_set(bound_t@)));
            assert(nat_set(vr@) =~= nat_set(vars_r@).difference(nat_set(bound_r@)));
        }
        (vt, vr)
    }

    /// `vtyping` for a body under one binder: opens it at `x` with scheme `s`, derives the body's
    /// type there, and restores the context.
    // `owner` and `dvo` appear only in the termination measure, which the plain build erases.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub(super) fn infer_under(
        &mut self,
        rule: Rule,
        d: &Denv,
        owner: &Exp,
        dvo: &Deriv,
        x: Atom,
        s: Scheme,
        body: &Exp,
        bd: &Deriv,
    ) -> (r: Res<Typ>)
        requires
            old(self).inv(),
            decreases_to!(*owner => *body),
            decreases_to!(*dvo => *bd),
            closed(body@, old(self).scope.len() as nat + 1, old(self).hosts@),
        ensures
            final(self).hosts == old(self).hosts,
            final(self).ctx@ == old(self).ctx@,
            final(self).scope@ == old(self).scope@,
            r is Ok ==> !spec::dom(old(self).ctx@).contains(x as nat),
            r is Ok ==> derivable(
                d@,
                spec::cons_ctx(x as nat, s@, old(self).ctx@),
                op(body@, 0, old(self).sc().push(x as nat)),
                r->Ok_0@,
            ),
        decreases *owner, *dvo, 0nat,
    {
        let ghost g = self.ctx@;
        let ghost scv = self.scope@;
        let ghost sv = s@;
        self.enter(rule, x, s)?;
        let r = self.infer(d, body, bd);
        self.leave();
        proof {
            assert(spec::cons_ctx(x as nat, sv, g).drop_first() =~= g);
            assert(scv.push(x).drop_last() =~= scv);
        }
        r
    }

    /// `vtyping`: the type of `e` at `dv` in the context, if `dv` derives it.
    pub fn infer(&mut self, d: &Denv, e: &Exp, dv: &Deriv) -> (r: Res<Typ>)
        requires
            old(self).inv(),
            closed(e@, old(self).scope.len() as nat, old(self).hosts@),
        ensures
            final(self).hosts == old(self).hosts,
            final(self).ctx@ == old(self).ctx@,
            final(self).scope@ == old(self).scope@,
            r is Ok ==> derivable(d@, final(self).ctx@, op(e@, 0, final(self).sc()), r->Ok_0@),
        decreases e, dv, 3nat, 0nat,
    {
        match (e, dv) {
            (_, Deriv::Conv { to: target, inner: sub }) => {
                let t = self.infer(d, e, sub)?;
                ensure(teq_d(d, &t, target), Rule::Conv, "the types are not convertible")?;
                proof {
                    lemma_conv(d@, self.ctx@, op(e@, 0, self.sc()), t@, (*target)@);
                }
                Ok(target.clone())
            },
            (Exp::Bvar(_) | Exp::Fvar(_), Deriv::Var { cs, cr }) => {
                let x = self.atom_of(e, Rule::Var)?;
                let Some(s) = self.ctx.get(x) else {
                    return fail(Rule::Var, "the name is not bound");
                };
                ensure(
                    vinst(d, &s, cs, cr),
                    Rule::Var,
                    "the instantiation is not one of the scheme",
                )?;
                let t = ap_typ(cs, cr, &s.body);
                proof {
                    lemma_var(
                        d@,
                        self.ctx@,
                        x as nat,
                        (*s)@,
                        inst_view(cs@),
                        rinst_view(cr@),
                    );
                }
                Ok(t)
            },
            (Exp::Num(_), Deriv::Num(t)) => {
                ensure(
                    sat(d, Sort::Literal, t),
                    Rule::Num,
                    "the type is not a Literal",
                )?;
                proof {
                    lemma_const(
                        d@,
                        self.ctx@,
                        op(e@, 0, self.sc()),
                        t@,
                        spec::Deriv::V_Num,
                    );
                }
                Ok(t.clone())
            },
            (Exp::ToFloat(e1), Deriv::ToFloat(d1)) => {
                let a = self.infer(d, e1, d1)?;
                ensure(
                    sat(d, Sort::Literal, &a),
                    Rule::ToFloat,
                    "the operand is not a Literal",
                )?;
                proof {
                    lemma_to_float(d@, self.ctx@, op(exp_view(**e1), 0, self.sc()), a@);
                }
                Ok(Typ::Float)
            },
            (Exp::Bin(a, o, b), Deriv::Bin(ad, bd)) => {
                let ta = self.infer(d, a, ad)?;
                let tb = self.infer(d, b, bd)?;
                match bin_sig(d, *o, &ta, &tb) {
                    Some(r) => {
                        proof {
                            let sc = self.sc();
                            lemma_bin(
                                d@,
                                self.ctx@,
                                op(exp_view(**a), 0, sc),
                                op(exp_view(**b), 0, sc),
                                o@,
                                ta@,
                                tb@,
                                r@,
                            );
                        }
                        Ok(r)
                    },
                    None => fail(Rule::Bin, "no signature of the operator fits"),
                }
            },
            (Exp::Dec, Deriv::Dec) => {
                proof {
                    lemma_const(
                        d@,
                        self.ctx@,
                        op(e@, 0, self.sc()),
                        spec::STyp::Float,
                        spec::Deriv::V_Dec,
                    );
                }
                Ok(Typ::Float)
            },
            (Exp::True, Deriv::True) => {
                proof {
                    lemma_const(
                        d@,
                        self.ctx@,
                        op(e@, 0, self.sc()),
                        spec::STyp::Bool,
                        spec::Deriv::V_True,
                    );
                }
                Ok(Typ::Bool)
            },
            (Exp::False, Deriv::False) => {
                proof {
                    lemma_const(
                        d@,
                        self.ctx@,
                        op(e@, 0, self.sc()),
                        spec::STyp::Bool,
                        spec::Deriv::V_False,
                    );
                }
                Ok(Typ::Bool)
            },
            (Exp::Unit, Deriv::Unit) => {
                proof {
                    lemma_const(
                        d@,
                        self.ctx@,
                        op(e@, 0, self.sc()),
                        spec::STyp::Unit,
                        spec::Deriv::V_Unit,
                    );
                }
                Ok(Typ::Unit)
            },
            (Exp::Str(_), Deriv::Str) => {
                proof {
                    lemma_const(
                        d@,
                        self.ctx@,
                        op(e@, 0, self.sc()),
                        spec::STyp::String,
                        spec::Deriv::V_Str,
                    );
                }
                Ok(Typ::String)
            },
            (Exp::Abs(body), Deriv::Abs { x, t1, body: bd }) => {
                let ghost g = self.ctx@;
                let ghost sc = self.sc();
                let ghost scv = self.scope@;
                let ghost hosts = self.hosts@;
                let t2 = self.infer_under(Rule::Abs, d, e, dv, *x, Scheme::mono(t1.clone()), body, bd)?;
                proof {
                    let b = exp_view(**body);
                    lemma_open_op(b, 0, sc, *x as nat);
                    lemma_fresh_binder(b, 1, g, sc, hosts, *x as nat);
                    lemma_abs(d@, g, op(b, 1, sc), t1@, t2@, *x as nat);
                }
                Ok(Typ::arrow(t1.clone(), t2))
            },
            (Exp::App(f, a), Deriv::App(fd, ad)) => {
                let tf = self.infer(d, f, fd)?;
                let ghost tfv = tf@;
                let Typ::Arrow(t1, t2) = tf else {
                    return fail(Rule::App, "the callee is not a function");
                };
                let arg = self.infer(d, a, ad)?;
                ensure(
                    arg.same(&t1),
                    Rule::App,
                    "the argument's type is not the parameter's",
                )?;
                proof {
                    let sc = self.sc();
                    lemma_app(
                        d@,
                        self.ctx@,
                        op(exp_view(**f), 0, sc),
                        op(exp_view(**a), 0, sc),
                        (*t1)@,
                        (*t2)@,
                    );
                }
                Ok((*t2).clone())
            },
            (Exp::Ite(c, a, b), Deriv::If(cd, ad, bd)) => {
                let tc = self.infer(d, c, cd)?;
                ensure(tc.same(&Typ::Bool), Rule::If, "the condition is not a Bool")?;
                let ta = self.infer(d, a, ad)?;
                let tb = self.infer(d, b, bd)?;
                ensure(ta.same(&tb), Rule::If, "the branches differ")?;
                proof {
                    let sc = self.sc();
                    lemma_if(
                        d@,
                        self.ctx@,
                        op(exp_view(**c), 0, sc),
                        op(exp_view(**a), 0, sc),
                        op(exp_view(**b), 0, sc),
                        ta@,
                    );
                }
                Ok(ta)
            },
            (Exp::Let(e1, e2), Deriv::LetMono { x, value, body }) => {
                let ghost g = self.ctx@;
                let ghost sc = self.sc();
                let ghost scv = self.scope@;
                let ghost hosts = self.hosts@;
                let t1 = self.infer(d, e1, value)?;
                let t = self.infer_under(Rule::LetMono, d, e, dv, *x, Scheme::mono(t1.clone()), e2, body)?;
                proof {
                    let b = exp_view(**e2);
                    lemma_open_op(b, 0, sc, *x as nat);
                    lemma_fresh_binder(b, 1, g, sc, hosts, *x as nat);
                    lemma_let_mono(
                        d@,
                        g,
                        op(exp_view(**e1), 0, sc),
                        op(b, 1, sc),
                        t1@,
                        t@,
                        *x as nat,
                    );
                }
                Ok(t)
            },
            (Exp::Let(e1, e2), Deriv::Let { t1, tm, ks, rks, x, value, body }) => {
                let ghost g = self.ctx@;
                let ghost sc = self.sc();
                let ghost scv = self.scope@;
                let ghost hosts = self.hosts@;
                ensure(is_gen_value(e1), Rule::Let, "the bound term is not a value")?;
                let (vt, vr) = self.quantified(t1, Some(tm));
                ensure(lit_pinned(e1, &vt, ks), Rule::Let, "a quantified variable is Literal")?;
                let inner = gen_env(d, &vt, &vr, ks, rks);
                let got = self.infer(&inner, e1, value)?;
                ensure(
                    got.same(t1),
                    Rule::Let,
                    "the bound term's type is not the one generalized",
                )?;
                let scheme = generalize(vt, vr, t1.clone(), ks, rks);
                let ghost sch = scheme@;
                let t = self.infer_under(Rule::Let, d, e, dv, *x, scheme, e2, body)?;
                proof {
                    let b = exp_view(**e2);
                    lemma_open_op(b, 0, sc, *x as nat);
                    lemma_fresh_binder(b, 1, g, sc, hosts, *x as nat);
                    lemma_gen_value_op(exp_view(**e1), 0, sc);
                    lemma_pin_ctx(tm@, g);
                    lemma_let_gen(
                        d@,
                        g,
                        op(exp_view(**e1), 0, sc),
                        op(b, 1, sc),
                        t1@,
                        tm@,
                        t@,
                        sch.tq,
                        sch.rq,
                        sch.sk,
                        sch.rk,
                        *x as nat,
                    );
                }
                Ok(t)
            },
            (Exp::Letrec(..), Deriv::Letrec { .. })
            | (Exp::Rec(_), Deriv::Record(_))
            | (Exp::Proj(..), Deriv::Proj(_))
            | (Exp::Spread(..), Deriv::Spread(..))
            | (Exp::Spread(..), Deriv::SpreadL(..))
            | (Exp::Restrict(..), Deriv::Restrict(_)) => self.infer_records(d, e, dv),
            (Exp::Con(..), Deriv::Con { .. }) | (Exp::Match(..), Deriv::Match { .. }) => {
                self.infer_tags(d, e, dv)
            },
            (Exp::Rec(_), Deriv::Obj { .. })
            | (Exp::Fold(_), Deriv::Fold { .. })
            | (Exp::Unfold(_), Deriv::Unfold { .. }) => self.infer_objects(d, e, dv),
            _ => fail(Rule::Vtyping, "the derivation does not fit the term"),
        }
    }
}

/// Verifies `cert`: the host names are at host types and distinct, the term is closed over them,
/// and the derivation concludes the certificate's type in the context of the host names.
pub fn check(cert: &Cert) -> (r: Result<(), CertError>)
    ensures
        r is Ok ==> derivable(
            spec::d_any(),
            host_ctx(host_view(cert.host@), cert.host.len() as nat),
            cert.exp@,
            cert.ty@,
        ),
{
    let mut checker = Checker { ctx: Ctx::new(), scope: Vec::new(), hosts: Ghost(Set::empty()) };
    let mut names: Vec<Atom> = Vec::new();
    let ghost hv = host_view(cert.host@);
    let mut i = 0;
    while i < cert.host.len()
        invariant
            i <= cert.host.len(),
            names.len() == i,
            checker.ctx@ == host_ctx(hv, i as nat),
            spec::uniq(checker.ctx@),
            forall|j: int| 0 <= j < i ==> spec::dom(checker.ctx@).contains(#[trigger] names@[j] as nat),
            hv == host_view(cert.host@),
            checker.scope@.len() == 0,
        decreases cert.host.len() - i,
    {
        let (x, s) = &cert.host[i];
        ensure(host_scheme_ok(s), Rule::Host, "a host name is not at a host type")?;
        let ghost g = checker.ctx@;
        let ghost names0 = names@;
        ensure(
            checker.ctx.push(
                *x,
                generalize(set_clone(&s.tq), set_clone(&s.rq), s.body.clone(), &s.sk, &s.rk),
            ),
            Rule::Host,
            "a host name repeats",
        )?;
        names.push(*x);
        proof {
            lemma_dom_cons(*x as nat, s@, g);
            lemma_uniq_cons(*x as nat, s@, g);
            assert(hv[i as int] == (*x, s@));
            assert(names@ == names0.push(*x));
            assert forall|j: int| 0 <= j < i + 1 implies spec::dom(checker.ctx@).contains(
                #[trigger] names@[j] as nat,
            ) by {
                if j < i {
                    assert(names@[j] == names0[j]);
                }
            }
        }
        i += 1;
    }
    checker.hosts = Ghost(atoms(names@));
    proof {
        broadcast use Seq::to_set_ensures;

        assert forall|a: nat| atoms(names@).contains(a) implies spec::dom(checker.ctx@).contains(a) by {
            let m = Seq::new(names@.len(), |k: int| names@[k] as nat);
            assert(m.contains(a));
            let k = choose|k: int| 0 <= k < m.len() && m[k] == a;
            assert(spec::dom(checker.ctx@).contains(names@[k] as nat));
        }
        assert(checker.scope@ =~= Seq::<u32>::empty());
    }
    ensure(
        cert.exp.closed_over(0, &names),
        Rule::Program,
        "the term is not closed over the host names",
    )?;
    let d0 = Denv::new();
    let t = checker.infer(&d0, &cert.exp, &cert.deriv)?;
    ensure(
        t.same(&cert.ty),
        Rule::Program,
        "the derivation concludes another type",
    )?;
    proof {
        assert(checker.sc() =~= Seq::<nat>::empty());
        lemma_op_empty(cert.exp@, 0);
    }
    Ok(())
}

/// `lit_pinned e V k`: unless the term is a function or a numeral, no quantified variable has
/// the sort `Literal`.
pub(super) fn lit_pinned(e: &Exp, vt: &BTreeSet<Atom>, ks: &CSort) -> (r: bool)
    ensures
        r ==> spec::lit_pinned(e@, nat_set(vt@), csort_view(ks@)),
{
    if let_open(e) {
        return true;
    }
    let items = set_items(vt);
    let mut i = 0;
    while i < items.len()
        invariant
            i <= items.len(),
            forall|j: int|
                0 <= j < i ==> spec::sortfn_of(csort_view(ks@), #[trigger] items@[j] as nat)
                    != spec::Sort::Literal,
        decreases items.len() - i,
    {
        if sortfn(ks, items[i]).is(Sort::Literal) {
            return false;
        }
        i += 1;
    }
    proof {
        broadcast use Set::lemma_map_contains;

        assert forall|a: nat| nat_set(vt@).contains(a) implies spec::sortfn_of(
            csort_view(ks@),
            a,
        ) != spec::Sort::Literal by {
            let x = choose|x: u32| vt@.contains(x) && x as nat == a;
            assert(items@.contains(x));
            let j = choose|j: int| 0 <= j < items@.len() && items@[j] == x;
        }
    }
    true
}

#[verifier::external_body]
pub(super) fn host_scheme_ok(s: &Scheme) -> bool {
    host_scheme(s)
}

} // verus!
