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
use crate::table::*;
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

pub use ctx::{Ctx, Poly};
use inst::*;
pub use inst::{first_row, first_typ};

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(dead_code)]
pub struct ExCertError(CertError);

#[verifier::external_body]
pub(crate) fn fail<T>(rule: Rule, why: &'static str) -> (r: Res<T>)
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
    pub tab: Table,
    /// How many numbers the certificate lists: it may name no other.
    pub listed: usize,
}

impl Checker {
    pub open spec fn sc(&self) -> Seq<nat> {
        self.scope@.map_values(|a: u32| a as nat)
    }

    /// The typing context.
    pub open spec fn g(&self) -> spec::Ctx {
        self.ctx.gamma(self.tab.nodes@)
    }

    /// The context has no repeated name, and holds every host name and every binder's atom.
    pub open spec fn inv(&self) -> bool {
        &&& self.tab.wf()
        &&& self.ctx.wf(self.tab.nodes@)
        &&& spec::uniq(self.g())
        &&& self.hosts@.subset_of(spec::dom(self.g()))
        &&& forall|i: int| 0 <= i < self.scope@.len() ==> spec::dom(self.g()).contains(self.sc()[i])
    }

    /// `self` is `old` after some rules: the same context over a table that has only grown.
    pub open spec fn after(&self, old: &Checker) -> bool {
        &&& self.inv()
        &&& self.hosts == old.hosts
        &&& self.listed == old.listed
        &&& self.scope@ == old.scope@
        &&& self.g() == old.g()
        &&& self.tab.grows(&old.tab)
    }

    /// The type of number `i`.
    pub open spec fn typ(&self, i: Id) -> spec::STyp {
        self.tab.typ(i)
    }

    pub open spec fn row(&self, i: Id) -> spec::SRow {
        self.tab.row(i)
    }

    /// What holds of a checker whose table alone has changed, and only grown.
    pub proof fn lemma_table_grew(&self, old: &Checker)
        requires
            old.inv(),
            self.ctx == old.ctx,
            self.scope == old.scope,
            self.hosts == old.hosts,
            self.listed == old.listed,
            self.tab.wf(),
            self.tab.grows(&old.tab),
        ensures
            self.after(old),
    {
        old.ctx.lemma_grown(old.tab.nodes@, self.tab.nodes@);
        assert(self.sc() == old.sc());
    }

    /// The certificate names a listed type.
    pub(super) fn listed_typ(&self, rule: Rule, i: Id) -> (r: Res<()>)
        requires
            self.inv(),
        ensures
            r is Ok ==> self.tab.is_typ(i) && i < self.listed,
    {
        ensure((i as usize) < self.listed && self.tab.has_typ(i), rule, "a number names no listed type")
    }

    pub(super) fn listed_row(&self, rule: Rule, i: Id) -> (r: Res<()>)
        requires
            self.inv(),
        ensures
            r is Ok ==> self.tab.is_row(i),
    {
        ensure((i as usize) < self.listed && self.tab.has_row(i), rule, "a number names no listed row")
    }

    pub(super) fn listed_typs(&self, rule: Rule, ts: &Vec<Id>) -> (r: Res<()>)
        requires
            self.inv(),
        ensures
            r is Ok ==> typs_ok(self.tab.nodes@, ts@),
    {
        let mut i = 0;
        while i < ts.len()
            invariant
                i <= ts.len(),
                self.inv(),
                forall|j: int| 0 <= j < i ==> typ_ok(self.tab.nodes@, #[trigger] ts@[j]),
            decreases ts.len() - i,
        {
            self.listed_typ(rule, ts[i])?;
            i += 1;
        }
        Ok(())
    }

    pub(super) fn listed_insts(&self, rule: Rule, cs: &Vec<(Atom, Id)>, cr: &Vec<(Atom, Id)>) -> (r: Res<()>)
        requires
            self.inv(),
        ensures
            r is Ok ==> insts_ok(self.tab.nodes@, cs@) && rinsts_ok(self.tab.nodes@, cr@),
    {
        let mut i = 0;
        while i < cs.len()
            invariant
                i <= cs.len(),
                self.inv(),
                forall|j: int| 0 <= j < i ==> typ_ok(self.tab.nodes@, #[trigger] cs@[j].1),
            decreases cs.len() - i,
        {
            self.listed_typ(rule, cs[i].1)?;
            i += 1;
        }
        let mut i = 0;
        while i < cr.len()
            invariant
                i <= cr.len(),
                self.inv(),
                insts_ok(self.tab.nodes@, cs@),
                forall|j: int| 0 <= j < i ==> row_ok(self.tab.nodes@, #[trigger] cr@[j].1),
            decreases cr.len() - i,
        {
            self.listed_row(rule, cr[i].1)?;
            i += 1;
        }
        Ok(())
    }

    /// The number of `node`, whose parts the table holds.
    pub(super) fn make(&mut self, node: Node) -> (r: Res<Id>)
        requires
            old(self).inv(),
            parts_ok(old(self).tab.nodes@, node),
        ensures
            final(self).after(old(self)),
            r is Ok ==> {
                &&& !is_row(node) ==> final(self).tab.is_typ(r->Ok_0) && final(self).typ(r->Ok_0)
                    == node_typ(old(self).tab.nodes@, node)
                &&& is_row(node) ==> final(self).tab.is_row(r->Ok_0) && final(self).row(r->Ok_0)
                    == node_row(old(self).tab.nodes@, node)
            },
    {
        let r = self.tab.intern(node);
        proof {
            self.lemma_table_grew(old(self));
        }
        r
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
    pub(super) fn enter(&mut self, rule: Rule, x: Atom, s: Poly) -> (r: Res<()>)
        requires
            old(self).inv(),
            old(self).tab.is_typ(s.body),
        ensures
            final(self).hosts == old(self).hosts,
            final(self).listed == old(self).listed,
            final(self).tab == old(self).tab,
            match r {
                Ok(_) => {
                    &&& final(self).g() == spec::cons_ctx(
                        x as nat,
                        s.read(old(self).tab.nodes@),
                        old(self).g(),
                    )
                    &&& final(self).sc() == old(self).sc().push(x as nat)
                    &&& final(self).scope@ == old(self).scope@.push(x)
                    &&& final(self).scope.len() == old(self).scope.len() + 1
                    &&& !spec::dom(old(self).g()).contains(x as nat)
                    &&& final(self).inv()
                },
                Err(_) => final(self).inv() && final(self).g() == old(self).g() && final(self).scope@
                    == old(self).scope@,
            },
    {
        let ghost g = self.g();
        let ghost sc0 = self.sc();
        let ghost sv = s.read(self.tab.nodes@);
        if !self.ctx.push(x, s, &self.tab) {
            return fail(rule, "the binder's atom is not fresh");
        }
        self.scope.push(x);
        proof {
            lemma_dom_cons(x as nat, sv, g);
            lemma_uniq_cons(x as nat, sv, g);
            assert(self.sc() =~= sc0.push(x as nat));
            assert forall|i: int| 0 <= i < self.scope@.len() implies spec::dom(self.g()).contains(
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
            old(self).tab.wf(),
            old(self).ctx.wf(old(self).tab.nodes@),
            old(self).g().len() > 0,
            old(self).scope.len() > 0,
        ensures
            final(self).hosts == old(self).hosts,
            final(self).listed == old(self).listed,
            final(self).tab == old(self).tab,
            final(self).ctx.wf(final(self).tab.nodes@),
            final(self).g() == old(self).g().drop_first(),
            final(self).scope@ == old(self).scope@.drop_last(),
    {
        self.ctx.pop(Ghost(self.tab.nodes@));
        let _ = self.scope.pop();
    }

    /// The variables of `t` that are free in neither `pin` nor the context.
    pub(super) fn quantified(&self, t: Id, pin: Option<Id>) -> (r: (BTreeSet<Atom>, BTreeSet<Atom>))
        requires
            self.inv(),
            self.tab.is_typ(t),
            pin is Some ==> self.tab.is_typ(pin->Some_0),
        ensures
            match pin {
                Some(tm) => {
                    &&& nat_set(r.0@) == spec::ftv_typ(self.typ(t)).difference(
                        spec::ftv_ctx(spec::pin_ctx(self.typ(tm), self.g())),
                    )
                    &&& nat_set(r.1@) == spec::frv_typ(self.typ(t)).difference(
                        spec::frv_ctx(spec::pin_ctx(self.typ(tm), self.g())),
                    )
                },
                None => {
                    &&& nat_set(r.0@) == spec::ftv_typ(self.typ(t)).difference(
                        spec::ftv_ctx(self.g()),
                    )
                    &&& nat_set(r.1@) == spec::frv_typ(self.typ(t)).difference(
                        spec::frv_ctx(self.g()),
                    )
                },
            },
    {
        let ghost n = self.tab.nodes@;
        let mut vars_t = set_new();
        let mut vars_r = set_new();
        proof {
            lemma_nat_set_empty();
        }
        let mut seen = PairMap::new();
        self.tab.free(false, t, &mut vars_t, &mut seen);
        let mut seen = PairMap::new();
        self.tab.free(true, t, &mut vars_r, &mut seen);
        let mut bound_t = self.ctx.ftv(Ghost(n));
        let mut bound_r = self.ctx.frv(Ghost(n));
        let ghost ctx_t = bound_t@;
        let ghost ctx_r = bound_r@;
        if let Some(pin) = pin {
            let mut seen = PairMap::new();
            self.tab.free(false, pin, &mut bound_t, &mut seen);
            let mut seen = PairMap::new();
            self.tab.free(true, pin, &mut bound_r, &mut seen);
            proof {
                lemma_pin_ctx(self.typ(pin), self.g());
            }
        }
        let mut vt = set_new();
        let mut vr = set_new();
        set_add_minus(&mut vt, &vars_t, &bound_t);
        set_add_minus(&mut vr, &vars_r, &bound_r);
        proof {
            lemma_nat_set_union(Set::<u32>::empty(), vars_t@.difference(bound_t@));
            lemma_nat_set_union(Set::<u32>::empty(), vars_r@.difference(bound_r@));
            lemma_nat_set_difference(vars_t@, bound_t@);
            lemma_nat_set_difference(vars_r@, bound_r@);
            assert(nat_set(vars_t@) =~= spec::ftv_typ(self.typ(t)));
            assert(nat_set(vars_r@) =~= spec::frv_typ(self.typ(t)));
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
        s: Poly,
        body: &Exp,
        bd: &Deriv,
    ) -> (r: Res<Id>)
        requires
            old(self).inv(),
            old(self).tab.is_typ(s.body),
            decreases_to!(*owner => *body),
            decreases_to!(*dvo => *bd),
            closed(body@, old(self).scope.len() as nat + 1, old(self).hosts@),
        ensures
            final(self).after(old(self)),
            r is Ok ==> !spec::dom(old(self).g()).contains(x as nat),
            r is Ok ==> final(self).tab.is_typ(r->Ok_0),
            r is Ok ==> derivable(
                d@,
                spec::cons_ctx(x as nat, s.read(old(self).tab.nodes@), old(self).g()),
                op(body@, 0, old(self).sc().push(x as nat)),
                final(self).typ(r->Ok_0),
            ),
        decreases *owner, *dvo, 0nat,
    {
        broadcast use group_table;

        let ghost g = self.g();
        let ghost n0 = self.tab.nodes@;
        let ghost scv = self.scope@;
        let ghost sv = s.read(self.tab.nodes@);
        self.enter(rule, x, s)?;
        let ghost inside = *self;
        let r = self.infer(d, body, bd);
        proof {
            assert(self.g() == inside.g());
            assert(self.g().len() > 0);
        }
        self.leave();
        proof {
            assert(spec::cons_ctx(x as nat, sv, g).drop_first() =~= g);
            assert(scv.push(x).drop_last() =~= scv);
            old(self).ctx.lemma_grown(n0, self.tab.nodes@);
            assert(self.sc() == old(self).sc());
        }
        r
    }

    /// `vtyping`: the type of `e` at `dv` in the context, if `dv` derives it.
    pub fn infer(&mut self, d: &Denv, e: &Exp, dv: &Deriv) -> (r: Res<Id>)
        requires
            old(self).inv(),
            closed(e@, old(self).scope.len() as nat, old(self).hosts@),
        ensures
            final(self).after(old(self)),
            r is Ok ==> final(self).tab.is_typ(r->Ok_0) && derivable(
                d@,
                final(self).g(),
                op(e@, 0, final(self).sc()),
                final(self).typ(r->Ok_0),
            ),
        decreases e, dv, 3nat, 0nat,
    {
        broadcast use group_table;

        match (e, dv) {
            (_, Deriv::Conv { to: target, inner: sub }) => {
                let t = self.infer(d, e, sub)?;
                let target = *target;
                self.listed_typ(Rule::Conv, target)?;
                let ghost mid = *self;
                let same = self.tab.teq_d(d, t, target);
                proof {
                    self.lemma_table_grew(&mid);
                }
                ensure(same?, Rule::Conv, "the types are not convertible")?;
                proof {
                    lemma_conv(d@, self.g(), op(e@, 0, self.sc()), self.typ(t), self.typ(target));
                }
                Ok(target)
            },
            (Exp::Bvar(_) | Exp::Fvar(_), Deriv::Var { cs, cr }) => {
                let x = self.atom_of(e, Rule::Var)?;
                let Some(s) = self.ctx.get(x, Ghost(self.tab.nodes@)) else {
                    return fail(Rule::Var, "the name is not bound");
                };
                self.listed_insts(Rule::Var, cs, cr)?;
                let ghost mid = *self;
                let ghost n = self.tab.nodes@;
                let ok = vinst(&mut self.tab, d, &s, cs, cr);
                proof {
                    self.lemma_table_grew(&mid);
                    lemma_insts_extends(n, self.tab.nodes@, cs@, cr@);
                    assert(self.tab.nodes@[s.body as int] == n[s.body as int]);
                    assert(s.read(self.tab.nodes@) == s.read(n));
                }
                ensure(ok?, Rule::Var, "the instantiation is not one of the scheme")?;
                let ghost mid2 = *self;
                let ghost n2 = self.tab.nodes@;
                let t = self.tab.ap(cs, cr, s.body);
                proof {
                    self.lemma_table_grew(&mid2);
                }
                let t = t?;
                proof {
                    lemma_var(
                        d@,
                        self.g(),
                        x as nat,
                        s.read(n),
                        insts(n, cs@),
                        rinsts(n, cr@),
                    );
                    lemma_insts_extends(n, n2, cs@, cr@);
                }
                Ok(t)
            },
            (Exp::Num(_), Deriv::Num(t)) => {
                let t = *t;
                self.listed_typ(Rule::Num, t)?;
                ensure(
                    self.tab.sat(d, Sort::Literal, t),
                    Rule::Num,
                    "the type is not a Literal",
                )?;
                proof {
                    lemma_const(
                        d@,
                        self.g(),
                        op(e@, 0, self.sc()),
                        self.typ(t),
                        spec::Deriv::V_Num,
                    );
                }
                Ok(t)
            },
            (Exp::ToFloat(e1), Deriv::ToFloat(d1)) => {
                let a = self.infer(d, e1, d1)?;
                ensure(
                    self.tab.sat(d, Sort::Literal, a),
                    Rule::ToFloat,
                    "the operand is not a Literal",
                )?;
                let ghost av = self.typ(a);
                let t = self.make(Node::Float)?;
                proof {
                    lemma_to_float(d@, self.g(), op(exp_view(**e1), 0, self.sc()), av);
                }
                Ok(t)
            },
            (Exp::Bin(a, o, b), Deriv::Bin(ad, bd)) => {
                let ta = self.infer(d, a, ad)?;
                let tb = self.infer(d, b, bd)?;
                let ghost mid = *self;
                let got = self.tab.bin_sig(d, *o, ta, tb);
                proof {
                    self.lemma_table_grew(&mid);
                }
                match got? {
                    Some(r) => {
                        proof {
                            let sc = self.sc();
                            lemma_bin(
                                d@,
                                self.g(),
                                op(exp_view(**a), 0, sc),
                                op(exp_view(**b), 0, sc),
                                o@,
                                mid.typ(ta),
                                mid.typ(tb),
                                self.typ(r),
                            );
                        }
                        Ok(r)
                    },
                    None => fail(Rule::Bin, "no signature of the operator fits"),
                }
            },
            (Exp::Dec, Deriv::Dec) => {
                let t = self.make(Node::Float)?;
                proof {
                    lemma_const(
                        d@,
                        self.g(),
                        op(e@, 0, self.sc()),
                        spec::STyp::Float,
                        spec::Deriv::V_Dec,
                    );
                }
                Ok(t)
            },
            (Exp::True, Deriv::True) => {
                let t = self.make(Node::Bool)?;
                proof {
                    lemma_const(
                        d@,
                        self.g(),
                        op(e@, 0, self.sc()),
                        spec::STyp::Bool,
                        spec::Deriv::V_True,
                    );
                }
                Ok(t)
            },
            (Exp::False, Deriv::False) => {
                let t = self.make(Node::Bool)?;
                proof {
                    lemma_const(
                        d@,
                        self.g(),
                        op(e@, 0, self.sc()),
                        spec::STyp::Bool,
                        spec::Deriv::V_False,
                    );
                }
                Ok(t)
            },
            (Exp::Unit, Deriv::Unit) => {
                let t = self.make(Node::Unit)?;
                proof {
                    lemma_const(
                        d@,
                        self.g(),
                        op(e@, 0, self.sc()),
                        spec::STyp::Unit,
                        spec::Deriv::V_Unit,
                    );
                }
                Ok(t)
            },
            (Exp::Str(_), Deriv::Str) => {
                let t = self.make(Node::String)?;
                proof {
                    lemma_const(
                        d@,
                        self.g(),
                        op(e@, 0, self.sc()),
                        spec::STyp::String,
                        spec::Deriv::V_Str,
                    );
                }
                Ok(t)
            },
            (Exp::Abs(body), Deriv::Abs { x, t1, body: bd }) => {
                let ghost g = self.g();
                let ghost sc = self.sc();
                let ghost scv = self.scope@;
                let ghost hosts = self.hosts@;
                let t1 = *t1;
                self.listed_typ(Rule::Abs, t1)?;
                let ghost t1v = self.typ(t1);
                let t2 = self.infer_under(Rule::Abs, d, e, dv, *x, Poly::mono(t1), body, bd)?;
                let ghost t2v = self.typ(t2);
                proof {
                    assert(self.tab.nodes@[t1 as int] == old(self).tab.nodes@[t1 as int]);
                }
                let t = self.make(Node::Arrow(t1, t2))?;
                proof {
                    let b = exp_view(**body);
                    lemma_open_op(b, 0, sc, *x as nat);
                    lemma_fresh_binder(b, 1, g, sc, hosts, *x as nat);
                    lemma_abs(d@, g, op(b, 1, sc), t1v, t2v, *x as nat);
                }
                Ok(t)
            },
            (Exp::App(f, a), Deriv::App(fd, ad)) => {
                let tf = self.infer(d, f, fd)?;
                let ghost tfv = self.typ(tf);
                let &Node::Arrow(t1, t2) = self.tab.node(tf) else {
                    return fail(Rule::App, "the callee is not a function");
                };
                let ghost t1v = self.typ(t1);
                let ghost t2v = self.typ(t2);
                let ghost mid = self.tab.nodes@;
                let arg = self.infer(d, a, ad)?;
                proof {
                    assert(self.tab.nodes@[t1 as int] == mid[t1 as int]);
                    assert(self.tab.nodes@[t2 as int] == mid[t2 as int]);
                }
                ensure(
                    self.tab.same(arg, t1),
                    Rule::App,
                    "the argument's type is not the parameter's",
                )?;
                proof {
                    let sc = self.sc();
                    lemma_app(
                        d@,
                        self.g(),
                        op(exp_view(**f), 0, sc),
                        op(exp_view(**a), 0, sc),
                        t1v,
                        t2v,
                    );
                }
                Ok(t2)
            },
            (Exp::Ite(c, a, b), Deriv::If(cd, ad, bd)) => {
                let tc = self.infer(d, c, cd)?;
                ensure(
                    matches!(self.tab.node(tc), Node::Bool),
                    Rule::If,
                    "the condition is not a Bool",
                )?;
                let ta = self.infer(d, a, ad)?;
                let tb = self.infer(d, b, bd)?;
                ensure(self.tab.same(ta, tb), Rule::If, "the branches differ")?;
                proof {
                    let sc = self.sc();
                    lemma_if(
                        d@,
                        self.g(),
                        op(exp_view(**c), 0, sc),
                        op(exp_view(**a), 0, sc),
                        op(exp_view(**b), 0, sc),
                        self.typ(ta),
                    );
                }
                Ok(ta)
            },
            (Exp::Let(e1, e2), Deriv::LetMono { x, value, body }) => {
                let ghost g = self.g();
                let ghost sc = self.sc();
                let ghost scv = self.scope@;
                let ghost hosts = self.hosts@;
                let t1 = self.infer(d, e1, value)?;
                let ghost t1v = self.typ(t1);
                let t = self.infer_under(Rule::LetMono, d, e, dv, *x, Poly::mono(t1), e2, body)?;
                proof {
                    let b = exp_view(**e2);
                    lemma_open_op(b, 0, sc, *x as nat);
                    lemma_fresh_binder(b, 1, g, sc, hosts, *x as nat);
                    lemma_let_mono(
                        d@,
                        g,
                        op(exp_view(**e1), 0, sc),
                        op(b, 1, sc),
                        t1v,
                        self.typ(t),
                        *x as nat,
                    );
                }
                Ok(t)
            },
            (Exp::Let(e1, e2), Deriv::Let { t1, tm, ks, rks, x, value, body }) => {
                let ghost g = self.g();
                let ghost sc = self.sc();
                let ghost scv = self.scope@;
                let ghost hosts = self.hosts@;
                let t1 = *t1;
                let tm = *tm;
                ensure(is_gen_value(e1), Rule::Let, "the bound term is not a value")?;
                self.listed_typ(Rule::Let, t1)?;
                self.listed_typ(Rule::Let, tm)?;
                let ghost t1v = self.typ(t1);
                let ghost tmv = self.typ(tm);
                let (vt, vr) = self.quantified(t1, Some(tm));
                ensure(lit_pinned(e1, &vt, ks), Rule::Let, "a quantified variable is Literal")?;
                let inner = gen_env(d, &vt, &vr, ks, rks);
                let ghost n = self.tab.nodes@;
                let got = self.infer(&inner, e1, value)?;
                proof {
                    assert(self.tab.nodes@[t1 as int] == n[t1 as int]);
                }
                ensure(
                    self.tab.same(got, t1),
                    Rule::Let,
                    "the bound term's type is not the one generalized",
                )?;
                let scheme = Poly { tq: vt, rq: vr, body: t1, sk: clone_csort(ks), rk: clone_crkind(rks) };
                let ghost sch = scheme.read(self.tab.nodes@);
                let t = self.infer_under(Rule::Let, d, e, dv, *x, scheme, e2, body)?;
                proof {
                    let b = exp_view(**e2);
                    lemma_open_op(b, 0, sc, *x as nat);
                    lemma_fresh_binder(b, 1, g, sc, hosts, *x as nat);
                    lemma_gen_value_op(exp_view(**e1), 0, sc);
                    lemma_pin_ctx(tmv, g);
                    lemma_let_gen(
                        d@,
                        g,
                        op(exp_view(**e1), 0, sc),
                        op(b, 1, sc),
                        t1v,
                        tmv,
                        self.typ(t),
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

/// Verifies `cert`: its table is well formed, the host names are at host types and distinct, the
/// term is closed over them, and the derivation concludes the certificate's type in the context
/// of the host names.
pub fn check(cert: &Cert) -> (r: Result<(), CertError>)
    ensures
        r is Ok ==> derivable(
            spec::d_any(),
            host_ctx(host_view(cert.host@), cert.host.len() as nat),
            cert.exp@,
            spec::dec_typ(cert.nodes@, cert.ty as nat),
        ),
{
    let mut checker = Checker {
        ctx: Ctx::new(),
        scope: Vec::new(),
        hosts: Ghost(Set::empty()),
        tab: Table::load(&cert.nodes)?,
        listed: cert.nodes.len(),
    };
    let ghost listed = checker.tab.nodes@;
    let mut names: Vec<Atom> = Vec::new();
    let ghost hv = host_view(cert.host@);
    let mut i = 0;
    while i < cert.host.len()
        invariant
            i <= cert.host.len(),
            names.len() == i,
            checker.tab.wf(),
            extends(listed, checker.tab.nodes@),
            listed == cert.nodes@,
            checker.listed == listed.len(),
            checker.ctx.wf(checker.tab.nodes@),
            checker.g() == host_ctx(hv, i as nat),
            spec::uniq(checker.g()),
            forall|j: int| 0 <= j < i ==> spec::dom(checker.g()).contains(#[trigger] names@[j] as nat),
            hv == host_view(cert.host@),
            checker.scope@.len() == 0,
        decreases cert.host.len() - i,
    {
        broadcast use group_table;

        let (x, s) = &cert.host[i];
        ensure(host_scheme_ok(s), Rule::Host, "a host name is not at a host type")?;
        let ghost g = checker.g();
        let ghost names0 = names@;
        let ghost n0 = checker.tab.nodes@;
        let body = checker.tab.of_typ(&s.body)?;
        proof {
            checker.ctx.lemma_grown(n0, checker.tab.nodes@);
        }
        let poly = Poly {
            tq: set_clone(&s.tq),
            rq: set_clone(&s.rq),
            body,
            sk: clone_csort(&s.sk),
            rk: clone_crkind(&s.rk),
        };
        assert(poly.read(checker.tab.nodes@) == s@);
        ensure(
            checker.ctx.push(*x, poly, &checker.tab),
            Rule::Host,
            "a host name repeats",
        )?;
        names.push(*x);
        proof {
            lemma_dom_cons(*x as nat, s@, g);
            lemma_uniq_cons(*x as nat, s@, g);
            assert(hv[i as int] == (*x, s@));
            assert(names@ == names0.push(*x));
            assert forall|j: int| 0 <= j < i + 1 implies spec::dom(checker.g()).contains(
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

        assert forall|a: nat| atoms(names@).contains(a) implies spec::dom(checker.g()).contains(a) by {
            let m = Seq::new(names@.len(), |k: int| names@[k] as nat);
            assert(m.contains(a));
            let k = choose|k: int| 0 <= k < m.len() && m[k] == a;
            assert(spec::dom(checker.g()).contains(names@[k] as nat));
        }
        assert(checker.scope@ =~= Seq::<u32>::empty());
    }
    ensure(
        cert.exp.closed_over(0, &names),
        Rule::Program,
        "the term is not closed over the host names",
    )?;
    checker.listed_typ(Rule::Program, cert.ty)?;
    let d0 = Denv::new();
    let ghost n1 = checker.tab.nodes@;
    let t = checker.infer(&d0, &cert.exp, &cert.deriv)?;
    proof {
        broadcast use group_table;

        assert(checker.tab.nodes@[cert.ty as int] == n1[cert.ty as int]);
        lemma_dec_extends(listed, checker.tab.nodes@, cert.ty as nat);
    }
    ensure(
        checker.tab.same(t, cert.ty),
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
