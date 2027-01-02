//! Variants: `V_Con` and `V_Match`, with the arm walks and the well-formedness of a match.

use super::*;
use std::sync::Arc;

verus! {

impl Checker {
    /// `V_Con`, `V_Match`.
    pub(super) fn infer_tags(&mut self, d: &Denv, e: &Exp, dv: &Deriv) -> (r: Res<Id>)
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
        decreases e, dv, 2nat, 0nat,
    {
        broadcast use group_table;

        match (e, dv) {
            (Exp::Con(w, tg, e1), Deriv::Con { ts, inner }) => {
                ensure(
                    (*tg as usize) < w.tags.len(),
                    Rule::Con,
                    "the tag is not the group's",
                )?;
                ensure(tag_fits_chk(w, *tg), Rule::Con, "the tag has too many slots")?;
                self.listed_typs(Rule::Con, ts)?;
                let ghost n = self.tab.nodes@;
                let t = self.infer(d, e1, inner)?;
                proof {
                    lemma_typs_extends(n, self.tab.nodes@, ts@);
                }
                let ghost tv = self.typ(t);
                let ghost mid = *self;
                let payload = self.tab.tag_payload(w, ts, *tg);
                proof {
                    self.lemma_table_grew(&mid);
                    lemma_typs_extends(mid.tab.nodes@, self.tab.nodes@, ts@);
                    assert(self.tab.nodes@[t as int] == mid.tab.nodes@[t as int]);
                }
                let payload = payload?;
                ensure(self.tab.same(t, payload), Rule::Con, "the payload has the wrong type")?;
                let ghost mid2 = *self;
                let spine = self.tab.spine(ts);
                proof {
                    self.lemma_table_grew(&mid2);
                }
                let spine = spine?;
                let out = self.make(Node::Grp(Arc::clone(w), spine))?;
                proof {
                    lemma_con(
                        d@,
                        self.g(),
                        (**w)@,
                        *tg as nat,
                        op(exp_view(**e1), 0, self.sc()),
                        typs(n, ts@),
                    );
                }
                Ok(out)
            },
            (
                Exp::Match(w, e1, ars),
                Deriv::Match { ts, result, scrutinee, arms: ads, default },
            ) => {
                self.listed_typs(Rule::Match, ts)?;
                let result = *result;
                self.listed_typ(Rule::Match, result)?;
                let ghost n = self.tab.nodes@;
                let ghost resultv = self.typ(result);
                let t = self.infer(d, e1, scrutinee)?;
                proof {
                    lemma_typs_extends(n, self.tab.nodes@, ts@);
                }
                let ghost mid = *self;
                let spine = self.tab.spine(ts);
                proof {
                    self.lemma_table_grew(&mid);
                    assert(self.tab.nodes@[t as int] == mid.tab.nodes@[t as int]);
                }
                let spine = spine?;
                let group = self.make(Node::Grp(Arc::clone(w), spine))?;
                ensure(self.tab.same(t, group), Rule::Match, "the scrutinee is not the group")?;
                ensure(arms_wf_from(e, ars, w), Rule::Match, "the arms are not well formed")?;
                proof {
                    assert(self.sc() == old(self).sc());
                    assert(self.inv());
                    lemma_typs_extends(n, self.tab.nodes@, ts@);
                    assert(self.tab.nodes@[result as int] == n[result as int]);
                }
                self.infer_arms_from(d, e, dv, w, ts, result, ars, ads, default, 0)?;
                proof {
                    let sc = self.sc();
                    let av = arms_view(*e, *ars, 0);
                    lemma_op_arms_shape(av, 0, sc);
                    lemma_match(
                        d@,
                        self.g(),
                        (**w)@,
                        op(exp_view(**e1), 0, sc),
                        op_arms(av, 0, sc),
                        typs(n, ts@),
                        resultv,
                    );
                }
                Ok(result)
            },
            _ => fail(Rule::Vtyping, "the derivation does not fit the term"),
        }
    }

    /// `varms` from the `i`th arm on: each arm's body at the payload of its tag, then the else,
    /// all at `result`.
    pub(super) fn infer_arms_from(
        &mut self,
        d: &Denv,
        owner: &Exp,
        dvo: &Deriv,
        w: &Group,
        ts: &Vec<Id>,
        result: Id,
        ars: &Arms,
        ads: &Vec<ArmDeriv>,
        default: &Option<Box<Deriv>>,
        i: usize,
    ) -> (r: Res<()>)
        requires
            old(self).inv(),
            typs_ok(old(self).tab.nodes@, ts@),
            old(self).tab.is_typ(result),
            decreases_to!(*owner => *ars),
            decreases_to!(*dvo => *ads),
            decreases_to!(*dvo => *default),
            i <= ars.cases.len(),
            closed_arms(
                arms_view(*owner, *ars, i as nat),
                old(self).scope.len() as nat,
                old(self).hosts@,
            ),
        ensures
            final(self).after(old(self)),
            r is Ok ==> derivable_arms(
                d@,
                final(self).g(),
                (**w)@,
                typs(old(self).tab.nodes@, ts@),
                old(self).typ(result),
                op_arms(arms_view(*owner, *ars, i as nat), 0, final(self).sc()),
            ),
        decreases *owner, *dvo, 1nat, ars.cases.len() - i,
    {
        broadcast use group_table;

        let ghost n = self.tab.nodes@;
        let ghost tsv = typs(n, ts@);
        let ghost resultv = self.typ(result);
        if i == ars.cases.len() {
            ensure(ads.len() == i, Rule::Match, "an arm has no derivation")?;
            return match (&ars.default, default) {
                (None, None) => {
                    proof {
                        lemma_arms_nil(d@, self.g(), (**w)@, tsv, resultv);
                    }
                    Ok(())
                },
                (Some(e), Some(edv)) => {
                    proof {
                        assert(decreases_to!(*owner => **e));
                        assert(decreases_to!(*dvo => **edv));
                    }
                    let t = self.infer(d, e, edv)?;
                    proof {
                        assert(self.tab.nodes@[result as int] == n[result as int]);
                    }
                    ensure(
                        self.tab.same(t, result),
                        Rule::ArmElse,
                        "the else's type is not the match's",
                    )?;
                    proof {
                        lemma_arms_else(
                            d@,
                            self.g(),
                            (**w)@,
                            tsv,
                            resultv,
                            op(exp_view(**e), 0, self.sc()),
                        );
                    }
                    Ok(())
                },
                _ => fail(Rule::Match, "the else and its derivation disagree"),
            };
        }
        ensure(i < ads.len(), Rule::Match, "an arm has no derivation")?;
        let tg = ars.cases[i].0;
        let body = &ars.cases[i].1;
        proof {
            assert(decreases_to!(*owner => ars.cases[i as int].1));
            assert(decreases_to!(*dvo => ads[i as int].body));
        }
        ensure(tag_fits_chk(w, tg), Rule::ArmCons, "the tag has too many slots")?;
        let ghost mid = *self;
        let payload = self.tab.tag_payload(w, ts, tg);
        proof {
            self.lemma_table_grew(&mid);
            lemma_typs_extends(n, self.tab.nodes@, ts@);
            assert(self.tab.nodes@[result as int] == n[result as int]);
        }
        let payload = payload?;
        let ghost pv = self.typ(payload);
        let ghost g = self.g();
        let ghost sc = self.sc();
        let ghost scv = self.scope@;
        let ghost hosts = self.hosts@;
        let ghost n1 = self.tab.nodes@;
        let x = ads[i].x;
        let t = self.infer_under(Rule::ArmCons, d, owner, dvo, x, Poly::mono(payload), body, &ads[i].body)?;
        proof {
            assert(self.tab.nodes@[result as int] == n1[result as int]);
            lemma_typs_extends(n, self.tab.nodes@, ts@);
        }
        ensure(self.tab.same(t, result), Rule::ArmCons, "the arm's type is not the match's")?;
        proof {
            assert(self.sc() == old(self).sc());
            assert(self.inv());
        }
        let ghost n2 = self.tab.nodes@;
        self.infer_arms_from(d, owner, dvo, w, ts, result, ars, ads, default, i + 1)?;
        proof {
            let b = exp_view(*body);
            assert(self.tab.nodes@[result as int] == n2[result as int]);
            lemma_open_op(b, 0, sc, x as nat);
            lemma_fresh_binder(b, 1, g, sc, hosts, x as nat);
            lemma_arms_cons(
                d@,
                g,
                (**w)@,
                tsv,
                resultv,
                tg as nat,
                op(b, 1, sc),
                op_arms(arms_view(*owner, *ars, i as nat + 1), 0, sc),
                x as nat,
            );
        }
        Ok(())
    }
}

/// The tags `ars` names, in order.
pub(super) open spec fn arm_tags(ars: Arms) -> Seq<nat> {
    Seq::new(ars.cases.len() as nat, |k: int| ars.cases@[k].0 as nat)
}

pub(super) open spec fn names_tag(ars: Arms, u: int) -> bool {
    exists|a: int| 0 <= a < ars.cases.len() && (#[trigger] ars.cases@[a]).0 as int == u
}

pub(super) proof fn lemma_arms_idx(owner: Exp, ars: Arms, i: nat)
    requires
        decreases_to!(owner => ars),
        i <= ars.cases.len(),
    ensures
        spec::arms_idx(arms_view(owner, ars, i)) == arm_tags(ars).skip(i as int),
        spec::arms_has_else(arms_view(owner, ars, i)) == (ars.default is Some),
    decreases ars.cases.len() - i,
{
    if i < ars.cases.len() {
        lemma_arms_idx(owner, ars, i + 1);
        assert(spec::arms_idx(arms_view(owner, ars, i)) =~= arm_tags(ars).skip(i as int));
    } else {
        assert(arm_tags(ars).skip(i as int) =~= Seq::<nat>::empty());
    }
}

/// `arms_wf`: each tag named at most once, only tags of the group, and an else or every tag.
pub(super) fn arms_wf_from(owner: &Exp, ars: &Arms, w: &Gdecl) -> (r: bool)
    requires
        decreases_to!(*owner => *ars),
    ensures
        r ==> spec::arms_wf(w@, arms_view(*owner, *ars, 0)),
{
    let _ = owner;
    let n = ars.cases.len();
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            n == ars.cases.len(),
            forall|a: int, b: int| 0 <= a < b < i ==> ars.cases[a].0 != ars.cases[b].0,
        decreases n - i,
    {
        let mut j = 0;
        while j < i
            invariant
                j <= i < n,
                n == ars.cases.len(),
                forall|a: int| 0 <= a < j ==> ars.cases[a].0 != ars.cases[i as int].0,
            decreases i - j,
        {
            if ars.cases[j].0 == ars.cases[i].0 {
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            n == ars.cases.len(),
            forall|a: int| 0 <= a < i ==> (ars.cases[a].0 as usize) < w.tags.len(),
        decreases n - i,
    {
        if ars.cases[i].0 as usize >= w.tags.len() {
            return false;
        }
        i += 1;
    }
    let has_else = ars.default.is_some();
    if !has_else {
        let mut t = 0;
        while t < w.tags.len()
            invariant
                t <= w.tags.len(),
                n == ars.cases.len(),
                forall|u: int| 0 <= u < t ==> #[trigger] names_tag(*ars, u),
            decreases w.tags.len() - t,
        {
            let mut j = 0;
            while j < n && ars.cases[j].0 as usize != t
                invariant
                    j <= n,
                    n == ars.cases.len(),
                    forall|a: int| 0 <= a < j ==> ars.cases[a].0 as usize != t,
                decreases n - j,
            {
                j += 1;
            }
            if j == n {
                return false;
            }
            proof {
                assert(ars.cases@[j as int].0 as int == t as int);
                assert(names_tag(*ars, t as int));
            }
            t += 1;
        }
    }
    proof {
        lemma_arms_idx(*owner, *ars, 0);
        let av = arms_view(*owner, *ars, 0);
        let tv = arm_tags(*ars);
        assert(tv.skip(0) =~= tv);
        assert(spec::arms_idx(av) == tv);
        assert(tv.no_duplicates());
        assert(w@.tags.len() == w.tags.len());
        assert forall|k: int| 0 <= k < tv.len() implies #[trigger] tv[k] < w@.tags.len() by {}
        assert(spec::arms_has_else(av) || forall|tg: nat|
            tg < w@.tags.len() ==> #[trigger] tv.contains(tg)) by {
            if !has_else {
                assert forall|tg: nat| tg < w@.tags.len() implies #[trigger] tv.contains(tg) by {
                    assert(names_tag(*ars, tg as int));
                    let a = choose|a: int|
                        0 <= a < ars.cases.len() && (#[trigger] ars.cases@[a]).0 as int == tg as int;
                    assert(tv[a] == tg);
                }
            }
        }
    }
    true
}

} // verus!
