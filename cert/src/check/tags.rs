//! Variants: `V_Con` and `V_Match`, with the arm walks and the well-formedness of a match.

use super::*;

verus! {

impl Checker {
    /// `V_Con`, `V_Match`.
    pub(super) fn infer_tags(&mut self, d: &Denv, e: &Exp, dv: &Deriv) -> (r: Res<Typ>)
        requires
            old(self).inv(),
            closed(e@, old(self).scope.len() as nat, old(self).hosts@),
        ensures
            final(self).hosts == old(self).hosts,
            final(self).ctx@ == old(self).ctx@,
            final(self).scope@ == old(self).scope@,
            r is Ok ==> derivable(d@, final(self).ctx@, op(e@, 0, final(self).sc()), r->Ok_0@),
        decreases e, dv, 2nat, 0nat,
    {
        match (e, dv) {
            (Exp::Con(w, tg, e1), Deriv::Con { ts, inner }) => {
                ensure(
                    (*tg as usize) < w.tags.len(),
                    "V_Con",
                    "the tag is not the group's",
                )?;
                ensure(tag_fits_chk(w, *tg), "V_Con", "the tag has too many slots")?;
                let t = self.infer(d, e1, inner)?;
                let payload = tag_payload(w, ts.as_slice(), *tg);
                ensure(t.same(&payload), "V_Con", "the payload has the wrong type")?;
                proof {
                    lemma_con(
                        d@,
                        self.ctx@,
                        (**w)@,
                        *tg as nat,
                        op(exp_view(**e1), 0, self.sc()),
                        typs_view(ts@),
                    );
                }
                Ok(Typ::grp(w, spine(ts.as_slice())))
            },
            (
                Exp::Match(w, e1, ars),
                Deriv::Match { ts, result, scrutinee, arms: ads, default },
            ) => {
                let t = self.infer(d, e1, scrutinee)?;
                let group = Typ::grp(w, spine(ts.as_slice()));
                ensure(t.same(&group), "V_Match", "the scrutinee is not the group")?;
                ensure(arms_wf_from(e, ars, w), "V_Match", "the arms are not well formed")?;
                proof {
                    assert(self.sc() == old(self).sc());
                    assert(self.inv());
                }
                self.infer_arms_from(d, e, dv, w, ts, result, ars, ads, default, 0)?;
                proof {
                    let sc = self.sc();
                    let av = arms_view(*e, *ars, 0);
                    lemma_op_arms_shape(av, 0, sc);
                    lemma_match(
                        d@,
                        self.ctx@,
                        (**w)@,
                        op(exp_view(**e1), 0, sc),
                        op_arms(av, 0, sc),
                        typs_view(ts@),
                        result@,
                    );
                }
                Ok(result.clone())
            },
            _ => fail("vtyping", "the derivation does not fit the term"),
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
        ts: &Vec<Typ>,
        result: &Typ,
        ars: &Arms,
        ads: &Vec<ArmDeriv>,
        default: &Option<Box<Deriv>>,
        i: usize,
    ) -> (r: Res<()>)
        requires
            old(self).inv(),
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
            final(self).hosts == old(self).hosts,
            final(self).ctx@ == old(self).ctx@,
            final(self).scope@ == old(self).scope@,
            r is Ok ==> derivable_arms(
                d@,
                final(self).ctx@,
                (**w)@,
                typs_view(ts@),
                result@,
                op_arms(arms_view(*owner, *ars, i as nat), 0, final(self).sc()),
            ),
        decreases *owner, *dvo, 1nat, ars.cases.len() - i,
    {
        if i == ars.cases.len() {
            ensure(ads.len() == i, "V_Match", "an arm has no derivation")?;
            return match (&ars.default, default) {
                (None, None) => {
                    proof {
                        lemma_arms_nil(d@, self.ctx@, (**w)@, typs_view(ts@), result@);
                    }
                    Ok(())
                },
                (Some(e), Some(edv)) => {
                    proof {
                        assert(decreases_to!(*owner => **e));
                        assert(decreases_to!(*dvo => **edv));
                    }
                    let t = self.infer(d, e, edv)?;
                    ensure(
                        t.same(result),
                        "VA_else",
                        "the else's type is not the match's",
                    )?;
                    proof {
                        lemma_arms_else(
                            d@,
                            self.ctx@,
                            (**w)@,
                            typs_view(ts@),
                            result@,
                            op(exp_view(**e), 0, self.sc()),
                        );
                    }
                    Ok(())
                },
                _ => fail("V_Match", "the else and its derivation disagree"),
            };
        }
        ensure(i < ads.len(), "V_Match", "an arm has no derivation")?;
        let tg = ars.cases[i].0;
        let body = &ars.cases[i].1;
        proof {
            assert(decreases_to!(*owner => ars.cases[i as int].1));
            assert(decreases_to!(*dvo => ads[i as int].body));
        }
        ensure(tag_fits_chk(w, tg), "VA_cons", "the tag has too many slots")?;
        let payload = tag_payload(w, ts.as_slice(), tg);
        let ghost pv = payload@;
        let ghost g = self.ctx@;
        let ghost sc = self.sc();
        let ghost scv = self.scope@;
        let ghost hosts = self.hosts@;
        let x = ads[i].x;
        self.enter("VA_cons", x, Scheme::mono(payload))?;
        let r = self.infer(d, body, &ads[i].body);
        self.leave();
        proof {
            assert(spec::cons_ctx(x as nat, spec::sch_mono(pv), g).drop_first() =~= g);
            assert(scv.push(x).drop_last() =~= scv);
        }
        let t = r?;
        ensure(t.same(result), "VA_cons", "the arm's type is not the match's")?;
        proof {
            assert(self.sc() == old(self).sc());
            assert(self.inv());
        }
        self.infer_arms_from(d, owner, dvo, w, ts, result, ars, ads, default, i + 1)?;
        proof {
            let b = exp_view(*body);
            lemma_open_op(b, 0, sc, x as nat);
            lemma_fresh_binder(b, 1, g, sc, hosts, x as nat);
            lemma_arms_cons(
                d@,
                g,
                (**w)@,
                typs_view(ts@),
                result@,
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
