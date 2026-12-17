//! Records, objects and recursive groups: `V_Letrec`, `V_Record`, `V_Proj`, `V_Spread`, `V_SpreadL`, `V_Restrict`, `V_Obj`, `V_Fold`, `V_Unfold`, with the field and method walks they decide.

use super::*;

verus! {

impl Checker {
    /// `V_Letrec`, `V_Record`, `V_Proj`, `V_Spread`, `V_SpreadL`, `V_Restrict`.
    pub(super) fn infer_records(&mut self, d: &Denv, e: &Exp, dv: &Deriv) -> (r: Res<Typ>)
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
            (
                Exp::Letrec(fs, e2),
                Deriv::Letrec { row, ks, rks, p, q, fields, body },
            ) => {
                let ghost g = self.ctx@;
                let ghost sc = self.sc();
                let ghost scv = self.scope@;
                let ghost hosts = self.hosts@;
                ensure(
                    fn_group_from(e, fs, 0),
                    "V_Letrec",
                    "the group is not a run of functions",
                )?;
                let group = Typ::record(row.clone());
                let (vt, vr) = self.quantified(&group, None);
                let inner = gen_env(d, &vt, &vr, ks, rks);
                self.enter("V_Letrec", *p, Scheme::mono(group.clone()))?;
                let got = self.infer_fields_from("V_Letrec", &inner, e, dv, fs, fields, 0);
                self.leave();
                proof {
                    assert(spec::cons_ctx(*p as nat, spec::sch_mono(group@), g).drop_first() =~= g);
                    assert(scv.push(*p).drop_last() =~= scv);
                }
                let got = got?;
                ensure(
                    got.same(row),
                    "V_Letrec",
                    "the fields' row is not the group's",
                )?;
                let scheme = Scheme {
                    tq: vt,
                    rq: vr,
                    body: group,
                    sk: clone_csort(ks),
                    rk: clone_crkind(rks),
                };
                let ghost sch = scheme@;
                self.enter("V_Letrec", *q, scheme)?;
                let r = self.infer(d, e2, body);
                self.leave();
                proof {
                    assert(spec::cons_ctx(*q as nat, sch, g).drop_first() =~= g);
                    assert(scv.push(*q).drop_last() =~= scv);
                }
                let t = r?;
                proof {
                    let fsv = fields_view(*e, *fs, 0);
                    let b = exp_view(**e2);
                    lemma_open_op_fields(fsv, 0, sc, *p as nat);
                    lemma_fresh_binder_fields(fsv, 1, g, sc, hosts, *p as nat);
                    lemma_op_fields_shape(fsv, 1, sc);
                    lemma_open_op(b, 0, sc, *q as nat);
                    lemma_fresh_binder(b, 1, g, sc, hosts, *q as nat);
                    lemma_letrec(
                        d@,
                        g,
                        op_fields(fsv, 1, sc),
                        op(b, 1, sc),
                        t@,
                        row@,
                        sch.tq,
                        sch.rq,
                        sch.sk,
                        sch.rk,
                        *p as nat,
                        *q as nat,
                    );
                }
                Ok(t)
            },
            (Exp::Rec(fs), Deriv::Record(fields)) => {
                ensure(
                    no_methods_from(e, fs, 0),
                    "V_Record",
                    "a field is a method",
                )?;
                ensure(labels_distinct_from(e, fs, 0), "V_Record", "a label repeats")?;
                let row = self.infer_fields_from("V_Record", d, e, dv, fs, fields, 0)?;
                proof {
                    let fsv = fields_view(*e, *fs, 0);
                    lemma_op_fields_shape(fsv, 0, self.sc());
                    lemma_record(d@, self.ctx@, op_fields(fsv, 0, self.sc()), row@);
                }
                Ok(Typ::record(row))
            },
            (Exp::Proj(e1, l), Deriv::Proj(d1)) => {
                let t1 = self.infer(d, e1, d1)?;
                let ghost tv = t1@;
                let Typ::Record(r) = t1 else {
                    return fail("V_Proj", "not a record");
                };
                match &*r {
                    Row::Ext(l2, t, rest) if *l2 == *l => {
                        proof {
                            assert(tv == spec::STyp::Record(Box::new((*r)@)));
                            assert((*r)@ == spec::SRow::Ext(*l as nat, Box::new((**t)@), Box::new((**rest)@)));
                            lemma_proj(
                                d@,
                                self.ctx@,
                                op(exp_view(**e1), 0, self.sc()),
                                *l as nat,
                                (**t)@,
                                (**rest)@,
                            );
                        }
                        Ok((**t).clone())
                    },
                    _ => fail("V_Proj", "the field is not the row's first entry"),
                }
            },
            (Exp::Spread(e1, l, e2), Deriv::Spread(d1, d2)) => {
                let t1 = self.infer(d, e1, d1)?;
                let ghost tv = t1@;
                let Typ::Record(r) = t1 else {
                    return fail("V_Spread", "the base is not a record");
                };
                let Row::Maybe(l2, _pp, t, rest) = &*r else {
                    return fail("V_Spread", "the base's row has no Maybe entry first");
                };
                ensure(*l2 == *l, "V_Spread", "the entry is another label")?;
                proof {
                    assert(self.sc() == old(self).sc());
                    assert(self.inv());
                }
                let v = self.infer(d, e2, d2)?;
                ensure(v.same(t), "V_Spread", "the value's type is not the entry's")?;
                proof {
                    let sc = self.sc();
                    assert(tv == spec::STyp::Record(Box::new((*r)@)));
                    assert((*r)@ == spec::SRow::Maybe(
                        *l as nat,
                        Box::new((**_pp)@),
                        Box::new((**t)@),
                        Box::new((**rest)@),
                    ));
                    lemma_spread(
                        d@,
                        self.ctx@,
                        op(exp_view(**e1), 0, sc),
                        *l as nat,
                        op(exp_view(**e2), 0, sc),
                        (**_pp)@,
                        (**t)@,
                        (**rest)@,
                    );
                }
                Ok(Typ::record(Row::ext(*l, (**t).clone(), (**rest).clone())))
            },
            (Exp::Spread(e1, l, e2), Deriv::SpreadL(d1, d2)) => {
                let t1 = self.infer(d, e1, d1)?;
                let ghost tv = t1@;
                let Typ::Record(r) = t1 else {
                    return fail("V_SpreadL", "the base is not a record");
                };
                ensure(
                    rlacks_d(d, *l, &r),
                    "V_SpreadL",
                    "the base's row may have the label",
                )?;
                proof {
                    assert(self.sc() == old(self).sc());
                    assert(self.inv());
                }
                let v = self.infer(d, e2, d2)?;
                proof {
                    let sc = self.sc();
                    assert(tv == spec::STyp::Record(Box::new((*r)@)));
                    lemma_spread_l(
                        d@,
                        self.ctx@,
                        op(exp_view(**e1), 0, sc),
                        *l as nat,
                        op(exp_view(**e2), 0, sc),
                        (*r)@,
                        v@,
                    );
                }
                Ok(Typ::record(Row::ext(*l, v, (*r).clone())))
            },
            (Exp::Restrict(e1, l), Deriv::Restrict(d1)) => {
                let t1 = self.infer(d, e1, d1)?;
                let ghost tv = t1@;
                let Typ::Record(r) = t1 else {
                    return fail("V_Restrict", "not a record");
                };
                match rm(*l, &r) {
                    Some((_t, rest)) => {
                        proof {
                            assert(tv == spec::STyp::Record(Box::new((*r)@)));
                            lemma_restrict(
                                d@,
                                self.ctx@,
                                op(exp_view(**e1), 0, self.sc()),
                                *l as nat,
                                (*r)@,
                                _t@,
                                rest@,
                            );
                        }
                        Ok(Typ::record(rest))
                    },
                    None => fail("V_Restrict", "the row has no such field"),
                }
            },
            _ => fail("vtyping", "the derivation does not fit the term"),
        }
    }

    /// `vfield_typing` from the `i`th field on: each field at its derivation, and the row they
    /// build.
    pub(super) fn infer_fields_from(
        &mut self,
        rule: &'static str,
        d: &Denv,
        owner: &Exp,
        dvo: &Deriv,
        fs: &Vec<Field>,
        ders: &Vec<Deriv>,
        i: usize,
    ) -> (r: Res<Row>)
        requires
            old(self).inv(),
            decreases_to!(*owner => *fs),
            decreases_to!(*dvo => *ders),
            i <= fs.len(),
            closed_fields(
                fields_view(*owner, *fs, i as nat),
                old(self).scope.len() as nat,
                old(self).hosts@,
            ),
        ensures
            final(self).hosts == old(self).hosts,
            final(self).ctx@ == old(self).ctx@,
            final(self).scope@ == old(self).scope@,
            r is Ok ==> derivable_fields(
                d@,
                final(self).ctx@,
                op_fields(fields_view(*owner, *fs, i as nat), 0, final(self).sc()),
                r->Ok_0@,
            ),
        decreases *owner, *dvo, 1nat, fs.len() - i,
    {
        if i == fs.len() {
            ensure(ders.len() == i, rule, "a field has no derivation")?;
            proof {
                lemma_fields_nil(d@, self.ctx@);
            }
            return Ok(Row::Empty);
        }
        ensure(i < ders.len(), rule, "a field has no derivation")?;
        proof {
            assert(decreases_to!(*owner => fs[i as int].value));
            assert(decreases_to!(*dvo => ders[i as int]));
        }
        let t = self.infer(d, &fs[i].value, &ders[i])?;
        proof {
            assert(self.ctx@ == old(self).ctx@);
            assert(self.scope@ == old(self).scope@);
            assert(self.hosts == old(self).hosts);
            assert(self.sc() == old(self).sc());
            assert(self.inv());
        }
        let rest = self.infer_fields_from(rule, d, owner, dvo, fs, ders, i + 1)?;
        proof {
            let sc = self.sc();
            let ev = op(exp_view(fs[i as int].value), 0, sc);
            let tail = op_fields(fields_view(*owner, *fs, i as nat + 1), 0, sc);
            if fs[i as int].method {
                lemma_fields_meth(d@, self.ctx@, fs[i as int].label as nat, ev, tail, t@, rest@);
            } else {
                lemma_fields_cons(d@, self.ctx@, fs[i as int].label as nat, ev, tail, t@, rest@);
            }
        }
        Ok(Row::ext(fs[i].label, t, rest))
    }

    /// `V_Obj`, `V_Fold`, `V_Unfold`.
    pub(super) fn infer_objects(&mut self, d: &Denv, e: &Exp, dv: &Deriv) -> (r: Res<Typ>)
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
            (Exp::Rec(fs), Deriv::Obj { rt, fuel, fields }) => {
                ensure(labels_distinct_from(e, fs, 0), "V_Obj", "a label repeats")?;
                let row = self.infer_fields_from("V_Obj", d, e, dv, fs, fields, 0)?;
                let shared = row_tail_with(&row, rt);
                ensure(
                    methods_from(fs, 0) == fuel.len(),
                    "V_Obj",
                    "a method has no fuel",
                )?;
                ensure(
                    meths_from(e, fs, 0, &row, &shared, fuel, 0),
                    "V_Obj",
                    "a method does not take the shared receiver",
                )?;
                proof {
                    let fsv = fields_view(*e, *fs, 0);
                    let sc = self.sc();
                    lemma_op_fields_shape(fsv, 0, sc);
                    lemma_meths_op(shared@, fsv, 0, sc, row@);
                    lemma_obj(d@, self.ctx@, op_fields(fsv, 0, sc), row@, rt@);
                }
                Ok(Typ::record(row))
            },
            (Exp::Fold(e1), Deriv::Fold { body, inner }) => {
                let mu = Typ::mu(body.clone());
                ensure(
                    lct(0, &mu) && guarded(body),
                    "V_Fold",
                    "the recursive type is not guarded",
                )?;
                let t = self.infer(d, e1, inner)?;
                let Some(unrolled) = open_typ(0, &mu, body) else {
                    return fail("V_Fold", "the recursive type is nested too deeply");
                };
                ensure(t.same(&unrolled), "V_Fold", "the operand is not the unrolling")?;
                proof {
                    lemma_fold(d@, self.ctx@, op(exp_view(**e1), 0, self.sc()), body@);
                }
                Ok(mu)
            },
            (Exp::Unfold(e1), Deriv::Unfold { body, inner }) => {
                let mu = Typ::mu(body.clone());
                ensure(
                    lct(0, &mu) && guarded(body),
                    "V_Unfold",
                    "the recursive type is not guarded",
                )?;
                let t = self.infer(d, e1, inner)?;
                ensure(t.same(&mu), "V_Unfold", "the operand is not the recursive type")?;
                let Some(unrolled) = open_typ(0, &mu, body) else {
                    return fail("V_Unfold", "the recursive type is nested too deeply");
                };
                proof {
                    lemma_unfold(d@, self.ctx@, op(exp_view(**e1), 0, self.sc()), body@);
                }
                Ok(unrolled)
            },
            _ => fail("vtyping", "the derivation does not fit the term"),
        }
    }
}

pub(super) fn no_methods_from(owner: &Exp, fs: &Vec<Field>, i: usize) -> (r: bool)
    requires
        decreases_to!(*owner => *fs),
        i <= fs.len(),
    ensures
        r ==> spec::no_meth(fields_view(*owner, *fs, i as nat)),
    decreases fs.len() - i,
{
    if i == fs.len() {
        return true;
    }
    !fs[i].method && no_methods_from(owner, fs, i + 1)
}

/// No field from the `j`th on is labeled `l`.
pub(super) fn labels_lack(owner: &Exp, fs: &Vec<Field>, j: usize, l: Label) -> (r: bool)
    requires
        decreases_to!(*owner => *fs),
        j <= fs.len(),
    ensures
        r ==> !spec::fs_labels(fields_view(*owner, *fs, j as nat)).contains(l as nat),
    decreases fs.len() - j,
{
    if j == fs.len() {
        return true;
    }
    fs[j].label != l && labels_lack(owner, fs, j + 1, l)
}

pub(super) fn labels_distinct_from(owner: &Exp, fs: &Vec<Field>, i: usize) -> (r: bool)
    requires
        decreases_to!(*owner => *fs),
        i <= fs.len(),
    ensures
        r ==> spec::fs_labels(fields_view(*owner, *fs, i as nat)).no_duplicates(),
    decreases fs.len() - i,
{
    if i == fs.len() {
        return true;
    }
    labels_lack(owner, fs, i + 1, fs[i].label) && labels_distinct_from(owner, fs, i + 1)
}

/// `fn_group`: functions under distinct labels.
pub(super) fn fn_group_from(owner: &Exp, fs: &Vec<Field>, i: usize) -> (r: bool)
    requires
        decreases_to!(*owner => *fs),
        i <= fs.len(),
    ensures
        r ==> spec::fn_group(fields_view(*owner, *fs, i as nat)),
    decreases fs.len() - i,
{
    if i == fs.len() {
        return true;
    }
    proof {
        assert(decreases_to!(*owner => fs[i as int].value));
    }
    if fs[i].method || !matches!(fs[i].value, Exp::Abs(_)) || !labels_lack(owner, fs, i + 1, fs[i].label) {
        return false;
    }
    let rest = fn_group_from(owner, fs, i + 1);
    proof {
        let f = fs[i as int];
        assert(fields_view(*owner, *fs, i as nat) == spec::SFields::Cons(
            f.label as nat,
            Box::new(exp_view(f.value)),
            Box::new(fields_view(*owner, *fs, i as nat + 1)),
        ));
    }
    rest
}

/// The number of methods among the fields from the `i`th on.
pub(super) fn methods_from(fs: &Vec<Field>, i: usize) -> (n: usize)
    requires
        i <= fs.len(),
    ensures
        n <= fs.len() - i,
    decreases fs.len() - i,
{
    if i == fs.len() {
        return 0;
    }
    (if fs[i].method {
        1
    } else {
        0
    }) + methods_from(fs, i + 1)
}

/// `meths_shared` from the `i`th field on, the `j`th fuel entry going to the next method.
pub(super) fn meths_from(
    owner: &Exp,
    fs: &Vec<Field>,
    i: usize,
    at: &Row,
    shared: &Row,
    fuel: &Vec<u32>,
    j: usize,
) -> (r: bool)
    requires
        decreases_to!(*owner => *fs),
        i <= fs.len(),
        j <= i,
    ensures
        r ==> spec::meths_shared(shared@, fields_view(*owner, *fs, i as nat), at@),
    decreases fs.len() - i,
{
    if i == fs.len() {
        return matches!(at, Row::Empty);
    }
    let Row::Ext(l, t, rest) = at else {
        return false;
    };
    if *l != fs[i].label {
        return false;
    }
    if fs[i].method {
        let n = if j < fuel.len() {
            fuel[j]
        } else {
            0
        };
        if !meth_receiver(n, t, shared) {
            return false;
        }
        if !meths_from(owner, fs, i + 1, rest, shared, fuel, j + 1) {
            return false;
        }
        proof {
            assert(spec::unroll_receiver(n as nat, (**t)@, shared@));
        }
        true
    } else {
        meths_from(owner, fs, i + 1, rest, shared, fuel, j)
    }
}

} // verus!
