//! Records, objects and recursive groups: `V_Letrec`, `V_Record`, `V_Proj`, `V_Spread`, `V_SpreadL`, `V_Restrict`, `V_Obj`, with the field and method walks they decide.

#[cfg(verus_keep_ghost)]
use super::spine::*;
use super::*;

verus! {

impl Checker {
    /// `V_Record`, `V_Proj`, `V_Spread`, `V_SpreadL`, `V_Restrict`.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]
    pub(super) fn infer_records(&mut self, d: &Denv, e: &Exp, dv: &Deriv) -> (r: Res<Id>)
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
            (Exp::Rec(fs), Deriv::Record(fields)) => {
                ensure(
                    no_methods_from(e, fs, 0),
                    Rule::Record,
                    "a field is a method",
                )?;
                ensure(labels_distinct_from(e, fs, 0), Rule::Record, "a label repeats")?;
                let row = self.infer_fields(Rule::Record, d, Ghost(*e), Ghost(*dv), fs, fields)?;
                let ghost rowv = self.row(row);
                let t = self.make(Node::Record(row))?;
                proof {
                    let fsv = fields_view(*e, *fs, 0);
                    lemma_op_fields_shape(fsv, 0, self.sc());
                    lemma_record(d@, self.g(), op_fields(fsv, 0, self.sc()), rowv);
                }
                Ok(t)
            },
            (Exp::Proj(e1, l), Deriv::Proj(d1)) => {
                let t1 = self.infer(d, e1, d1)?;
                let &Node::Record(r) = self.tab.node(t1) else {
                    return fail(Rule::Proj, "not a record");
                };
                match self.tab.node(r) {
                    &Node::Ext(l2, t, _rest) if l2 == *l => {
                        proof {
                            lemma_proj(
                                d@,
                                self.g(),
                                op(exp_view(**e1), 0, self.sc()),
                                *l as nat,
                                self.typ(t),
                                self.row(_rest),
                            );
                        }
                        Ok(t)
                    },
                    _ => fail(Rule::Proj, "the field is not the row's first entry"),
                }
            },
            (Exp::Spread(e1, l, e2), Deriv::Spread(d1, d2)) => {
                let t1 = self.infer(d, e1, d1)?;
                let &Node::Record(r) = self.tab.node(t1) else {
                    return fail(Rule::Spread, "the base is not a record");
                };
                let &Node::Maybe(l2, _pp, t, rest) = self.tab.node(r) else {
                    return fail(Rule::Spread, "the base's row has no Maybe entry first");
                };
                ensure(l2 == *l, Rule::Spread, "the entry is another label")?;
                let ghost tv = self.typ(t1);
                let ghost ppv = self.typ(_pp);
                let ghost fv = self.typ(t);
                let ghost restv = self.row(rest);
                let ghost mid = self.tab.nodes@;
                proof {
                    assert(self.sc() == old(self).sc());
                    assert(self.inv());
                }
                let v = self.infer(d, e2, d2)?;
                proof {
                    assert(self.tab.nodes@[t as int] == mid[t as int]);
                    assert(self.tab.nodes@[rest as int] == mid[rest as int]);
                }
                ensure(self.tab.same(v, t), Rule::Spread, "the value's type is not the entry's")?;
                let row = self.make(Node::Ext(*l, t, rest))?;
                let out = self.make(Node::Record(row))?;
                proof {
                    let sc = self.sc();
                    lemma_spread(
                        d@,
                        self.g(),
                        op(exp_view(**e1), 0, sc),
                        *l as nat,
                        op(exp_view(**e2), 0, sc),
                        ppv,
                        fv,
                        restv,
                    );
                }
                Ok(out)
            },
            (Exp::Spread(e1, l, e2), Deriv::SpreadL(d1, d2)) => {
                let t1 = self.infer(d, e1, d1)?;
                let &Node::Record(r) = self.tab.node(t1) else {
                    return fail(Rule::SpreadL, "the base is not a record");
                };
                ensure(
                    self.tab.rlacks_d(d, *l, r),
                    Rule::SpreadL,
                    "the base's row may have the label",
                )?;
                let ghost rv = self.row(r);
                let ghost mid = self.tab.nodes@;
                proof {
                    assert(self.sc() == old(self).sc());
                    assert(self.inv());
                }
                let v = self.infer(d, e2, d2)?;
                proof {
                    assert(self.tab.nodes@[r as int] == mid[r as int]);
                }
                let ghost vv = self.typ(v);
                let row = self.make(Node::Ext(*l, v, r))?;
                let out = self.make(Node::Record(row))?;
                proof {
                    let sc = self.sc();
                    lemma_spread_l(
                        d@,
                        self.g(),
                        op(exp_view(**e1), 0, sc),
                        *l as nat,
                        op(exp_view(**e2), 0, sc),
                        rv,
                        vv,
                    );
                }
                Ok(out)
            },
            (Exp::Restrict(e1, l), Deriv::Restrict(d1)) => {
                let t1 = self.infer(d, e1, d1)?;
                let &Node::Record(r) = self.tab.node(t1) else {
                    return fail(Rule::Restrict, "not a record");
                };
                let ghost rv = self.row(r);
                let ghost mid = *self;
                let got = self.tab.rm(*l, r);
                proof {
                    self.lemma_table_grew(&mid);
                }
                match got? {
                    Some((_found, rest)) => {
                        let ghost fv = self.typ(_found);
                        let ghost restv = self.row(rest);
                        let out = self.make(Node::Record(rest))?;
                        proof {
                            lemma_restrict(
                                d@,
                                self.g(),
                                op(exp_view(**e1), 0, self.sc()),
                                *l as nat,
                                rv,
                                fv,
                                restv,
                            );
                        }
                        Ok(out)
                    },
                    None => fail(Rule::Restrict, "the row has no such field"),
                }
            },
            _ => fail(Rule::Vtyping, "the derivation does not fit the term"),
        }
    }

    /// `V_Letrec` up to its body.
    pub(super) fn open_letrec(
        &mut self,
        d: &Denv,
        Ghost(e): Ghost<Exp>,
        Ghost(dv): Ghost<Deriv>,
        fs: &Vec<Field>,
        Ghost(e2): Ghost<Exp>,
        row: Id,
        ks: &CSort,
        rks: &CRKind,
        p: Atom,
        q: Atom,
        fields: &Vec<Deriv>,
    ) -> (r: Res<()>)
        requires
            old(self).inv(),
            e matches Exp::Letrec(a, b) && a == *fs && *b == e2,
            decreases_to!(e => *fs),
            decreases_to!(dv => *fields),
            closed(e@, old(self).scope.len() as nat, old(self).hosts@),
        ensures
            final(self).inv(),
            final(self).hosts == old(self).hosts,
            final(self).listed == old(self).listed,
            final(self).tab.grows(&old(self).tab),
            match r {
                Ok(_) => {
                    &&& closed(e2@, final(self).scope.len() as nat, final(self).hosts@)
                    &&& binds_body(d@, old(self).at(e@), final(self).at(e2@), None)
                },
                Err(_) => final(self).g() == old(self).g() && final(self).scope@ == old(self).scope@,
            },
        decreases e, dv, 1nat, 1nat,
    {
        broadcast use group_table;

        let ghost g = self.g();
        let ghost sc = self.sc();
        let ghost scv = self.scope@;
        let ghost hosts = self.hosts@;
        let ghost outer = self.at(e@);
        ensure(
            fn_group_from(Ghost(e), fs, 0),
            Rule::Letrec,
            "the group is not a run of functions",
        )?;
        self.listed_row(Rule::Letrec, row)?;
        let ghost rowv = self.row(row);
        let group = self.make(Node::Record(row))?;
        let ghost groupv = self.typ(group);
        let (vt, vr) = self.quantified(group, None);
        let inner_env = gen_env(d, &vt, &vr, ks, rks);
        let ghost outside = *self;
        self.enter(Rule::Letrec, p, Poly::mono(group))?;
        let got = self.infer_fields(Rule::Letrec, &inner_env, Ghost(e), Ghost(dv), fs, fields);
        let ghost done = *self;
        self.leave();
        proof {
            assert(spec::cons_ctx(p as nat, spec::sch_mono(groupv), g).drop_first() =~= g);
            assert(scv.push(p).drop_last() =~= scv);
            outside.ctx.lemma_grown(outside.tab.nodes@, self.tab.nodes@);
            assert(self.sc() == outside.sc());
            assert(self.after(&outside));
            assert(self.tab.nodes@[row as int] == outside.tab.nodes@[row as int]);
            assert(self.tab.nodes@[group as int] == outside.tab.nodes@[group as int]);
        }
        let got = got?;
        ensure(
            self.tab.same_row(got, row),
            Rule::Letrec,
            "the fields' row is not the group's",
        )?;
        let scheme = Poly { tq: vt, rq: vr, body: group, sk: clone_csort(ks), rk: clone_crkind(rks) };
        let ghost sch = scheme.read(self.tab.nodes@);
        self.enter(Rule::Letrec, q, scheme)?;
        proof {
            let fsv = fields_view(e, *fs, 0);
            let b = exp_view(e2);
            let inner = self.at(e2@);
            assert(inner.g.drop_first() =~= g);
            assert(scv.push(q).drop_last() =~= scv);
            lemma_open_op_fields(fsv, 0, sc, p as nat);
            lemma_fresh_binder_fields(fsv, 1, g, sc, hosts, p as nat);
            lemma_op_fields_shape(fsv, 1, sc);
            lemma_open_op(b, 0, sc, q as nat);
            lemma_fresh_binder(b, 1, g, sc, hosts, q as nat);
            assert forall|t: spec::STyp| #[trigger]
                derivable(d@, inner.g, inner.term, t) implies derivable(d@, outer.g, outer.term, t) by {
                lemma_letrec(
                    d@,
                    g,
                    op_fields(fsv, 1, sc),
                    op(b, 1, sc),
                    t,
                    rowv,
                    sch.tq,
                    sch.rq,
                    sch.sk,
                    sch.rk,
                    p as nat,
                    q as nat,
                );
            }
        }
        Ok(())
    }

    /// `vfield_typing`: each field at its derivation, and the row they build. A group has a field
    /// for each of its functions, so both walks are loops.
    pub(super) fn infer_fields(
        &mut self,
        rule: Rule,
        d: &Denv,
        Ghost(owner): Ghost<Exp>,
        Ghost(dvo): Ghost<Deriv>,
        fs: &Vec<Field>,
        ders: &Vec<Deriv>,
    ) -> (r: Res<Id>)
        requires
            old(self).inv(),
            decreases_to!(owner => *fs),
            decreases_to!(dvo => *ders),
            closed_fields(
                fields_view(owner, *fs, 0),
                old(self).scope.len() as nat,
                old(self).hosts@,
            ),
        ensures
            final(self).after(old(self)),
            r is Ok ==> final(self).tab.is_row(r->Ok_0) && derivable_fields(
                d@,
                final(self).g(),
                op_fields(fields_view(owner, *fs, 0), 0, final(self).sc()),
                final(self).row(r->Ok_0),
            ),
        decreases owner, dvo, 1nat, 0nat,
    {
        broadcast use group_table;

        let ghost g = self.g();
        let ghost sc = self.sc();
        let mut types: Vec<Id> = Vec::new();
        while types.len() < fs.len()
            invariant
                types.len() <= fs.len(),
                types.len() <= ders.len(),
                decreases_to!(owner => *fs),
                decreases_to!(dvo => *ders),
                self.after(old(self)),
                g == self.g(),
                sc == self.sc(),
                closed_fields(
                    fields_view(owner, *fs, types.len() as nat),
                    old(self).scope.len() as nat,
                    old(self).hosts@,
                ),
                forall|k: int|
                    0 <= k < types.len() ==> #[trigger] field_typed(d@, g, sc, &self.tab, *fs, types@, k),
            decreases fs.len() - types.len(),
        {
            broadcast use group_table;

            let i = types.len();
            ensure(i < ders.len(), rule, "a field has no derivation")?;
            proof {
                assert(decreases_to!(owner => fs[i as int].value));
                assert(decreases_to!(dvo => ders[i as int]));
            }
            let ghost before = self.tab;
            let ghost typed = types@;
            let t = self.infer(d, &fs[i].value, &ders[i])?;
            types.push(t);
            proof {
                assert(self.sc() == sc);
                assert forall|k: int| 0 <= k < types.len() implies #[trigger] field_typed(
                    d@,
                    g,
                    sc,
                    &self.tab,
                    *fs,
                    types@,
                    k,
                ) by {
                    if k < i {
                        assert(field_typed(d@, g, sc, &before, *fs, typed, k));
                        assert(self.tab.nodes@[typed[k] as int] == before.nodes@[typed[k] as int]);
                    }
                }
            }
        }
        ensure(ders.len() == fs.len(), rule, "a field has no derivation")?;
        let ghost walked = self.tab;
        let mut row = self.make(Node::Empty)?;
        proof {
            lemma_fields_nil(d@, self.g());
            assert forall|k: int| 0 <= k < types.len() implies #[trigger] field_typed(
                d@,
                g,
                sc,
                &self.tab,
                *fs,
                types@,
                k,
            ) by {
                lemma_field_kept(d@, g, sc, walked, self.tab, *fs, types@, k);
            }
        }
        let mut i = fs.len();
        while i > 0
            invariant
                i <= fs.len(),
                types.len() == fs.len(),
                decreases_to!(owner => *fs),
                self.after(old(self)),
                g == self.g(),
                sc == self.sc(),
                forall|k: int|
                    0 <= k < types.len() ==> #[trigger] field_typed(d@, g, sc, &self.tab, *fs, types@, k),
                self.tab.is_row(row),
                derivable_fields(
                    d@,
                    g,
                    op_fields(fields_view(owner, *fs, i as nat), 0, sc),
                    self.row(row),
                ),
            decreases i,
        {
            broadcast use group_table;

            i -= 1;
            let ghost before = self.tab;
            let ghost restv = self.row(row);
            proof {
                assert(field_typed(d@, g, sc, &self.tab, *fs, types@, i as int));
            }
            let ghost tv = self.typ(types@[i as int]);
            row = self.make(Node::Ext(fs[i].label, types[i], row))?;
            proof {
                let ev = op(exp_view(fs[i as int].value), 0, sc);
                let tail = op_fields(fields_view(owner, *fs, i as nat + 1), 0, sc);
                if fs[i as int].method {
                    lemma_fields_meth(d@, g, fs[i as int].label as nat, ev, tail, tv, restv);
                } else {
                    lemma_fields_cons(d@, g, fs[i as int].label as nat, ev, tail, tv, restv);
                }
                assert forall|k: int| 0 <= k < types.len() implies #[trigger] field_typed(
                    d@,
                    g,
                    sc,
                    &self.tab,
                    *fs,
                    types@,
                    k,
                ) by {
                    lemma_field_kept(d@, g, sc, before, self.tab, *fs, types@, k);
                }
            }
        }
        Ok(row)
    }

    /// `V_Obj`.
    pub(super) fn infer_objects(&mut self, d: &Denv, e: &Exp, dv: &Deriv) -> (r: Res<Id>)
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
            (Exp::Rec(fs), Deriv::Obj { rt, fuel, fields }) => {
                ensure(labels_distinct_from(e, fs, 0), Rule::Obj, "a label repeats")?;
                let rt = *rt;
                self.listed_row(Rule::Obj, rt)?;
                let ghost rtv = self.row(rt);
                let ghost start = self.tab.nodes@;
                let row = self.infer_fields(Rule::Obj, d, Ghost(*e), Ghost(*dv), fs, fields)?;
                proof {
                    assert(self.tab.nodes@[rt as int] == start[rt as int]);
                }
                let ghost rowv = self.row(row);
                let ghost mid = *self;
                let shared = self.tab.row_tail_with(row, rt);
                proof {
                    self.lemma_table_grew(&mid);
                    assert(self.tab.nodes@[row as int] == mid.tab.nodes@[row as int]);
                }
                let shared = shared?;
                ensure(
                    methods_from(fs, 0) == fuel.len(),
                    Rule::Obj,
                    "a method has no fuel",
                )?;
                let ghost sharedv = self.row(shared);
                let ghost mid2 = *self;
                let got = meths_from(&mut self.tab, e, fs, 0, row, shared, fuel, 0);
                proof {
                    self.lemma_table_grew(&mid2);
                    assert(self.tab.nodes@[row as int] == mid2.tab.nodes@[row as int]);
                }
                ensure(got?, Rule::Obj, "a method does not take the shared receiver")?;
                let out = self.make(Node::Record(row))?;
                proof {
                    let fsv = fields_view(*e, *fs, 0);
                    let sc = self.sc();
                    lemma_op_fields_shape(fsv, 0, sc);
                    lemma_meths_op(sharedv, fsv, 0, sc, rowv);
                    lemma_obj(d@, self.g(), op_fields(fsv, 0, sc), rowv, rtv);
                }
                Ok(out)
            },
            _ => fail(Rule::Vtyping, "the derivation does not fit the term"),
        }
    }
}

/// Field `k` has the type of number `types[k]`.
spec fn field_typed(
    d: spec::Denv,
    g: spec::Ctx,
    sc: Seq<nat>,
    tab: &Table,
    fs: Vec<Field>,
    types: Seq<u32>,
    k: int,
) -> bool {
    &&& tab.is_typ(types[k])
    &&& derivable(d, g, op(exp_view(fs[k].value), 0, sc), tab.typ(types[k]))
}

proof fn lemma_field_kept(
    d: spec::Denv,
    g: spec::Ctx,
    sc: Seq<nat>,
    old: Table,
    new: Table,
    fs: Vec<Field>,
    types: Seq<u32>,
    k: int,
)
    requires
        old.wf(),
        new.wf(),
        new.grows(&old),
        field_typed(d, g, sc, &old, fs, types, k),
    ensures
        field_typed(d, g, sc, &new, fs, types, k),
{
    broadcast use group_table;

    assert(new.nodes@[types[k] as int] == old.nodes@[types[k] as int]);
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
pub(super) fn labels_lack(Ghost(owner): Ghost<Exp>, fs: &Vec<Field>, j: usize, l: Label) -> (r: bool)
    requires
        decreases_to!(owner => *fs),
        j <= fs.len(),
    ensures
        r ==> !spec::fs_labels(fields_view(owner, *fs, j as nat)).contains(l as nat),
{
    let mut i = fs.len();
    while i > j
        invariant
            j <= i <= fs.len(),
            decreases_to!(owner => *fs),
            !spec::fs_labels(fields_view(owner, *fs, i as nat)).contains(l as nat),
        decreases i,
    {
        i -= 1;
        if fs[i].label == l {
            return false;
        }
    }
    true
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
    labels_lack(Ghost(*owner), fs, i + 1, fs[i].label) && labels_distinct_from(owner, fs, i + 1)
}

/// `fn_group`: functions under distinct labels.
pub(super) fn fn_group_from(Ghost(owner): Ghost<Exp>, fs: &Vec<Field>, i: usize) -> (r: bool)
    requires
        decreases_to!(owner => *fs),
        i <= fs.len(),
    ensures
        r ==> spec::fn_group(fields_view(owner, *fs, i as nat)),
{
    let mut j = fs.len();
    while j > i
        invariant
            i <= j <= fs.len(),
            decreases_to!(owner => *fs),
            spec::fn_group(fields_view(owner, *fs, j as nat)),
        decreases j,
    {
        j -= 1;
        if fs[j].method || !matches!(fs[j].value, Exp::Abs(_)) || !labels_lack(Ghost(owner), fs, j + 1, fs[j].label) {
            return false;
        }
        proof {
            let f = fs[j as int];
            assert(fields_view(owner, *fs, j as nat) == spec::SFields::Cons(
                f.label as nat,
                Box::new(exp_view(f.value)),
                Box::new(fields_view(owner, *fs, j as nat + 1)),
            ));
        }
    }
    true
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
    tab: &mut Table,
    owner: &Exp,
    fs: &Vec<Field>,
    i: usize,
    at: Id,
    shared: Id,
    fuel: &Vec<u32>,
    j: usize,
) -> (r: Res<bool>)
    requires
        old(tab).wf(),
        old(tab).is_row(at),
        old(tab).is_row(shared),
        decreases_to!(*owner => *fs),
        i <= fs.len(),
        j <= i,
    ensures
        final(tab).wf(),
        final(tab).grows(old(tab)),
        r == Ok::<bool, CertError>(true) ==> spec::meths_shared(
            old(tab).row(shared),
            fields_view(*owner, *fs, i as nat),
            old(tab).row(at),
        ),
    decreases fs.len() - i,
{
    broadcast use group_table;

    if i == fs.len() {
        return Ok(matches!(tab.node(at), Node::Empty));
    }
    let &Node::Ext(l, t, rest) = tab.node(at) else {
        return Ok(false);
    };
    if l != fs[i].label {
        return Ok(false);
    }
    let ghost start = tab.nodes@;
    let ghost tv = tab.typ(t);
    let ghost restv = tab.row(rest);
    let ghost sharedv = tab.row(shared);
    if fs[i].method {
        let n = if j < fuel.len() {
            fuel[j]
        } else {
            0
        };
        if !tab.meth_receiver(n, t, shared)? {
            return Ok(false);
        }
        assert(tab.nodes@[rest as int] == start[rest as int]);
        assert(tab.nodes@[shared as int] == start[shared as int]);
        if !meths_from(tab, owner, fs, i + 1, rest, shared, fuel, j + 1)? {
            return Ok(false);
        }
        proof {
            assert(spec::unroll_receiver(n as nat, tv, sharedv));
        }
        Ok(true)
    } else {
        meths_from(tab, owner, fs, i + 1, rest, shared, fuel, j)
    }
}

} // verus!
