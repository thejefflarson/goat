//! The walk down a term's spine: the bodies of binders, the callee of an application and the
//! premise of a conversion. A browser's stack is short and a spine is as long as the program, so
//! `infer` keeps what it owes on the way back up in a vector of frames.
//!
//! `link` is the invariant of that vector: each frame relates the judgement it was pushed at to the
//! judgement below it, so that a derivation of the lower one gives a derivation of the upper one.

use super::*;

verus! {

/// What is left to do for a term once the type of its spine child is known.
pub(super) enum Frame<'a> {
    /// `V_Conv`: convert to this type.
    Conv(Id),
    /// `V_App`: the child is the callee; type the argument and compare.
    App(&'a Exp, &'a Deriv),
    /// `V_Abs`: leave the binder; the type is an arrow from this parameter type.
    Abs(Id),
    /// `V_Let`, `V_LetMono`, `V_Letrec`: leave the binder; the type is the body's.
    Body,
}

/// A frame, then the term and derivation of its spine child.
pub(super) type Step<'a> = (Frame<'a>, &'a Exp, &'a Deriv);

/// The judgement the walk is at, without its type.
#[cfg(verus_keep_ghost)]
pub(super) ghost struct At {
    pub g: spec::Ctx,
    pub scope: Seq<u32>,
    pub term: spec::SExp,
    /// The parameter's type, under a `V_Abs` frame.
    pub param: spec::STyp,
}

#[cfg(verus_keep_ghost)]
type Term = spec::SExp;

// The ghost arguments of executable functions keep a type where the specification is erased.
#[cfg(not(verus_keep_ghost))]
pub(super) type At = ();

#[cfg(not(verus_keep_ghost))]
type Term = ();

pub(super) open spec fn nats(scope: Seq<u32>) -> Seq<nat> {
    scope.map_values(|a: u32| a as nat)
}

pub(super) open spec fn at_ok(hosts: Set<nat>, at: At) -> bool {
    &&& spec::uniq(at.g)
    &&& hosts.subset_of(spec::dom(at.g))
    &&& forall|i: int|
        0 <= i < at.scope.len() ==> spec::dom(at.g).contains(#[trigger] nats(at.scope)[i])
}

/// A derivation of the term under a binder gives one of the binder.
pub(super) open spec fn binds_body(d: spec::Denv, outer: At, inner: At, param: Option<spec::STyp>) -> bool {
    &&& inner.g.len() > 0
    &&& inner.g.drop_first() == outer.g
    &&& inner.scope.len() == outer.scope.len() + 1
    &&& inner.scope.drop_last() == outer.scope
    &&& forall|t: spec::STyp| #[trigger]
        derivable(d, inner.g, inner.term, t) ==> derivable(
            d,
            outer.g,
            outer.term,
            match param {
                Some(a) => spec::STyp::Arrow(Box::new(a), Box::new(t)),
                None => t,
            },
        )
}

pub(super) open spec fn same_context(outer: At, inner: At) -> bool {
    inner.g == outer.g && inner.scope == outer.scope
}

/// `outer` is where `f` was pushed, `inner` where its spine child is typed.
pub(super) open spec fn link(
    d: spec::Denv,
    hosts: Set<nat>,
    root: Exp,
    outer: At,
    f: Frame,
    inner: At,
) -> bool {
    &&& at_ok(hosts, outer)
    &&& match f {
        Frame::Conv(_) => same_context(outer, inner) && inner.term == outer.term,
        Frame::App(a, _) => {
            &&& same_context(outer, inner)
            &&& outer.term == spec::SExp::App(
                Box::new(inner.term),
                Box::new(op(a@, 0, nats(outer.scope))),
            )
            &&& closed(a@, outer.scope.len(), hosts)
            &&& decreases_to!(root => *a)
        },
        Frame::Abs(_) => binds_body(d, outer, inner, Some(outer.param)),
        Frame::Body => binds_body(d, outer, inner, None),
    }
}

impl Checker {
    pub(super) open spec fn at_context(&self) -> At {
        At { g: self.g(), scope: self.scope@, term: spec::SExp::Unit, param: spec::STyp::Unit }
    }

    pub(super) open spec fn at(&self, e: spec::SExp) -> At {
        At {
            g: self.g(),
            scope: self.scope@,
            term: op(e, 0, self.sc()),
            param: spec::STyp::Unit,
        }
    }

    /// `vtyping`: the type of `e` at `dv` in the context, if `dv` derives it.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]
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

        let mut frames: Vec<Frame> = Vec::new();
        let ghost mut ats: Seq<At> = Seq::empty();
        let ghost top = self.at(e@);
        let mut ec = e;
        let mut dc = dv;
        let mut r: Res<Id>;
        loop
            invariant_except_break
                closed(ec@, self.scope.len() as nat, self.hosts@),
                *ec == *e || decreases_to!(*e => *ec),
                *dc == *dv || decreases_to!(*dv => *dc),
            invariant
                self.inv(),
                self.hosts == old(self).hosts,
                self.listed == old(self).listed,
                self.tab.grows(&old(self).tab),
                ats.len() == frames.len(),
                spine_ok(d@, self.hosts@, *e, &self.tab, frames@, ats, self.at(ec@), top),
            ensures
                r is Ok ==> self.tab.is_typ(r->Ok_0) && derivable(
                    d@,
                    self.g(),
                    op(ec@, 0, self.sc()),
                    self.typ(r->Ok_0),
                ),
            decreases *ec, *dc,
        {
            let ghost here = self.at(ec@);
            let ghost before = *self;
            let step = self.step(d, ec, dc);
            proof {
                lemma_grown(d@, self.hosts@, *e, before.tab, self.tab, frames@, ats, here, top);
            }
            match step {
                Err(err) => {
                    r = Err(err);
                    break;
                },
                Ok(None) => {
                    let ghost mid = self.tab;
                    r = self.infer_node(d, ec, dc);
                    proof {
                        assert(self.sc() == before.sc());
                        lemma_grown(d@, self.hosts@, *e, mid, self.tab, frames@, ats, here, top);
                    }
                    break;
                },
                Ok(Some((frame, e2, d2))) => {
                    let ghost outer = At {
                        param: match frame {
                            Frame::Abs(t1) => self.tab.typ(t1),
                            _ => spec::STyp::Unit,
                        },
                        ..here
                    };
                    proof {
                        assert(link(d@, self.hosts@, *e, outer, frame, self.at(e2@)));
                        lemma_push(
                            d@,
                            self.hosts@,
                            *e,
                            self.tab,
                            frames@,
                            ats,
                            here,
                            top,
                            frame,
                            outer,
                            self.at(e2@),
                        );
                        ats = ats.push(outer);
                    }
                    frames.push(frame);
                    ec = e2;
                    dc = d2;
                },
            }
        }
        let ghost mut cur = self.at(ec@);
        while frames.len() > 0
            invariant
                self.inv(),
                self.hosts == old(self).hosts,
                self.listed == old(self).listed,
                self.tab.grows(&old(self).tab),
                ats.len() == frames.len(),
                spine_ok(d@, self.hosts@, *e, &self.tab, frames@, ats, cur, top),
                same_context(cur, self.at(e@)),
                r is Ok ==> self.tab.is_typ(r->Ok_0) && derivable(
                    d@,
                    cur.g,
                    cur.term,
                    self.typ(r->Ok_0),
                ),
            ensures
                frames.len() == 0,
            decreases frames.len(),
        {
            let ghost n = frames.len() - 1;
            let ghost outer = ats[n];
            let ghost before = *self;
            let ghost frames0 = frames@;
            let ghost ats0 = ats;
            proof {
                assert(spine_link(d@, self.hosts@, *e, frames0, ats0, cur, n));
                assert(spine_typed(&self.tab, frames0, ats0, n));
            }
            let Some(frame) = frames.pop() else {
                break;
            };
            proof {
                ats = ats.drop_last();
            }
            r = self.ascend(d, frame, r, Ghost(cur), Ghost(outer), Ghost(*e), Ghost(*dv));
            proof {
                lemma_grown(d@, self.hosts@, *e, before.tab, self.tab, frames0, ats0, cur, top);
                lemma_pop(d@, self.hosts@, *e, self.tab, frames0, ats0, cur, top);
                cur = outer;
            }
        }
        r
    }

    /// What `f` does once its spine child, typed at `inner`, has the type `r`. A binder is left
    /// whether or not the child has one.
    fn ascend(
        &mut self,
        d: &Denv,
        f: Frame,
        r: Res<Id>,
        Ghost(inner): Ghost<At>,
        Ghost(outer): Ghost<At>,
        Ghost(root): Ghost<Exp>,
        Ghost(root_dv): Ghost<Deriv>,
    ) -> (out: Res<Id>)
        requires
            old(self).inv(),
            same_context(inner, old(self).at_context()),
            link(d@, old(self).hosts@, root, outer, f, inner),
            f matches Frame::Abs(t1) ==> old(self).tab.is_typ(t1) && old(self).tab.typ(t1)
                == outer.param,
            r is Ok ==> old(self).tab.is_typ(r->Ok_0) && derivable(
                d@,
                inner.g,
                inner.term,
                old(self).typ(r->Ok_0),
            ),
            f matches Frame::App(a, _) ==> decreases_to!(root => *a),
        ensures
            final(self).inv(),
            final(self).hosts == old(self).hosts,
            final(self).listed == old(self).listed,
            final(self).tab.grows(&old(self).tab),
            same_context(outer, final(self).at_context()),
            out is Ok ==> final(self).tab.is_typ(out->Ok_0) && derivable(
                d@,
                outer.g,
                outer.term,
                final(self).typ(out->Ok_0),
            ),
        decreases root, root_dv, 2nat, 0nat,
    {
        broadcast use group_table;

        let ghost before = *self;
        match f {
            Frame::Conv(target) => match r {
                Ok(t) => self.convert(d, t, target, Ghost(inner.term)),
                Err(err) => Err(err),
            },
            Frame::App(a, ad) => match r {
                Ok(t) => self.apply(d, t, a, ad, Ghost(inner.term)),
                Err(err) => Err(err),
            },
            Frame::Abs(t1) => {
                self.leave_to(Ghost(outer));
                match r {
                    Ok(t2) => {
                        let out = self.make(Node::Arrow(t1, t2));
                        proof {
                            assert(derivable(d@, inner.g, inner.term, before.typ(t2)));
                        }
                        out
                    },
                    Err(err) => Err(err),
                }
            },
            Frame::Body => {
                self.leave_to(Ghost(outer));
                r
            },
        }
    }

    /// Leaves the innermost binder, back to the context of `outer`.
    pub(super) fn leave_to(&mut self, Ghost(outer): Ghost<At>)
        requires
            old(self).inv(),
            at_ok(old(self).hosts@, outer),
            old(self).g().len() > 0,
            old(self).g().drop_first() == outer.g,
            old(self).scope.len() == outer.scope.len() + 1,
            old(self).scope@.drop_last() == outer.scope,
        ensures
            final(self).inv(),
            final(self).g() == outer.g,
            final(self).scope@ == outer.scope,
            final(self).hosts == old(self).hosts,
            final(self).listed == old(self).listed,
            final(self).tab == old(self).tab,
    {
        self.leave();
        proof {
            assert(self.sc() == nats(outer.scope));
        }
    }

    /// The end of `V_Conv`: the conclusion at `target`, given the premise at `t`.
    fn convert(&mut self, d: &Denv, t: Id, target: Id, Ghost(e): Ghost<Term>) -> (r: Res<Id>)
        requires
            old(self).inv(),
            old(self).tab.is_typ(t),
            derivable(d@, old(self).g(), e, old(self).typ(t)),
        ensures
            final(self).after(old(self)),
            r is Ok ==> final(self).tab.is_typ(r->Ok_0) && derivable(
                d@,
                final(self).g(),
                e,
                final(self).typ(r->Ok_0),
            ),
    {
        broadcast use group_table;

        self.listed_typ(Rule::Conv, target)?;
        let ghost mid = *self;
        let same = self.tab.converts(d, t, target);
        proof {
            self.lemma_table_grew(&mid);
        }
        ensure(same?, Rule::Conv, "the types are not convertible")?;
        proof {
            lemma_conv(d@, self.g(), e, self.typ(t), self.typ(target));
        }
        Ok(target)
    }

    /// The end of `V_App`: the callee has type `tf`, the argument is `a`.
    fn apply(
        &mut self,
        d: &Denv,
        tf: Id,
        a: &Exp,
        ad: &Deriv,
        Ghost(f): Ghost<Term>,
    ) -> (r: Res<Id>)
        requires
            old(self).inv(),
            old(self).tab.is_typ(tf),
            closed(a@, old(self).scope.len() as nat, old(self).hosts@),
            derivable(d@, old(self).g(), f, old(self).typ(tf)),
        ensures
            final(self).after(old(self)),
            r is Ok ==> final(self).tab.is_typ(r->Ok_0) && derivable(
                d@,
                final(self).g(),
                spec::SExp::App(Box::new(f), Box::new(op(a@, 0, final(self).sc()))),
                final(self).typ(r->Ok_0),
            ),
        decreases a, ad, 4nat, 0nat,
    {
        broadcast use group_table;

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
        ensure(self.tab.same(arg, t1), Rule::App, "the argument's type is not the parameter's")?;
        proof {
            lemma_app(d@, self.g(), f, op(a@, 0, self.sc()), t1v, t2v);
        }
        Ok(t2)
    }

    /// What `e` at `dv` does before its spine child is typed, or `None` if it has none.
    fn step<'a>(&mut self, d: &Denv, e: &'a Exp, dv: &'a Deriv) -> (r: Res<Option<Step<'a>>>)
        requires
            old(self).inv(),
            closed(e@, old(self).scope.len() as nat, old(self).hosts@),
        ensures
            final(self).inv(),
            final(self).hosts == old(self).hosts,
            final(self).listed == old(self).listed,
            final(self).tab.grows(&old(self).tab),
            match r {
                Ok(Some((f, e2, d2))) => {
                    &&& link(
                        d@,
                        old(self).hosts@,
                        *e,
                        At {
                            param: match f {
                                Frame::Abs(t1) => final(self).typ(t1),
                                _ => spec::STyp::Unit,
                            },
                            ..old(self).at(e@)
                        },
                        f,
                        final(self).at(e2@),
                    )
                    &&& f matches Frame::Abs(t1) ==> final(self).tab.is_typ(t1)
                    &&& closed(e2@, final(self).scope.len() as nat, final(self).hosts@)
                    &&& *e2 == *e || decreases_to!(*e => *e2)
                    &&& decreases_to!(*dv => *d2)
                    &&& decreases_to!(*e => *e2) || *e2 == *e
                },
                _ => final(self).g() == old(self).g() && final(self).scope@ == old(self).scope@,
            },
        decreases e, dv, 2nat, 1nat,
    {
        broadcast use group_table;

        let ghost outer = self.at(e@);
        proof {
            assert(at_ok(self.hosts@, outer)) by {
                assert(nats(self.scope@) == self.sc());
            }
        }
        match (e, dv) {
            (_, Deriv::Conv { to, inner }) => Ok(Some((Frame::Conv(*to), e, inner))),
            (Exp::App(f, a), Deriv::App(fd, ad)) => {
                proof {
                    assert(nats(self.scope@) == self.sc());
                    assert(decreases_to!(*e => **a));
                    assert(decreases_to!(*e => **f));
                }
                Ok(Some((Frame::App(a, ad), f, fd)))
            },
            (Exp::Abs(body), Deriv::Abs { x, t1, body: bd }) => {
                let t1 = self.open_abs(Ghost(*d), Ghost(*e), Ghost(**body), *x, *t1)?;
                proof {
                    assert(decreases_to!(*e => **body));
                }
                Ok(Some((Frame::Abs(t1), body, bd)))
            },
            (Exp::Let(e1, e2), Deriv::LetMono { x, value, body }) => {
                self.open_let_mono(d, Ghost(*e), e1, Ghost(**e2), *x, value)?;
                proof {
                    assert(decreases_to!(*e => **e2));
                }
                Ok(Some((Frame::Body, e2, body)))
            },
            (Exp::Let(e1, e2), Deriv::Let { t1, tm, ks, rks, x, value, body }) => {
                self.open_let(d, Ghost(*e), e1, Ghost(**e2), *t1, *tm, ks, rks, *x, value)?;
                proof {
                    assert(decreases_to!(*e => **e2));
                }
                Ok(Some((Frame::Body, e2, body)))
            },
            (Exp::Letrec(fs, e2), Deriv::Letrec { row, ks, rks, p, q, fields, body }) => {
                self.open_letrec(d, e, dv, fs, Ghost(**e2), *row, ks, rks, *p, *q, fields)?;
                proof {
                    assert(decreases_to!(*e => **e2));
                }
                Ok(Some((Frame::Body, e2, body)))
            },
            _ => Ok(None),
        }
    }

    /// `V_Abs` up to its body.
    fn open_abs(
        &mut self,
        Ghost(d): Ghost<Denv>,
        Ghost(e): Ghost<Exp>,
        Ghost(body): Ghost<Exp>,
        x: Atom,
        t1: Id,
    ) -> (r: Res<Id>)
        requires
            old(self).inv(),
            e matches Exp::Abs(b) && *b == body,
            closed(e@, old(self).scope.len() as nat, old(self).hosts@),
        ensures
            final(self).inv(),
            final(self).hosts == old(self).hosts,
            final(self).listed == old(self).listed,
            final(self).tab == old(self).tab,
            match r {
                Ok(p) => {
                    &&& p == t1
                    &&& final(self).tab.is_typ(t1)
                    &&& closed(body@, final(self).scope.len() as nat, final(self).hosts@)
                    &&& binds_body(
                        d@,
                        old(self).at(e@),
                        final(self).at(body@),
                        Some(final(self).typ(t1)),
                    )
                },
                Err(_) => final(self).g() == old(self).g() && final(self).scope@ == old(self).scope@,
            },
    {
        broadcast use group_table;

        let ghost g = self.g();
        let ghost sc = self.sc();
        let ghost scv = self.scope@;
        let ghost hosts = self.hosts@;
        let ghost outer = self.at(e@);
        self.listed_typ(Rule::Abs, t1)?;
        let ghost t1v = self.typ(t1);
        self.enter(Rule::Abs, x, Poly::mono(t1))?;
        proof {
            let b = exp_view(body);
            let inner = self.at(body@);
            assert(inner.g.drop_first() =~= g);
            assert(scv.push(x).drop_last() =~= scv);
            lemma_open_op(b, 0, sc, x as nat);
            lemma_fresh_binder(b, 1, g, sc, hosts, x as nat);
            assert forall|t: spec::STyp| #[trigger]
                derivable(d@, inner.g, inner.term, t) implies derivable(
                    d@,
                    outer.g,
                    outer.term,
                    spec::STyp::Arrow(Box::new(t1v), Box::new(t)),
                ) by {
                lemma_abs(d@, g, op(b, 1, sc), t1v, t, x as nat);
            }
        }
        Ok(t1)
    }

    /// `V_LetMono` up to its body.
    fn open_let_mono(
        &mut self,
        d: &Denv,
        Ghost(e): Ghost<Exp>,
        e1: &Exp,
        Ghost(e2): Ghost<Exp>,
        x: Atom,
        value: &Deriv,
    ) -> (r: Res<()>)
        requires
            old(self).inv(),
            e matches Exp::Let(a, b) && *a == *e1 && *b == e2,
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
        decreases e1, value, 4nat, 0nat,
    {
        broadcast use group_table;

        let ghost g = self.g();
        let ghost sc = self.sc();
        let ghost scv = self.scope@;
        let ghost hosts = self.hosts@;
        let ghost outer = self.at(e@);
        let t1 = self.infer(d, e1, value)?;
        let ghost t1v = self.typ(t1);
        self.enter(Rule::LetMono, x, Poly::mono(t1))?;
        proof {
            let b = exp_view(e2);
            let inner = self.at(e2@);
            assert(inner.g.drop_first() =~= g);
            assert(scv.push(x).drop_last() =~= scv);
            lemma_open_op(b, 0, sc, x as nat);
            lemma_fresh_binder(b, 1, g, sc, hosts, x as nat);
            assert forall|t: spec::STyp| #[trigger]
                derivable(d@, inner.g, inner.term, t) implies derivable(d@, outer.g, outer.term, t) by {
                lemma_let_mono(d@, g, op(exp_view(*e1), 0, sc), op(b, 1, sc), t1v, t, x as nat);
            }
        }
        Ok(())
    }

    /// `V_Let` up to its body.
    fn open_let(
        &mut self,
        d: &Denv,
        Ghost(e): Ghost<Exp>,
        e1: &Exp,
        Ghost(e2): Ghost<Exp>,
        t1: Id,
        tm: Id,
        ks: &CSort,
        rks: &CRKind,
        x: Atom,
        value: &Deriv,
    ) -> (r: Res<()>)
        requires
            old(self).inv(),
            e matches Exp::Let(a, b) && *a == *e1 && *b == e2,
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
        decreases e1, value, 4nat, 0nat,
    {
        broadcast use group_table;

        let ghost g = self.g();
        let ghost sc = self.sc();
        let ghost scv = self.scope@;
        let ghost hosts = self.hosts@;
        let ghost outer = self.at(e@);
        ensure(is_gen_value(e1), Rule::Let, "the bound term is not a value")?;
        self.listed_typ(Rule::Let, t1)?;
        self.listed_typ(Rule::Let, tm)?;
        let ghost t1v = self.typ(t1);
        let ghost tmv = self.typ(tm);
        let (vt, vr) = self.quantified(t1, Some(tm));
        ensure(lit_pinned(e1, &vt, ks), Rule::Let, "a quantified variable is Literal")?;
        let inner_env = gen_env(d, &vt, &vr, ks, rks);
        let ghost n = self.tab.nodes@;
        let got = self.infer(&inner_env, e1, value)?;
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
        self.enter(Rule::Let, x, scheme)?;
        proof {
            let b = exp_view(e2);
            let inner = self.at(e2@);
            assert(inner.g.drop_first() =~= g);
            assert(scv.push(x).drop_last() =~= scv);
            lemma_open_op(b, 0, sc, x as nat);
            lemma_fresh_binder(b, 1, g, sc, hosts, x as nat);
            lemma_gen_value_op(exp_view(*e1), 0, sc);
            lemma_pin_ctx(tmv, g);
            assert forall|t: spec::STyp| #[trigger]
                derivable(d@, inner.g, inner.term, t) implies derivable(d@, outer.g, outer.term, t) by {
                lemma_let_gen(
                    d@,
                    g,
                    op(exp_view(*e1), 0, sc),
                    op(b, 1, sc),
                    t1v,
                    tmv,
                    t,
                    sch.tq,
                    sch.rq,
                    sch.sk,
                    sch.rk,
                    x as nat,
                );
            }
        }
        Ok(())
    }
}

/// Frame `i` leads to the judgement above it: the next frame's, or `cur` at the top.
pub(super) open spec fn spine_link(
    d: spec::Denv,
    hosts: Set<nat>,
    root: Exp,
    frames: Seq<Frame>,
    ats: Seq<At>,
    cur: At,
    i: int,
) -> bool {
    link(d, hosts, root, ats[i], frames[i], if i + 1 < ats.len() {
        ats[i + 1]
    } else {
        cur
    })
}

/// The type a frame holds reads as the specification's.
pub(super) open spec fn spine_typed(tab: &Table, frames: Seq<Frame>, ats: Seq<At>, i: int) -> bool {
    frames[i] matches Frame::Abs(t1) ==> tab.is_typ(t1) && tab.typ(t1) == ats[i].param
}

/// The frames lead from the judgement `top` to `cur`.
pub(super) open spec fn spine_ok(
    d: spec::Denv,
    hosts: Set<nat>,
    root: Exp,
    tab: &Table,
    frames: Seq<Frame>,
    ats: Seq<At>,
    cur: At,
    top: At,
) -> bool {
    &&& ats.len() == frames.len()
    &&& forall|i: int|
        0 <= i < frames.len() ==> #[trigger] spine_link(d, hosts, root, frames, ats, cur, i)
    &&& forall|i: int| 0 <= i < frames.len() ==> #[trigger] spine_typed(tab, frames, ats, i)
    &&& if frames.len() == 0 {
        same_context(top, cur) && cur.term == top.term
    } else {
        same_context(top, ats[0]) && ats[0].term == top.term
    }
}

/// Growing the table leaves the frames' types as they were.
proof fn lemma_grown(
    d: spec::Denv,
    hosts: Set<nat>,
    root: Exp,
    old_tab: Table,
    tab: Table,
    frames: Seq<Frame>,
    ats: Seq<At>,
    cur: At,
    top: At,
)
    requires
        spine_ok(d, hosts, root, &old_tab, frames, ats, cur, top),
        tab.wf(),
        tab.grows(&old_tab),
    ensures
        spine_ok(d, hosts, root, &tab, frames, ats, cur, top),
{
    broadcast use group_table;

    assert forall|i: int| 0 <= i < frames.len() implies #[trigger] spine_typed(&tab, frames, ats, i) by {
        assert(spine_typed(&old_tab, frames, ats, i));
        if let Frame::Abs(t1) = frames[i] {
            assert(tab.nodes@[t1 as int] == old_tab.nodes@[t1 as int]);
        }
    }
}

proof fn lemma_push(
    d: spec::Denv,
    hosts: Set<nat>,
    root: Exp,
    tab: Table,
    frames: Seq<Frame>,
    ats: Seq<At>,
    cur: At,
    top: At,
    f: Frame,
    outer: At,
    next: At,
)
    requires
        spine_ok(d, hosts, root, &tab, frames, ats, cur, top),
        same_context(cur, outer),
        outer.term == cur.term,
        link(d, hosts, root, outer, f, next),
        f matches Frame::Abs(t1) ==> tab.is_typ(t1) && tab.typ(t1) == outer.param,
    ensures
        spine_ok(d, hosts, root, &tab, frames.push(f), ats.push(outer), next, top),
{
    let fs = frames.push(f);
    let xs = ats.push(outer);
    assert forall|i: int| 0 <= i < fs.len() implies #[trigger] spine_link(
        d,
        hosts,
        root,
        fs,
        xs,
        next,
        i,
    ) by {
        if i < frames.len() {
            assert(spine_link(d, hosts, root, frames, ats, cur, i));
            if i + 1 == frames.len() {
                lemma_link_inner(d, hosts, root, ats[i], frames[i], cur, outer);
            }
        }
    }
    assert forall|i: int| 0 <= i < fs.len() implies #[trigger] spine_typed(&tab, fs, xs, i) by {
        if i < frames.len() {
            assert(spine_typed(&tab, frames, ats, i));
        }
    }
}

/// A link reads only the context and term of the judgement below it.
proof fn lemma_link_inner(
    d: spec::Denv,
    hosts: Set<nat>,
    root: Exp,
    outer: At,
    f: Frame,
    a: At,
    b: At,
)
    requires
        link(d, hosts, root, outer, f, a),
        same_context(a, b),
        a.term == b.term,
    ensures
        link(d, hosts, root, outer, f, b),
{
}

proof fn lemma_pop(
    d: spec::Denv,
    hosts: Set<nat>,
    root: Exp,
    tab: Table,
    frames: Seq<Frame>,
    ats: Seq<At>,
    cur: At,
    top: At,
)
    requires
        spine_ok(d, hosts, root, &tab, frames, ats, cur, top),
        frames.len() > 0,
    ensures
        spine_ok(
            d,
            hosts,
            root,
            &tab,
            frames.drop_last(),
            ats.drop_last(),
            ats.last(),
            top,
        ),
{
    let fs = frames.drop_last();
    let xs = ats.drop_last();
    assert forall|i: int| 0 <= i < fs.len() implies #[trigger] spine_link(
        d,
        hosts,
        root,
        fs,
        xs,
        ats.last(),
        i,
    ) by {
        assert(spine_link(d, hosts, root, frames, ats, cur, i));
    }
    assert forall|i: int| 0 <= i < fs.len() implies #[trigger] spine_typed(&tab, fs, xs, i) by {
        assert(spine_typed(&tab, frames, ats, i));
    }
}

} // verus!
