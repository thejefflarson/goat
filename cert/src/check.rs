//! The certificate checker: `check` follows `vtyping` rule for rule, and is verified against
//! `spec.rs` where it says so. A derivation node is read against the term node it types, the
//! conclusion type of each premise is computed and compared with the shape the rule expects, and
//! the rule's side conditions are decided. `typing` quantifies over every fresh atom for a binder
//! where `vtyping` opens at the one atom the certificate names; a bound variable is resolved
//! through the stack of those atoms, which is the same as opening the body there (`bridge::op`).
//!
//! `infer` is proved sound: whenever it returns a type, the judgement has a derivation in
//! `spec::valid`.

use crate::cert::{ArmDeriv, Cert, CertError, Deriv};
use crate::env::*;
use crate::model::*;
use crate::syntax::*;
#[cfg(verus_keep_ghost)]
use crate::{bridge::*, spec, view::*};
use std::collections::BTreeSet;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

pub type Res<T> = Result<T, CertError>;

#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(dead_code)]
pub struct ExCertError(CertError);

#[verifier::external_body]
fn fail<T>(rule: &'static str, why: &'static str) -> (r: Res<T>)
    ensures
        r is Err,
{
    Err(CertError { rule, why })
}

fn ensure(ok: bool, rule: &'static str, why: &'static str) -> (r: Res<()>)
    ensures
        r is Ok ==> ok,
{
    if ok {
        Ok(())
    } else {
        fail(rule, why)
    }
}

/// The first entry for `a` in an instantiation, if any.
fn first_typ(cs: &Vec<(Atom, Typ)>, a: Atom) -> (r: Option<Typ>)
    ensures
        match r {
            Some(t) => spec::lookup(inst_view(cs@), a as nat) == Some(t@),
            None => spec::lookup(inst_view(cs@), a as nat) == None::<spec::STyp>,
        },
{
    proof {
        assert(inst_view(cs@).skip(0) =~= inst_view(cs@));
    }
    let mut i = 0;
    while i < cs.len()
        invariant
            i <= cs.len(),
            forall|j: int| 0 <= j < i ==> cs@[j].0 != a,
        decreases cs.len() - i,
    {
        if cs[i].0 == a {
            proof {
                lemma_lookup_skip(inst_view(cs@), a as nat, i as int);
                let l = inst_view(cs@).skip(i as int);
                assert(l[0] == (a as nat, cs@[i as int].1@));
            }
            return Some(cs[i].1.clone());
        }
        i += 1;
    }
    proof {
        lemma_lookup_skip(inst_view(cs@), a as nat, cs@.len() as int);
        assert(inst_view(cs@).skip(cs@.len() as int) =~= Seq::<(nat, spec::STyp)>::empty());
    }
    None
}

fn first_row(cr: &Vec<(Atom, Row)>, a: Atom) -> (r: Option<Row>)
    ensures
        match r {
            Some(t) => spec::lookup(rinst_view(cr@), a as nat) == Some(t@),
            None => spec::lookup(rinst_view(cr@), a as nat) == None::<spec::SRow>,
        },
{
    let mut i = 0;
    while i < cr.len()
        invariant
            i <= cr.len(),
            forall|j: int| 0 <= j < i ==> cr@[j].0 != a,
        decreases cr.len() - i,
    {
        if cr[i].0 == a {
            proof {
                lemma_lookup_skip(rinst_view(cr@), a as nat, i as int);
                let l = rinst_view(cr@).skip(i as int);
                assert(l[0] == (a as nat, cr@[i as int].1@));
            }
            return Some(cr[i].1.clone());
        }
        i += 1;
    }
    proof {
        lemma_lookup_skip(rinst_view(cr@), a as nat, cr@.len() as int);
        assert(rinst_view(cr@).skip(cr@.len() as int) =~= Seq::<(nat, spec::SRow)>::empty());
    }
    None
}

/// Simultaneous substitution of the instantiation `cs`, `cr` (the first entry for a variable
/// wins; other variables stay).
fn ap_typ(cs: &Vec<(Atom, Typ)>, cr: &Vec<(Atom, Row)>, t: &Typ) -> (r: Typ)
    ensures
        r@ == spec::ap_typ(inst_view(cs@), rinst_view(cr@), t@),
    decreases t,
{
    match t {
        Typ::Var(a) => match first_typ(cs, *a) {
            Some(t2) => t2,
            None => Typ::Var(*a),
        },
        Typ::Arrow(a, b) => Typ::arrow(ap_typ(cs, cr, a), ap_typ(cs, cr, b)),
        Typ::Record(r) => Typ::record(ap_row(cs, cr, r)),
        Typ::Mu(b) => Typ::mu(ap_typ(cs, cr, b)),
        Typ::Grp(w, a) => Typ::grp(w, ap_typ(cs, cr, a)),
        Typ::Int | Typ::Float | Typ::Bool | Typ::Unit | Typ::String | Typ::Bvar(_) => t.clone(),
    }
}

fn ap_row(cs: &Vec<(Atom, Typ)>, cr: &Vec<(Atom, Row)>, r: &Row) -> (x: Row)
    ensures
        x@ == spec::ap_row(inst_view(cs@), rinst_view(cr@), r@),
    decreases r,
{
    match r {
        Row::Empty => Row::Empty,
        Row::Var(v) => match first_row(cr, *v) {
            Some(row) => row,
            None => Row::Var(*v),
        },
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
fn vinst(d: &Denv, s: &Scheme, cs: &Vec<(Atom, Typ)>, cr: &Vec<(Atom, Row)>) -> (r: bool)
    ensures
        r ==> spec::vinst(d@, s@, inst_view(cs@), rinst_view(cr@)),
{
    let mut i = 0;
    while i < cs.len()
        invariant
            i <= cs.len(),
            forall|j: int| 0 <= j < i ==> s@.tq.contains(inst_view(cs@)[j].0),
            forall|j: int| 0 <= j < i ==> spec::lct(0, inst_view(cs@)[j].1),
        decreases cs.len() - i,
    {
        if !(set_contains(&s.tq, cs[i].0) && lct(0, &cs[i].1)) {
            return false;
        }
        proof {
            lemma_nat_set_contains(s.tq@, cs@[i as int].0);
        }
        i += 1;
    }
    let mut i = 0;
    while i < cr.len()
        invariant
            i <= cr.len(),
            forall|j: int| 0 <= j < i ==> s@.rq.contains(rinst_view(cr@)[j].0),
            forall|j: int| 0 <= j < i ==> spec::lcr(0, rinst_view(cr@)[j].1),
        decreases cr.len() - i,
    {
        if !(set_contains(&s.rq, cr[i].0) && lcr(0, &cr[i].1)) {
            return false;
        }
        proof {
            lemma_nat_set_contains(s.rq@, cr@[i as int].0);
        }
        i += 1;
    }
    let ts = set_items(&s.tq);
    let mut i = 0;
    while i < ts.len()
        invariant
            i <= ts.len(),
            forall|j: int| 0 <= j < i ==> spec::sat(
                d@,
                spec::sortfn_of(s@.sk, ts@[j] as nat),
                spec::tsub_of(inst_view(cs@), ts@[j] as nat),
            ),
        decreases ts.len() - i,
    {
        let a = ts[i];
        let t = match first_typ(cs, a) {
            Some(t) => t,
            None => Typ::Var(a),
        };
        let k = sortfn(&s.sk, a);
        if !sat(d, k, &t) {
            return false;
        }
        i += 1;
    }
    let rs = set_items(&s.rq);
    let mut i = 0;
    while i < rs.len()
        invariant
            i <= rs.len(),
            forall|j: int| 0 <= j < i ==> spec::rkok(
                d@,
                spec::rkfn_of(s@.rk, rs@[j] as nat),
                spec::rsub_of(rinst_view(cr@), rs@[j] as nat),
            ),
        decreases rs.len() - i,
    {
        let r = rs[i];
        let row = match first_row(cr, r) {
            Some(row) => row,
            None => Row::Var(r),
        };
        if !rkok_list(d, &s.rk, r, &row) {
            return false;
        }
        i += 1;
    }
    proof {
        assert forall|a: nat| s@.tq.contains(a) implies spec::sat(
            d@,
            spec::sortfn_of(s@.sk, a),
            spec::tsub_of(inst_view(cs@), a),
        ) by {
            broadcast use Set::lemma_map_contains;

            let x = choose|x: u32| s.tq@.contains(x) && x as nat == a;
            let j = choose|j: int| 0 <= j < ts@.len() && ts@[j] == x;
            assert(ts@.contains(x));
        }
        assert forall|a: nat| s@.rq.contains(a) implies spec::rkok(
            d@,
            spec::rkfn_of(s@.rk, a),
            spec::rsub_of(rinst_view(cr@), a),
        ) by {
            broadcast use Set::lemma_map_contains;

            let x = choose|x: u32| s.rq@.contains(x) && x as nat == a;
            let j = choose|j: int| 0 <= j < rs@.len() && rs@[j] == x;
            assert(rs@.contains(x));
        }
    }
    true
}

/// The typing context. Every extension checks that the name is new, so it stays `uniq`: the
/// newest entry is last. `index` finds a name's position, and `ftvs[i]`, `frvs[i]` are the
/// variables free in the schemes of `entries[0..=i]`, so lookups and generalization do not
/// scan the context.
#[cfg_attr(not(verus_keep_ghost), derive(Default))]
pub struct Ctx {
    entries: Vec<(Atom, Arc<Scheme>)>,
    index: AtomMap,
    ftvs: Vec<BTreeSet<Atom>>,
    frvs: Vec<BTreeSet<Atom>>,
}

spec fn entries_view(es: Seq<(u32, Arc<Scheme>)>) -> spec::Ctx {
    Seq::new(es.len(), |i: int| (es[es.len() - 1 - i].0 as nat, (*es[es.len() - 1 - i].1)@))
}

#[cfg(verus_keep_ghost)]
impl View for Ctx {
    type V = spec::Ctx;

    closed spec fn view(&self) -> spec::Ctx {
        entries_view(self.entries@)
    }
}

#[allow(non_shorthand_field_patterns)]
impl Ctx {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        let n = self.entries.len();
        &&& self.ftvs.len() == n
        &&& self.frvs.len() == n
        &&& forall|i: int|
            0 <= i < n ==> #[trigger] self.index.map().contains_key(self.entries@[i].0)
                && self.index.map()[self.entries@[i].0] == i
        &&& forall|a: u32|
            #[trigger] self.index.map().contains_key(a) ==> self.index.map()[a] < n
                && self.entries@[self.index.map()[a] as int].0 == a
        &&& forall|i: int|
            0 <= i < n ==> nat_set(#[trigger] self.ftvs@[i]@) == spec::ftv_ctx(
                self@.skip(n - 1 - i),
            )
        &&& forall|i: int|
            0 <= i < n ==> nat_set(#[trigger] self.frvs@[i]@) == spec::frv_ctx(
                self@.skip(n - 1 - i),
            )
    }

    pub fn new() -> (c: Ctx)
        ensures
            c@ == Seq::<(nat, spec::SScheme)>::empty(),
    {
        let c = Ctx {
            entries: Vec::new(),
            index: AtomMap::new(),
            ftvs: Vec::new(),
            frvs: Vec::new(),
        };
        proof {
            assert(c@ =~= Seq::<(nat, spec::SScheme)>::empty());
        }
        c
    }

    pub fn has(&self, x: Atom) -> (r: bool)
        ensures
            r == spec::dom(self@).contains(x as nat),
    {
        proof {
            use_type_invariant(self);
            lemma_dom_contains(self@, x as nat);
        }
        let found = self.index.get(x);
        proof {
            if let Some(i) = found {
                let k = self.entries.len() - 1 - i;
                assert(self@[k as int].0 == x as nat);
            }
            if spec::dom(self@).contains(x as nat) {
                let k = choose|k: int| 0 <= k < self@.len() && (#[trigger] self@[k]).0 == x as nat;
                let i = self.entries.len() - 1 - k;
                assert(self.entries@[i as int].0 == x);
            }
        }
        found.is_some()
    }

    pub fn push(&mut self, x: Atom, s: Scheme) -> (r: bool)
        ensures
            r ==> final(self)@ == spec::cons_ctx(x as nat, s@, old(self)@),
            r ==> !spec::dom(old(self)@).contains(x as nat),
            !r ==> final(self)@ == old(self)@,
    {
        proof {
            use_type_invariant(&*self);
        }
        if self.has(x) {
            return false;
        }
        let len = self.entries.len();
        let ghost old_view = self@;
        proof {
            lemma_nat_set_empty();
            assert(len > 0 ==> old_view.skip(0) =~= old_view);
            assert(len == 0 ==> old_view =~= Seq::<(nat, spec::SScheme)>::empty());
            if len > 0 {
                assert(nat_set(self.ftvs@[len as int - 1]@) == spec::ftv_ctx(old_view));
                assert(nat_set(self.frvs@[len as int - 1]@) == spec::frv_ctx(old_view));
            } else {
                assert(spec::ftv_ctx(old_view) == Set::<nat>::empty());
                assert(spec::frv_ctx(old_view) == Set::<nat>::empty());
            }
        }
        let mut vt = if len == 0 {
            set_new()
        } else {
            set_clone(&self.ftvs[len - 1])
        };
        let mut vr = if len == 0 {
            set_new()
        } else {
            set_clone(&self.frvs[len - 1])
        };
        s.ftv(&mut vt);
        s.frv(&mut vr);
        let ghost new_view = spec::cons_ctx(x as nat, s@, old_view);
        proof {
            assert(new_view.drop_first() =~= old_view);
            assert(new_view.len() > 0 && new_view[0] == (x as nat, s@));
            assert(nat_set(vt@) =~= spec::ftv_ctx(new_view));
            assert(nat_set(vr@) =~= spec::frv_ctx(new_view));
        }
        let old = replace(self, Ctx::new());
        proof {
            use_type_invariant(&old);
        }
        let ghost es0 = old.entries@;
        let ghost idx0 = old.index.map();
        let ghost ft0 = old.ftvs@;
        let ghost fr0 = old.frvs@;
        let Ctx { mut entries, mut index, mut ftvs, mut frvs } = old;
        entries.push((x, Arc::new(s)));
        ftvs.push(vt);
        frvs.push(vr);
        index.insert(x, len);
        proof {
            lemma_nat_set_empty();
            lemma_dom_contains(old_view, x as nat);
            assert(entries_view(entries@) =~= new_view);
            assert forall|i: int| 0 <= i < len + 1 implies #[trigger] index.map().contains_key(
                entries@[i].0,
            ) && index.map()[entries@[i].0] == i by {
                if i < len {
                    assert(entries@[i] == es0[i]);
                    let k = len - 1 - i;
                    assert(old_view[k as int].0 == es0[i].0 as nat);
                }
            }
            assert forall|a: u32| #[trigger] index.map().contains_key(a) implies index.map()[a]
                < len + 1 && entries@[index.map()[a] as int].0 == a by {
                if a != x {
                    assert(idx0.contains_key(a));
                }
            }
            assert forall|i: int| 0 <= i < len + 1 implies nat_set(#[trigger] ftvs@[i]@)
                == spec::ftv_ctx(new_view.skip(len as int - i)) by {
                if i < len {
                    assert(new_view.skip(len as int - i) =~= old_view.skip(len as int - 1 - i));
                } else {
                    assert(new_view.skip(0) =~= new_view);
                    if len > 0 {
                        assert(old_view.skip(0) =~= old_view);
                    } else {
                        assert(old_view =~= Seq::<(nat, spec::SScheme)>::empty());
                    }
                }
            }
            assert forall|i: int| 0 <= i < len + 1 implies nat_set(#[trigger] frvs@[i]@)
                == spec::frv_ctx(new_view.skip(len as int - i)) by {
                if i < len {
                    assert(new_view.skip(len as int - i) =~= old_view.skip(len as int - 1 - i));
                } else {
                    assert(new_view.skip(0) =~= new_view);
                    if len > 0 {
                        assert(old_view.skip(0) =~= old_view);
                    } else {
                        assert(old_view =~= Seq::<(nat, spec::SScheme)>::empty());
                    }
                }
            }
        }
        *self = Ctx { entries, index, ftvs, frvs };
        true
    }

    /// The type variables free in some scheme of the context.
    pub fn ftv(&self) -> (out: BTreeSet<Atom>)
        ensures
            nat_set(out@) == spec::ftv_ctx(self@),
    {
        proof {
            use_type_invariant(self);
            lemma_nat_set_empty();
        }
        let len = self.entries.len();
        if len == 0 {
            proof {
                assert(self@ =~= Seq::<(nat, spec::SScheme)>::empty());
            }
            set_new()
        } else {
            proof {
                assert(self@.skip(0) =~= self@);
            }
            set_clone(&self.ftvs[len - 1])
        }
    }

    /// The row variables free in some scheme of the context.
    pub fn frv(&self) -> (out: BTreeSet<Atom>)
        ensures
            nat_set(out@) == spec::frv_ctx(self@),
    {
        proof {
            use_type_invariant(self);
            lemma_nat_set_empty();
        }
        let len = self.entries.len();
        if len == 0 {
            proof {
                assert(self@ =~= Seq::<(nat, spec::SScheme)>::empty());
            }
            set_new()
        } else {
            proof {
                assert(self@.skip(0) =~= self@);
            }
            set_clone(&self.frvs[len - 1])
        }
    }

    pub fn pop(&mut self)
        requires
            old(self)@.len() > 0,
        ensures
            final(self)@ == old(self)@.drop_first(),
    {
        let old = replace(self, Ctx::new());
        proof {
            use_type_invariant(&old);
        }
        let ghost old_view = old@;
        let ghost es0 = old.entries@;
        let ghost idx0 = old.index.map();
        let Ctx { mut entries, mut index, mut ftvs, mut frvs } = old;
        let ghost n = entries@.len();
        let last = entries.pop();
        let _ = ftvs.pop();
        let _ = frvs.pop();
        let Some((x, _)) = last else {
            return;
        };
        index.remove(x);
        proof {
            let new_view = old_view.drop_first();
            assert(entries_view(entries@) =~= new_view);
            assert(x == es0[n as int - 1].0);
            assert forall|i: int| 0 <= i < n - 1 implies #[trigger] index.map().contains_key(
                entries@[i].0,
            ) && index.map()[entries@[i].0] == i by {
                assert(entries@[i] == es0[i]);
                assert(old.index.map().contains_key(old.entries@[i].0));
                assert(old.index.map().contains_key(old.entries@[n as int - 1].0));
                assert(idx0[es0[i].0] == i);
                assert(idx0[x] == n - 1);
            }
            assert forall|a: u32| #[trigger] index.map().contains_key(a) implies index.map()[a]
                < n - 1 && entries@[index.map()[a] as int].0 == a by {
                assert(idx0.contains_key(a));
            }
            assert forall|i: int| 0 <= i < n - 1 implies nat_set(#[trigger] ftvs@[i]@)
                == spec::ftv_ctx(new_view.skip(n as int - 2 - i)) by {
                assert(new_view.skip(n as int - 2 - i) =~= old_view.skip(n as int - 1 - i));
            }
            assert forall|i: int| 0 <= i < n - 1 implies nat_set(#[trigger] frvs@[i]@)
                == spec::frv_ctx(new_view.skip(n as int - 2 - i)) by {
                assert(new_view.skip(n as int - 2 - i) =~= old_view.skip(n as int - 1 - i));
            }
        }
        *self = Ctx { entries, index, ftvs, frvs };
    }

    pub fn get(&self, x: Atom) -> (r: Option<Arc<Scheme>>)
        ensures
            match r {
                Some(s) => spec::binds(x as nat, (*s)@, self@),
                None => !spec::dom(self@).contains(x as nat),
            },
    {
        proof {
            use_type_invariant(self);
            lemma_dom_contains(self@, x as nat);
        }
        match self.index.get(x) {
            Some(i) => {
                proof {
                    let k = self.entries.len() - 1 - i;
                    assert(self@[k as int] == (x as nat, (*self.entries@[i as int].1)@));
                }
                Some(Arc::clone(&self.entries[i].1))
            },
            None => {
                proof {
                    if spec::dom(self@).contains(x as nat) {
                        let k = choose|k: int| 0 <= k < self@.len() && (#[trigger] self@[k]).0 == x as nat;
                        assert(self.entries@[self.entries.len() - 1 - k].0 == x);
                    }
                }
                None
            },
        }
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
    fn atom_of(&self, e: &Exp, rule: &'static str) -> (r: Res<Atom>)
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
    fn enter(&mut self, rule: &'static str, x: Atom, s: Scheme) -> (r: Res<()>)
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

    fn leave(&mut self)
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
    fn quantified(&self, t: &Typ, pin: Option<&Typ>) -> (r: (BTreeSet<Atom>, BTreeSet<Atom>))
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
                ensure(teq_d(d, &t, target), "V_Conv", "the types are not convertible")?;
                proof {
                    lemma_conv(d@, self.ctx@, op(e@, 0, self.sc()), t@, (*target)@);
                }
                Ok(target.clone())
            },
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
                    "V_Num",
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
                    "V_ToFloat",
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
                    None => fail("V_Bin", "no signature of the operator fits"),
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
                self.enter("V_Abs", *x, Scheme::mono(t1.clone()))?;
                let r = self.infer(d, body, bd);
                self.leave();
                proof {
                    assert(spec::cons_ctx(*x as nat, spec::sch_mono(t1@), g).drop_first() =~= g);
                    assert(scv.push(*x).drop_last() =~= scv);
                }
                let t2 = r?;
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
                    return fail("V_App", "the callee is not a function");
                };
                let arg = self.infer(d, a, ad)?;
                ensure(
                    arg.same(&t1),
                    "V_App",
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
                ensure(tc.same(&Typ::Bool), "V_If", "the condition is not a Bool")?;
                let ta = self.infer(d, a, ad)?;
                let tb = self.infer(d, b, bd)?;
                ensure(ta.same(&tb), "V_If", "the branches differ")?;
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
                self.enter("V_LetMono", *x, Scheme::mono(t1.clone()))?;
                let r = self.infer(d, e2, body);
                self.leave();
                proof {
                    assert(spec::cons_ctx(*x as nat, spec::sch_mono(t1@), g).drop_first() =~= g);
                    assert(scv.push(*x).drop_last() =~= scv);
                }
                let t = r?;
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
                ensure(is_gen_value(e1), "V_Let", "the bound term is not a value")?;
                let (vt, vr) = self.quantified(t1, Some(tm));
                ensure(lit_pinned(e1, &vt, ks), "V_Let", "a quantified variable is Literal")?;
                let inner = gen_env(d, &vt, &vr, ks, rks);
                let got = self.infer(&inner, e1, value)?;
                ensure(
                    got.same(t1),
                    "V_Let",
                    "the bound term's type is not the one generalized",
                )?;
                let scheme = Scheme {
                    tq: vt,
                    rq: vr,
                    body: t1.clone(),
                    sk: clone_csort(ks),
                    rk: clone_crkind(rks),
                };
                let ghost sch = scheme@;
                self.enter("V_Let", *x, scheme)?;
                let r = self.infer(d, e2, body);
                self.leave();
                proof {
                    assert(spec::cons_ctx(*x as nat, sch, g).drop_first() =~= g);
                    assert(scv.push(*x).drop_last() =~= scv);
                }
                let t = r?;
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
            _ => fail("vtyping", "the derivation does not fit the term"),
        }
    }

    /// `V_Letrec`, `V_Record`, `V_Proj`, `V_Spread`, `V_SpreadL`, `V_Restrict`.
    fn infer_records(&mut self, d: &Denv, e: &Exp, dv: &Deriv) -> (r: Res<Typ>)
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
    fn infer_fields_from(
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

    /// `V_Con`, `V_Match`.
    fn infer_tags(&mut self, d: &Denv, e: &Exp, dv: &Deriv) -> (r: Res<Typ>)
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
    fn infer_arms_from(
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

    /// `V_Obj`, `V_Fold`, `V_Unfold`.
    fn infer_objects(&mut self, d: &Denv, e: &Exp, dv: &Deriv) -> (r: Res<Typ>)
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



fn no_methods_from(owner: &Exp, fs: &Vec<Field>, i: usize) -> (r: bool)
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
fn labels_lack(owner: &Exp, fs: &Vec<Field>, j: usize, l: Label) -> (r: bool)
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

fn labels_distinct_from(owner: &Exp, fs: &Vec<Field>, i: usize) -> (r: bool)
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
fn fn_group_from(owner: &Exp, fs: &Vec<Field>, i: usize) -> (r: bool)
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

/// The tags `ars` names, in order.
spec fn arm_tags(ars: Arms) -> Seq<nat> {
    Seq::new(ars.cases.len() as nat, |k: int| ars.cases@[k].0 as nat)
}

spec fn names_tag(ars: Arms, u: int) -> bool {
    exists|a: int| 0 <= a < ars.cases.len() && (#[trigger] ars.cases@[a]).0 as int == u
}

proof fn lemma_arms_idx(owner: Exp, ars: Arms, i: nat)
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
fn arms_wf_from(owner: &Exp, ars: &Arms, w: &Gdecl) -> (r: bool)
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
        let (x, t) = &cert.host[i];
        ensure(host_ty_ok(t), "host", "a host name is not at a host type")?;
        let ghost g = checker.ctx@;
        let ghost names0 = names@;
        ensure(
            checker.ctx.push(*x, Scheme::mono(t.clone())),
            "host",
            "a host name repeats",
        )?;
        names.push(*x);
        proof {
            lemma_dom_cons(*x as nat, spec::sch_mono(t@), g);
            lemma_uniq_cons(*x as nat, spec::sch_mono(t@), g);
            assert(hv[i as int] == (*x, t@));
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
        "program",
        "the term is not closed over the host names",
    )?;
    let d0 = Denv::new();
    let t = checker.infer(&d0, &cert.exp, &cert.deriv)?;
    ensure(
        t.same(&cert.ty),
        "program",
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
fn lit_pinned(e: &Exp, vt: &BTreeSet<Atom>, ks: &CSort) -> (r: bool)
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

/// The number of methods among the fields from the `i`th on.
fn methods_from(fs: &Vec<Field>, i: usize) -> (n: usize)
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
fn meths_from(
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

#[verifier::external_body]
fn host_ty_ok(t: &Typ) -> bool {
    host_ty(t)
}

} // verus!
