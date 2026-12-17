//! Instantiation: a scheme's bound variables replaced by types and rows, and the decision whether a type is an instance of a scheme.

use super::*;

verus! {

/// The first entry for `a` in an instantiation, if any.
pub(super) fn first_typ(cs: &Vec<(Atom, Typ)>, a: Atom) -> (r: Option<Typ>)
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

pub(super) fn first_row(cr: &Vec<(Atom, Row)>, a: Atom) -> (r: Option<Row>)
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
pub(super) fn ap_typ(cs: &Vec<(Atom, Typ)>, cr: &Vec<(Atom, Row)>, t: &Typ) -> (r: Typ)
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

pub(super) fn ap_row(cs: &Vec<(Atom, Typ)>, cr: &Vec<(Atom, Row)>, r: &Row) -> (x: Row)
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
pub(super) fn vinst(d: &Denv, s: &Scheme, cs: &Vec<(Atom, Typ)>, cr: &Vec<(Atom, Row)>) -> (r: bool)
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

} // verus!
