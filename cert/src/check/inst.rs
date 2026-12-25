//! Instantiation: a scheme's bound variables replaced by types and rows, and the decision whether a type is an instance of a scheme.

use super::*;

verus! {

/// The first entry for `a` in an instantiation, if any.
pub fn first_typ(cs: &Vec<(Atom, Id)>, a: Atom, Ghost(n): Ghost<Seq<Node>>) -> (r: Option<Id>)
    requires
        insts_ok(n, cs@),
    ensures
        match r {
            Some(t) => typ_ok(n, t) && spec::lookup(insts(n, cs@), a as nat) == Some(
                spec::dec_typ(n, t as nat),
            ),
            None => spec::lookup(insts(n, cs@), a as nat) == None::<spec::STyp>,
        },
{
    proof {
        assert(insts(n, cs@).skip(0) =~= insts(n, cs@));
    }
    let mut i = 0;
    while i < cs.len()
        invariant
            i <= cs.len(),
            insts_ok(n, cs@),
            forall|j: int| 0 <= j < i ==> cs@[j].0 != a,
        decreases cs.len() - i,
    {
        if cs[i].0 == a {
            proof {
                lemma_lookup_skip(insts(n, cs@), a as nat, i as int);
                let l = insts(n, cs@).skip(i as int);
                assert(l[0] == (a as nat, spec::dec_typ(n, cs@[i as int].1 as nat)));
                assert(typ_ok(n, cs@[i as int].1));
            }
            return Some(cs[i].1);
        }
        i += 1;
    }
    proof {
        lemma_lookup_skip(insts(n, cs@), a as nat, cs@.len() as int);
        assert(insts(n, cs@).skip(cs@.len() as int) =~= Seq::<(nat, spec::STyp)>::empty());
    }
    None
}

pub fn first_row(cr: &Vec<(Atom, Id)>, a: Atom, Ghost(n): Ghost<Seq<Node>>) -> (r: Option<Id>)
    requires
        rinsts_ok(n, cr@),
    ensures
        match r {
            Some(t) => row_ok(n, t) && spec::lookup(rinsts(n, cr@), a as nat) == Some(
                spec::dec_row(n, t as nat),
            ),
            None => spec::lookup(rinsts(n, cr@), a as nat) == None::<spec::SRow>,
        },
{
    proof {
        assert(rinsts(n, cr@).skip(0) =~= rinsts(n, cr@));
    }
    let mut i = 0;
    while i < cr.len()
        invariant
            i <= cr.len(),
            rinsts_ok(n, cr@),
            forall|j: int| 0 <= j < i ==> cr@[j].0 != a,
        decreases cr.len() - i,
    {
        if cr[i].0 == a {
            proof {
                lemma_lookup_skip(rinsts(n, cr@), a as nat, i as int);
                let l = rinsts(n, cr@).skip(i as int);
                assert(l[0] == (a as nat, spec::dec_row(n, cr@[i as int].1 as nat)));
                assert(row_ok(n, cr@[i as int].1));
            }
            return Some(cr[i].1);
        }
        i += 1;
    }
    proof {
        lemma_lookup_skip(rinsts(n, cr@), a as nat, cr@.len() as int);
        assert(rinsts(n, cr@).skip(cr@.len() as int) =~= Seq::<(nat, spec::SRow)>::empty());
    }
    None
}

/// `vinst D s cs cr`: the maps move only quantified variables, each image has its variable's
/// sort or row kind and is locally closed.
pub(super) fn vinst(
    tab: &mut Table,
    d: &Denv,
    s: &Poly,
    cs: &Vec<(Atom, Id)>,
    cr: &Vec<(Atom, Id)>,
) -> (r: Res<bool>)
    requires
        old(tab).wf(),
        insts_ok(old(tab).nodes@, cs@),
        rinsts_ok(old(tab).nodes@, cr@),
    ensures
        final(tab).wf(),
        final(tab).grows(old(tab)),
        r == Ok::<bool, CertError>(true) ==> spec::vinst(
            d@,
            s.read(old(tab).nodes@),
            insts(old(tab).nodes@, cs@),
            rinsts(old(tab).nodes@, cr@),
        ),
{
    broadcast use group_table;

    let ghost n = tab.nodes@;
    let ghost sv = s.read(n);
    let ghost sc = insts(n, cs@);
    let ghost sr = rinsts(n, cr@);
    let mut i = 0;
    while i < cs.len()
        invariant
            i <= cs.len(),
            tab.wf(),
            tab.nodes@ == n,
            sv == s.read(n),
            sc == insts(n, cs@),
            insts_ok(n, cs@),
            forall|j: int| 0 <= j < i ==> sv.tq.contains(sc[j].0),
            forall|j: int| 0 <= j < i ==> spec::lct(0, sc[j].1),
        decreases cs.len() - i,
    {
        assert(typ_ok(n, cs@[i as int].1));
        let meta = tab.meta(cs[i].1);
        if !(set_contains(&s.tq, cs[i].0) && meta.bound == 0) {
            return Ok(false);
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
            tab.wf(),
            tab.nodes@ == n,
            sv == s.read(n),
            sr == rinsts(n, cr@),
            rinsts_ok(n, cr@),
            forall|j: int| 0 <= j < i ==> sv.rq.contains(sr[j].0),
            forall|j: int| 0 <= j < i ==> spec::lcr(0, sr[j].1),
        decreases cr.len() - i,
    {
        assert(row_ok(n, cr@[i as int].1));
        let meta = tab.meta(cr[i].1);
        if !(set_contains(&s.rq, cr[i].0) && meta.bound == 0) {
            return Ok(false);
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
            tab.wf(),
            extends(n, tab.nodes@),
            n == old(tab).nodes@,
            sv == s.read(n),
            sc == insts(n, cs@),
            insts_ok(n, cs@),
            forall|j: int| 0 <= j < i ==> spec::sat(
                d@,
                spec::sortfn_of(sv.sk, ts@[j] as nat),
                spec::tsub_of(sc, ts@[j] as nat),
            ),
        decreases ts.len() - i,
    {
        broadcast use group_table;

        let a = ts[i];
        let t = match first_typ(cs, a, Ghost(n)) {
            Some(t) => {
                assert(tab.nodes@[t as int] == n[t as int]);
                t
            },
            None => tab.intern(Node::Var(a))?,
        };
        let k = sortfn(&s.sk, a);
        if !tab.sat(d, k, t) {
            return Ok(false);
        }
        i += 1;
    }
    let rs = set_items(&s.rq);
    let mut i = 0;
    while i < rs.len()
        invariant
            i <= rs.len(),
            tab.wf(),
            extends(n, tab.nodes@),
            n == old(tab).nodes@,
            sv == s.read(n),
            sr == rinsts(n, cr@),
            rinsts_ok(n, cr@),
            forall|j: int| 0 <= j < i ==> spec::rkok(
                d@,
                spec::rkfn_of(sv.rk, rs@[j] as nat),
                spec::rsub_of(sr, rs@[j] as nat),
            ),
        decreases rs.len() - i,
    {
        broadcast use group_table;

        let a = rs[i];
        let row = match first_row(cr, a, Ghost(n)) {
            Some(row) => {
                assert(tab.nodes@[row as int] == n[row as int]);
                row
            },
            None => tab.intern(Node::RowVar(a))?,
        };
        let k = rkfn(&s.rk, a);
        if !tab.rkok(d, &k, row) {
            return Ok(false);
        }
        i += 1;
    }
    proof {
        assert forall|a: nat| sv.tq.contains(a) implies spec::sat(
            d@,
            spec::sortfn_of(sv.sk, a),
            spec::tsub_of(sc, a),
        ) by {
            broadcast use Set::lemma_map_contains;

            let x = choose|x: u32| s.tq@.contains(x) && x as nat == a;
            assert(ts@.contains(x));
            let j = choose|j: int| 0 <= j < ts@.len() && ts@[j] == x;
        }
        assert forall|a: nat| sv.rq.contains(a) implies spec::rkok(
            d@,
            spec::rkfn_of(sv.rk, a),
            spec::rsub_of(sr, a),
        ) by {
            broadcast use Set::lemma_map_contains;

            let x = choose|x: u32| s.rq@.contains(x) && x as nat == a;
            assert(rs@.contains(x));
            let j = choose|j: int| 0 <= j < rs@.len() && rs@[j] == x;
        }
    }
    Ok(true)
}

} // verus!
