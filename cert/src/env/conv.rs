//! Conversion: normal forms, `teq`, row removal and the method-receiver check.

use super::*;

verus! {

/// `nfT D T`: drops, from every row of `T` outside a `mu`, each absent entry whose rest `D` says
/// lacks its label (such an entry is no field).
pub fn nf_typ(d: &Denv, t: &Typ) -> (r: Typ)
    ensures
        r@ == spec::nf_typ(d@, t@),
    decreases t,
{
    match t {
        Typ::Arrow(a, b) => Typ::arrow(nf_typ(d, a), nf_typ(d, b)),
        Typ::Record(r) => Typ::record(nf_row(d, r)),
        Typ::Grp(w, a) => Typ::grp(w, nf_typ(d, a)),
        _ => t.clone(),
    }
}

pub fn nf_row(d: &Denv, r: &Row) -> (x: Row)
    ensures
        x@ == spec::nf_row(d@, r@),
    decreases r,
{
    match r {
        Row::Empty | Row::Var(_) => r.clone(),
        Row::Ext(l, t, rest) => Row::ext(*l, nf_typ(d, t), nf_row(d, rest)),
        Row::Maybe(l, p, t, rest) => {
            let rest = nf_row(d, rest);
            if is_abs(p) && rlacks_d(d, *l, &rest) {
                rest
            } else {
                Row::maybe(*l, nf_typ(d, p), nf_typ(d, t), rest)
            }
        },
    }
}

/// A row entry as the canonical form reads it.
pub enum Entry {
    Ext(Label, Typ),
    Maybe(Label, Typ, Typ),
}

fn entry_row(e: Entry, rest: Row) -> (x: Row)
    ensures
        x@ == spec::entry_row(e@, rest@),
{
    match e {
        Entry::Ext(l, t) => Row::ext(l, t, rest),
        Entry::Maybe(l, p, t) => Row::maybe(l, p, t, rest),
    }
}

/// Puts `e` ahead of the first entry of `r` whose label is not smaller, so equal labels keep
/// their order.
fn ins(e: Entry, r: &Row) -> (x: Row)
    ensures
        x@ == spec::ins(e@, r@),
    decreases r,
{
    let label = match &e {
        Entry::Ext(l, _) | Entry::Maybe(l, ..) => *l,
    };
    match r {
        Row::Ext(l2, t, rest) => if *l2 < label {
            Row::ext(*l2, (**t).clone(), ins(e, rest))
        } else {
            entry_row(e, r.clone())
        },
        Row::Maybe(l2, p, t, rest) => if *l2 < label {
            Row::maybe(*l2, (**p).clone(), (**t).clone(), ins(e, rest))
        } else {
            entry_row(e, r.clone())
        },
        _ => entry_row(e, r.clone()),
    }
}

/// A canonical form under `teq`: each row's entries in label order (adjacent entries of distinct
/// labels swap, `req_swap`, `req_swap_em`, `req_swap_mm`; equal labels keep their order), and a
/// present `Maybe` entry written as the field it is (`req_pre`).
fn canon_typ(t: &Typ) -> (x: Typ)
    ensures
        x@ == spec::canon_typ(t@),
    decreases t,
{
    match t {
        Typ::Arrow(a, b) => Typ::arrow(canon_typ(a), canon_typ(b)),
        Typ::Record(r) => Typ::record(canon_row(r)),
        Typ::Mu(b) => Typ::mu(canon_typ(b)),
        Typ::Grp(w, a) => Typ::grp(w, canon_typ(a)),
        _ => t.clone(),
    }
}

fn canon_row(r: &Row) -> (x: Row)
    ensures
        x@ == spec::canon_row(r@),
    decreases r,
{
    match r {
        Row::Ext(l, t, rest) => {
            let t2 = canon_typ(t);
            ins(Entry::Ext(*l, t2), &canon_row(rest))
        },
        Row::Maybe(l, p, t, rest) => {
            let p2 = canon_typ(p);
            let t2 = canon_typ(t);
            let rest2 = canon_row(rest);
            if is_unit(&p2) {
                ins(Entry::Ext(*l, t2), &rest2)
            } else {
                ins(Entry::Maybe(*l, p2, t2), &rest2)
            }
        },
        _ => r.clone(),
    }
}

/// The entry of the canonical form that a field, or an entry with presence `p`, is inserted as.
spec fn canon_entry(l: nat, p: Option<spec::STyp>, t: spec::STyp) -> spec::Entry {
    match p {
        Some(p) => if spec::is_unit(spec::canon_typ(p)) {
            spec::Entry::Ext(l, spec::canon_typ(t))
        } else {
            spec::Entry::Maybe(l, spec::canon_typ(p), spec::canon_typ(t))
        },
        None => spec::Entry::Ext(l, spec::canon_typ(t)),
    }
}

proof fn lemma_ins_commute(a: spec::Entry, b: spec::Entry, r: spec::SRow)
    requires
        spec::entry_label(a) != spec::entry_label(b),
    ensures
        spec::ins(a, spec::ins(b, r)) == spec::ins(b, spec::ins(a, r)),
    decreases r,
{
    reveal_with_fuel(spec::ins, 3);
    match r {
        spec::SRow::Ext(_, _, rest) => {
            lemma_ins_commute(a, b, *rest);
        },
        spec::SRow::Maybe(_, _, _, rest) => {
            lemma_ins_commute(a, b, *rest);
        },
        _ => {},
    }
}

/// An entry's presence, when it has one.
spec fn presence_view(p: Option<Typ>) -> Option<spec::STyp> {
    match p {
        Some(p) => Some(p@),
        None => None,
    }
}

/// The first entry of `r` labelled `l`, and `r` without it: the canonical form of `r` is the
/// canonical form of the rest with that entry inserted.
fn take_entry(l: Label, r: &Row) -> (x: Option<(Option<Typ>, Typ, Row)>)
    ensures
        match x {
            Some((p, t, rest)) => spec::canon_row(r@) == spec::ins(
                canon_entry(l as nat, presence_view(p), t@),
                spec::canon_row(rest@),
            ),
            None => true,
        },
    decreases r,
{
    match r {
        Row::Empty | Row::Var(_) => None,
        Row::Ext(l2, t, rest) => {
            if l == *l2 {
                Some((None, (**t).clone(), (**rest).clone()))
            } else {
                let (p, u, others) = take_entry(l, rest)?;
                proof {
                    lemma_ins_commute(
                        canon_entry(*l2 as nat, None, t@),
                        canon_entry(l as nat, presence_view(p), u@),
                        spec::canon_row(others@),
                    );
                }
                Some((p, u, Row::ext(*l2, (**t).clone(), others)))
            }
        },
        Row::Maybe(l2, q, t, rest) => {
            if l == *l2 {
                Some((Some((**q).clone()), (**t).clone(), (**rest).clone()))
            } else {
                let (p, u, others) = take_entry(l, rest)?;
                proof {
                    lemma_ins_commute(
                        canon_entry(*l2 as nat, Some(q@), t@),
                        canon_entry(l as nat, presence_view(p), u@),
                        spec::canon_row(others@),
                    );
                }
                Some((p, u, Row::maybe(*l2, (**q).clone(), (**t).clone(), others)))
            }
        },
    }
}

/// Whether the two rows have one canonical form, found by matching each entry of `r` with the
/// entry of its label in `s`. It writes no canonical form, and may miss a pair.
fn rows_match(r: &Row, s: &Row) -> (x: bool)
    ensures
        x ==> spec::canon_row(r@) == spec::canon_row(s@),
    decreases r,
{
    match r {
        Row::Empty => matches!(s, Row::Empty),
        Row::Var(a) => match s {
            Row::Var(b) => *a == *b,
            _ => false,
        },
        Row::Ext(l, t, rest) => match take_entry(*l, s) {
            Some((q, u, others)) => {
                let presences = match &q {
                    Some(q) => is_unit(q),
                    None => true,
                };
                let x = presences && canon_eq(t, &u) && rows_match(rest, &others);
                assert(x ==> canon_entry(*l as nat, None, t@) == canon_entry(
                    *l as nat,
                    presence_view(q),
                    u@,
                ));
                x
            },
            None => false,
        },
        Row::Maybe(l, p, t, rest) => match take_entry(*l, s) {
            Some((q, u, others)) => {
                let presences = match &q {
                    Some(q) => canon_eq(p, q),
                    None => is_unit(p),
                };
                let x = presences && canon_eq(t, &u) && rows_match(rest, &others);
                assert(x ==> canon_entry(*l as nat, Some(p@), t@) == canon_entry(
                    *l as nat,
                    presence_view(q),
                    u@,
                ));
                x
            },
            None => false,
        },
    }
}

/// Whether `t` and `t2` have one canonical form.
fn canon_eq(t: &Typ, t2: &Typ) -> (r: bool)
    ensures
        r == (spec::canon_typ(t@) == spec::canon_typ(t2@)),
    decreases t,
{
    match (t, t2) {
        (Typ::Int, Typ::Int) | (Typ::Float, Typ::Float) | (Typ::Bool, Typ::Bool) | (
            Typ::Unit,
            Typ::Unit,
        ) | (Typ::String, Typ::String) => true,
        (Typ::Var(a), Typ::Var(b)) => *a == *b,
        (Typ::Bvar(a), Typ::Bvar(b)) => *a == *b,
        (Typ::Arrow(a, b), Typ::Arrow(c, d)) => canon_eq(a, c) && canon_eq(b, d),
        (Typ::Mu(a), Typ::Mu(b)) => canon_eq(a, b),
        (Typ::Grp(w, a), Typ::Grp(v, b)) => w.same(v) && canon_eq(a, b),
        (Typ::Record(r), Typ::Record(s)) => rows_match(r, s) || canon_row(r).same(&canon_row(s)),
        _ => false,
    }
}

/// `teq`, decided soundly and not completely: equal canonical forms, which accepts every pair
/// `teq` relates by reordering rows, presence rewrites and congruence.
pub fn teq(t: &Typ, t2: &Typ) -> (r: bool)
    ensures
        r == spec::teq(t@, t2@),
{
    canon_eq(t, t2)
}

/// Whether `t` is its own normal form because no row outside a `mu` has an absent entry.
fn all_present(d: &Denv, t: &Typ) -> (r: bool)
    ensures
        r ==> spec::nf_typ(d@, t@) == t@,
    decreases t,
{
    match t {
        Typ::Arrow(a, b) => all_present(d, a) && all_present(d, b),
        Typ::Record(r) => all_present_row(d, r),
        Typ::Grp(_, a) => all_present(d, a),
        _ => true,
    }
}

fn all_present_row(d: &Denv, r: &Row) -> (x: bool)
    ensures
        x ==> spec::nf_row(d@, r@) == r@,
    decreases r,
{
    match r {
        Row::Empty | Row::Var(_) => true,
        Row::Ext(_, t, rest) => all_present(d, t) && all_present_row(d, rest),
        Row::Maybe(_, p, t, rest) => !is_abs(p) && all_present(d, p) && all_present(d, t)
            && all_present_row(d, rest),
    }
}

/// `teqD D T T'`: `teq` of the two normal forms.
pub fn teq_d(d: &Denv, t: &Typ, t2: &Typ) -> (r: bool)
    ensures
        r == spec::teq_d(d@, t@, t2@),
{
    let written = if all_present(d, t) {
        None
    } else {
        Some(nf_typ(d, t))
    };
    let written2 = if all_present(d, t2) {
        None
    } else {
        Some(nf_typ(d, t2))
    };
    let normal = match &written {
        Some(n) => n,
        None => t,
    };
    let normal2 = match &written2 {
        Some(n) => n,
        None => t2,
    };
    teq(normal, normal2)
}

/// `rm l R T R'`: the first field `l` of `R` is `T`, and `R'` is `R` without it. A `Maybe` entry
/// is a present `l` only when its presence is `Unit`.
#[allow(clippy::manual_map)]
pub fn rm(l: Label, r: &Row) -> (x: Option<(Typ, Row)>)
    ensures
        match x {
            Some((t, rest)) => spec::rmf(l as nat, r@) == Some((t@, rest@)),
            None => spec::rmf(l as nat, r@) == None::<(spec::STyp, spec::SRow)>,
        },
    decreases r,
{
    match r {
        Row::Empty | Row::Var(_) => None,
        Row::Ext(l2, t, rest) => {
            if l == *l2 {
                Some(((**t).clone(), (**rest).clone()))
            } else {
                match rm(l, rest) {
                    Some((t0, r0)) => Some((t0, Row::ext(*l2, (**t).clone(), r0))),
                    None => None,
                }
            }
        },
        Row::Maybe(l2, p, t, rest) => {
            if l == *l2 {
                if is_unit(p) {
                    Some(((**t).clone(), (**rest).clone()))
                } else {
                    None
                }
            } else {
                match rm(l, rest) {
                    Some((t0, r0)) => Some((t0, Row::maybe(*l2, (**p).clone(), (**t).clone(), r0))),
                    None => None,
                }
            }
        },
    }
}

/// The row with `rt` for its empty tail (`row_tail_with`).
pub fn row_tail_with(r: &Row, rt: &Row) -> (x: Row)
    ensures
        x@ == spec::row_tail_with(r@, rt@),
    decreases r,
{
    match r {
        Row::Empty => rt.clone(),
        Row::Var(_) => r.clone(),
        Row::Ext(l, t, rest) => Row::ext(*l, (**t).clone(), row_tail_with(rest, rt)),
        Row::Maybe(l, p, t, rest) => {
            Row::maybe(*l, (**p).clone(), (**t).clone(), row_tail_with(rest, rt))
        },
    }
}

/// `receives`: `unroll_eq` relates a parameter to the row by `teq`, not `teqD`.
fn receives(a: &Typ, rs: &Row) -> (r: bool)
    ensures
        r ==> spec::receives(a@, rs@),
{
    let shared = Typ::record(rs.clone());
    match a {
        Typ::Mu(b) => match open_typ(0, a, b) {
            Some(unrolled) => teq(&unrolled, &shared),
            None => false,
        },
        _ => teq(a, &shared),
    }
}

/// `unroll_receiver`: `t` is a function from the receiver after at most `fuel` unrollings of a
/// leading `mu`. Unrolling the parameter takes no fuel.
pub fn meth_receiver(fuel: u32, t: &Typ, rs: &Row) -> (r: bool)
    ensures
        r ==> spec::unroll_receiver(fuel as nat, t@, rs@),
{
    let mut cur = t.clone();
    let mut n = fuel;
    loop
        invariant
            spec::unroll_receiver(n as nat, cur@, rs@) ==> spec::unroll_receiver(
                fuel as nat,
                t@,
                rs@,
            ),
        decreases n,
    {
        match &cur {
            Typ::Arrow(a, _) => return receives(a, rs),
            Typ::Mu(b) => {
                if n == 0 {
                    return false;
                }
                match open_typ(0, &cur, b) {
                    Some(next) => {
                        cur = next;
                        n -= 1;
                    },
                    None => return false,
                }
            },
            _ => return false,
        }
    }
}

} // verus!
