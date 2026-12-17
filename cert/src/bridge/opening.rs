//! The atoms a list holds, a term closed under its binders, and a binder's stack of atoms read as
//! the term opened at them.

use crate::spec::*;
use vstd::prelude::*;

verus! {

/// The atoms a list holds, as the specification's `Set<nat>`.
pub open spec fn atoms(v: Seq<u32>) -> Set<nat> {
    Seq::new(v.len(), |i: int| v[i] as nat).to_set()
}

/// Every index of `e` is under `depth` binders and every free name is in `names`.
pub open spec fn closed(e: SExp, depth: nat, names: Set<Atom>) -> bool
    decreases e,
{
    match e {
        SExp::Bvar(n) => n < depth,
        SExp::Fvar(a) => names.contains(a),
        SExp::Abs(b) => closed(*b, depth + 1, names),
        SExp::App(a, b) => closed(*a, depth, names) && closed(*b, depth, names),
        SExp::Let(a, b) => closed(*a, depth, names) && closed(*b, depth + 1, names),
        SExp::Letrec(fs, b) => closed_fields(*fs, depth + 1, names) && closed(*b, depth + 1, names),
        SExp::Rec(fs) => closed_fields(*fs, depth, names),
        SExp::Proj(a, _) => closed(*a, depth, names),
        SExp::Ite(a, b, c) => closed(*a, depth, names) && closed(*b, depth, names) && closed(
            *c,
            depth,
            names,
        ),
        SExp::Bin(a, _, b) => closed(*a, depth, names) && closed(*b, depth, names),
        SExp::ToFloat(a) => closed(*a, depth, names),
        SExp::Con(_, _, a) => closed(*a, depth, names),
        SExp::Match(_, a, ars) => closed(*a, depth, names) && closed_arms(*ars, depth, names),
        SExp::Spread(a, _, b) => closed(*a, depth, names) && closed(*b, depth, names),
        SExp::Restrict(a, _) => closed(*a, depth, names),
        SExp::Fold(a) => closed(*a, depth, names),
        SExp::Unfold(a) => closed(*a, depth, names),
        _ => true,
    }
}

pub open spec fn closed_fields(fs: SFields, depth: nat, names: Set<Atom>) -> bool
    decreases fs,
{
    match fs {
        SFields::Nil => true,
        SFields::Cons(_, e, rest) => closed(*e, depth, names) && closed_fields(*rest, depth, names),
        SFields::Meth(_, e, rest) => closed(*e, depth, names) && closed_fields(*rest, depth, names),
    }
}

pub open spec fn closed_arms(ars: SArms, depth: nat, names: Set<Atom>) -> bool
    decreases ars,
{
    match ars {
        SArms::Nil => true,
        SArms::Else(e) => closed(*e, depth, names),
        SArms::Cons(_, e, rest) => closed(*e, depth + 1, names) && closed_arms(*rest, depth, names),
    }
}

/// `e` under the binder stack `sc` (innermost last), starting at the index `k`: each index the
/// stack binds is replaced by its atom. The executable checker reads an index through the stack
/// instead of opening the body, and this is what it reads.
pub open spec fn op(e: SExp, k: nat, sc: Seq<Atom>) -> SExp
    decreases e,
{
    match e {
        SExp::Bvar(n) => if k <= n && n - k < sc.len() {
            SExp::Fvar(sc[sc.len() - 1 - (n - k)])
        } else {
            e
        },
        SExp::Abs(b) => SExp::Abs(Box::new(op(*b, k + 1, sc))),
        SExp::App(a, b) => SExp::App(Box::new(op(*a, k, sc)), Box::new(op(*b, k, sc))),
        SExp::Let(a, b) => SExp::Let(Box::new(op(*a, k, sc)), Box::new(op(*b, k + 1, sc))),
        SExp::Letrec(fs, b) => SExp::Letrec(
            Box::new(op_fields(*fs, k + 1, sc)),
            Box::new(op(*b, k + 1, sc)),
        ),
        SExp::Rec(fs) => SExp::Rec(Box::new(op_fields(*fs, k, sc))),
        SExp::Proj(a, l) => SExp::Proj(Box::new(op(*a, k, sc)), l),
        SExp::Ite(a, b, c) => SExp::Ite(
            Box::new(op(*a, k, sc)),
            Box::new(op(*b, k, sc)),
            Box::new(op(*c, k, sc)),
        ),
        SExp::Bin(a, o, b) => SExp::Bin(Box::new(op(*a, k, sc)), o, Box::new(op(*b, k, sc))),
        SExp::ToFloat(a) => SExp::ToFloat(Box::new(op(*a, k, sc))),
        SExp::Con(w, tg, a) => SExp::Con(w, tg, Box::new(op(*a, k, sc))),
        SExp::Match(w, a, ars) => SExp::Match(
            w,
            Box::new(op(*a, k, sc)),
            Box::new(op_arms(*ars, k, sc)),
        ),
        SExp::Spread(a, l, b) => SExp::Spread(Box::new(op(*a, k, sc)), l, Box::new(op(*b, k, sc))),
        SExp::Restrict(a, l) => SExp::Restrict(Box::new(op(*a, k, sc)), l),
        SExp::Fold(a) => SExp::Fold(Box::new(op(*a, k, sc))),
        SExp::Unfold(a) => SExp::Unfold(Box::new(op(*a, k, sc))),
        _ => e,
    }
}

pub open spec fn op_fields(fs: SFields, k: nat, sc: Seq<Atom>) -> SFields
    decreases fs,
{
    match fs {
        SFields::Nil => SFields::Nil,
        SFields::Cons(l, e, rest) => SFields::Cons(
            l,
            Box::new(op(*e, k, sc)),
            Box::new(op_fields(*rest, k, sc)),
        ),
        SFields::Meth(l, e, rest) => SFields::Meth(
            l,
            Box::new(op(*e, k, sc)),
            Box::new(op_fields(*rest, k, sc)),
        ),
    }
}

pub open spec fn op_arms(ars: SArms, k: nat, sc: Seq<Atom>) -> SArms
    decreases ars,
{
    match ars {
        SArms::Nil => SArms::Nil,
        SArms::Else(e) => SArms::Else(Box::new(op(*e, k, sc))),
        SArms::Cons(tg, e, rest) => SArms::Cons(
            tg,
            Box::new(op(*e, k + 1, sc)),
            Box::new(op_arms(*rest, k, sc)),
        ),
    }
}

/// With no binder on the stack, a term reads as itself.
pub proof fn lemma_op_empty(e: SExp, k: nat)
    ensures
        op(e, k, Seq::empty()) == e,
    decreases e,
{
    match e {
        SExp::Abs(b) => lemma_op_empty(*b, k + 1),
        SExp::App(a, b) | SExp::Let(a, b) | SExp::Spread(a, _, b) | SExp::Bin(a, _, b) => {
            lemma_op_empty(*a, k);
            lemma_op_empty(*b, k + 1);
            lemma_op_empty(*b, k);
        },
        SExp::Ite(a, b, c) => {
            lemma_op_empty(*a, k);
            lemma_op_empty(*b, k);
            lemma_op_empty(*c, k);
        },
        SExp::Letrec(fs, b) => {
            lemma_op_fields_empty(*fs, k + 1);
            lemma_op_empty(*b, k + 1);
        },
        SExp::Rec(fs) => lemma_op_fields_empty(*fs, k),
        SExp::Proj(a, _) | SExp::ToFloat(a) | SExp::Con(_, _, a) | SExp::Restrict(a, _)
        | SExp::Fold(a) | SExp::Unfold(a) => lemma_op_empty(*a, k),
        SExp::Match(_, a, ars) => {
            lemma_op_empty(*a, k);
            lemma_op_arms_empty(*ars, k);
        },
        _ => {},
    }
}

pub proof fn lemma_op_fields_empty(fs: SFields, k: nat)
    ensures
        op_fields(fs, k, Seq::empty()) == fs,
    decreases fs,
{
    match fs {
        SFields::Nil => {},
        SFields::Cons(_, e, rest) | SFields::Meth(_, e, rest) => {
            lemma_op_empty(*e, k);
            lemma_op_fields_empty(*rest, k);
        },
    }
}

pub proof fn lemma_op_arms_empty(ars: SArms, k: nat)
    ensures
        op_arms(ars, k, Seq::empty()) == ars,
    decreases ars,
{
    match ars {
        SArms::Nil => {},
        SArms::Else(e) => lemma_op_empty(*e, k),
        SArms::Cons(_, e, rest) => {
            lemma_op_empty(*e, k + 1);
            lemma_op_arms_empty(*rest, k);
        },
    }
}

/// Opening the body at the atom `x` is pushing `x` on the stack.
pub proof fn lemma_open_op(e: SExp, k: nat, sc: Seq<Atom>, x: Atom)
    ensures
        open_exp(op(e, k + 1, sc), k, x) == op(e, k, sc.push(x)),
    decreases e,
{
    match e {
        SExp::Abs(b) => lemma_open_op(*b, k + 1, sc, x),
        SExp::App(a, b) | SExp::Spread(a, _, b) | SExp::Bin(a, _, b) => {
            lemma_open_op(*a, k, sc, x);
            lemma_open_op(*b, k, sc, x);
        },
        SExp::Let(a, b) => {
            lemma_open_op(*a, k, sc, x);
            lemma_open_op(*b, k + 1, sc, x);
        },
        SExp::Ite(a, b, c) => {
            lemma_open_op(*a, k, sc, x);
            lemma_open_op(*b, k, sc, x);
            lemma_open_op(*c, k, sc, x);
        },
        SExp::Letrec(fs, b) => {
            lemma_open_op_fields(*fs, k + 1, sc, x);
            lemma_open_op(*b, k + 1, sc, x);
        },
        SExp::Rec(fs) => lemma_open_op_fields(*fs, k, sc, x),
        SExp::Proj(a, _) | SExp::ToFloat(a) | SExp::Con(_, _, a) | SExp::Restrict(a, _)
        | SExp::Fold(a) | SExp::Unfold(a) => lemma_open_op(*a, k, sc, x),
        SExp::Match(_, a, ars) => {
            lemma_open_op(*a, k, sc, x);
            lemma_open_op_arms(*ars, k, sc, x);
        },
        _ => {},
    }
}

pub proof fn lemma_open_op_fields(fs: SFields, k: nat, sc: Seq<Atom>, x: Atom)
    ensures
        open_fields(op_fields(fs, k + 1, sc), k, x) == op_fields(fs, k, sc.push(x)),
    decreases fs,
{
    match fs {
        SFields::Nil => {},
        SFields::Cons(_, e, rest) | SFields::Meth(_, e, rest) => {
            lemma_open_op(*e, k, sc, x);
            lemma_open_op_fields(*rest, k, sc, x);
        },
    }
}

pub proof fn lemma_open_op_arms(ars: SArms, k: nat, sc: Seq<Atom>, x: Atom)
    ensures
        open_arms(op_arms(ars, k + 1, sc), k, x) == op_arms(ars, k, sc.push(x)),
    decreases ars,
{
    match ars {
        SArms::Nil => {},
        SArms::Else(e) => lemma_open_op(*e, k, sc, x),
        SArms::Cons(_, e, rest) => {
            lemma_open_op(*e, k + 1, sc, x);
            lemma_open_op_arms(*rest, k, sc, x);
        },
    }
}

/// A closed term read through a stack of known names has only known free names.
pub proof fn lemma_fv_op(e: SExp, k: nat, sc: Seq<Atom>, names: Set<Atom>)
    requires
        closed(e, k + sc.len(), names),
    ensures
        fv_exp(op(e, k, sc)).subset_of(names.union(sc.to_set())),
    decreases e,
{
    match e {
        SExp::Bvar(n) => {
            if k <= n && n - k < sc.len() {
                assert(sc.contains(sc[sc.len() - 1 - (n - k)]));
            }
        },
        SExp::Abs(b) => lemma_fv_op(*b, k + 1, sc, names),
        SExp::App(a, b) | SExp::Spread(a, _, b) | SExp::Bin(a, _, b) => {
            lemma_fv_op(*a, k, sc, names);
            lemma_fv_op(*b, k, sc, names);
        },
        SExp::Let(a, b) => {
            lemma_fv_op(*a, k, sc, names);
            lemma_fv_op(*b, k + 1, sc, names);
        },
        SExp::Ite(a, b, c) => {
            lemma_fv_op(*a, k, sc, names);
            lemma_fv_op(*b, k, sc, names);
            lemma_fv_op(*c, k, sc, names);
        },
        SExp::Letrec(fs, b) => {
            lemma_fv_op_fields(*fs, k + 1, sc, names);
            lemma_fv_op(*b, k + 1, sc, names);
        },
        SExp::Rec(fs) => lemma_fv_op_fields(*fs, k, sc, names),
        SExp::Proj(a, _) | SExp::ToFloat(a) | SExp::Con(_, _, a) | SExp::Restrict(a, _)
        | SExp::Fold(a) | SExp::Unfold(a) => lemma_fv_op(*a, k, sc, names),
        SExp::Match(_, a, ars) => {
            lemma_fv_op(*a, k, sc, names);
            lemma_fv_op_arms(*ars, k, sc, names);
        },
        _ => {},
    }
}

pub proof fn lemma_fv_op_fields(fs: SFields, k: nat, sc: Seq<Atom>, names: Set<Atom>)
    requires
        closed_fields(fs, k + sc.len(), names),
    ensures
        fv_fields(op_fields(fs, k, sc)).subset_of(names.union(sc.to_set())),
    decreases fs,
{
    match fs {
        SFields::Nil => {},
        SFields::Cons(_, e, rest) | SFields::Meth(_, e, rest) => {
            lemma_fv_op(*e, k, sc, names);
            lemma_fv_op_fields(*rest, k, sc, names);
        },
    }
}

pub proof fn lemma_fv_op_arms(ars: SArms, k: nat, sc: Seq<Atom>, names: Set<Atom>)
    requires
        closed_arms(ars, k + sc.len(), names),
    ensures
        fv_arms(op_arms(ars, k, sc)).subset_of(names.union(sc.to_set())),
    decreases ars,
{
    match ars {
        SArms::Nil => {},
        SArms::Else(e) => lemma_fv_op(*e, k, sc, names),
        SArms::Cons(_, e, rest) => {
            lemma_fv_op(*e, k + 1, sc, names);
            lemma_fv_op_arms(*rest, k, sc, names);
        },
    }
}

/// Reading a term through the binder stack changes neither whether it is a value to generalize
/// nor whether it is a function or a numeral.
pub proof fn lemma_gen_value_op(e: SExp, k: nat, sc: Seq<Atom>)
    ensures
        is_gen_value(op(e, k, sc)) == is_gen_value(e),
        let_open(op(e, k, sc)) == let_open(e),
    decreases e,
{
    match e {
        SExp::Rec(fs) => lemma_gen_fields_op(*fs, k, sc),
        SExp::Letrec(fs, b) => {
            lemma_gen_fields_op(*fs, k + 1, sc);
            lemma_gen_value_op(*b, k + 1, sc);
        },
        SExp::ToFloat(a) | SExp::Fold(a) | SExp::Unfold(a) | SExp::Con(_, _, a) => {
            lemma_gen_value_op(*a, k, sc)
        },
        SExp::Spread(a, _, b) => {
            lemma_gen_value_op(*a, k, sc);
            lemma_gen_value_op(*b, k, sc);
        },
        _ => {},
    }
}

pub proof fn lemma_gen_fields_op(fs: SFields, k: nat, sc: Seq<Atom>)
    ensures
        is_gen_fields(op_fields(fs, k, sc)) == is_gen_fields(fs),
    decreases fs,
{
    match fs {
        SFields::Nil => {},
        SFields::Cons(_, e, rest) | SFields::Meth(_, e, rest) => {
            lemma_gen_value_op(*e, k, sc);
            lemma_gen_fields_op(*rest, k, sc);
        },
    }
}

pub proof fn lemma_op_abs(e: SExp, k: nat, sc: Seq<Atom>)
    ensures
        (op(e, k, sc) is Abs) == (e is Abs),
{
    match e {
        SExp::Bvar(_) => {},
        _ => {},
    }
}

/// Reading fields through the binder stack keeps what a record or a recursive group needs of them.
pub proof fn lemma_op_fields_shape(fs: SFields, k: nat, sc: Seq<Atom>)
    ensures
        no_meth(op_fields(fs, k, sc)) == no_meth(fs),
        fs_labels(op_fields(fs, k, sc)) == fs_labels(fs),
        fn_group(op_fields(fs, k, sc)) == fn_group(fs),
    decreases fs,
{
    match fs {
        SFields::Nil => {},
        SFields::Cons(_, e, rest) | SFields::Meth(_, e, rest) => {
            lemma_op_fields_shape(*rest, k, sc);
            lemma_op_abs(*e, k, sc);
        },
    }
}

/// Reading fields through the binder stack keeps which are methods, so the receiver check
/// reads the same.
pub proof fn lemma_meths_op(rs: SRow, fs: SFields, k: nat, sc: Seq<Atom>, r: SRow)
    ensures
        meths_shared(rs, op_fields(fs, k, sc), r) == meths_shared(rs, fs, r),
    decreases fs,
{
    match fs {
        SFields::Nil => {},
        SFields::Cons(_, _, rest) | SFields::Meth(_, _, rest) => {
            if let SRow::Ext(_, _, r2) = r {
                lemma_meths_op(rs, *rest, k, sc, *r2);
            }
        },
    }
}

/// Reading arms through the binder stack keeps which tags they name and whether they end in an else.
pub proof fn lemma_op_arms_shape(ars: SArms, k: nat, sc: Seq<Atom>)
    ensures
        arms_idx(op_arms(ars, k, sc)) == arms_idx(ars),
        arms_has_else(op_arms(ars, k, sc)) == arms_has_else(ars),
    decreases ars,
{
    match ars {
        SArms::Cons(_, _, rest) => lemma_op_arms_shape(*rest, k, sc),
        _ => {},
    }
}

} // verus!
