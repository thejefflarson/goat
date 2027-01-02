//! What a number of the certificate's table stands for. A node names its parts by number, and a
//! part must come earlier in the table, so decoding terminates; a node that breaks that, or names
//! a row where a type goes, decodes to a default that no accepted certificate can reach.

use super::*;
use crate::table::Node;
use vstd::prelude::*;

verus! {

pub open spec fn dec_typ(n: Seq<Node>, i: nat) -> STyp
    decreases i,
{
    if i < n.len() {
        match n[i as int] {
            Node::Int => STyp::Int,
            Node::Float => STyp::Float,
            Node::Bool => STyp::Bool,
            Node::Unit => STyp::Unit,
            Node::String => STyp::String,
            Node::Var(a) => STyp::Var(a as nat),
            Node::Bvar(k) => STyp::Bvar(k as nat),
            Node::Arrow(a, b) => if a < i && b < i {
                STyp::Arrow(Box::new(dec_typ(n, a as nat)), Box::new(dec_typ(n, b as nat)))
            } else {
                STyp::Unit
            },
            Node::Record(r) => if r < i {
                STyp::Record(Box::new(dec_row(n, r as nat)))
            } else {
                STyp::Unit
            },
            Node::Mu(b) => if b < i {
                STyp::Mu(Box::new(dec_typ(n, b as nat)))
            } else {
                STyp::Unit
            },
            Node::Grp(w, a) => if a < i {
                STyp::Grp((*w)@, Box::new(dec_typ(n, a as nat)))
            } else {
                STyp::Unit
            },
            Node::Empty | Node::RowVar(_) | Node::Ext(..) | Node::Maybe(..) => STyp::Unit,
        }
    } else {
        STyp::Unit
    }
}

pub open spec fn dec_row(n: Seq<Node>, i: nat) -> SRow
    decreases i,
{
    if i < n.len() {
        match n[i as int] {
            Node::RowVar(a) => SRow::Var(a as nat),
            Node::Ext(l, t, rest) => if t < i && rest < i {
                SRow::Ext(l as nat, Box::new(dec_typ(n, t as nat)), Box::new(dec_row(n, rest as nat)))
            } else {
                SRow::Empty
            },
            Node::Maybe(l, p, t, rest) => if p < i && t < i && rest < i {
                SRow::Maybe(
                    l as nat,
                    Box::new(dec_typ(n, p as nat)),
                    Box::new(dec_typ(n, t as nat)),
                    Box::new(dec_row(n, rest as nat)),
                )
            } else {
                SRow::Empty
            },
            _ => SRow::Empty,
        }
    } else {
        SRow::Empty
    }
}

} // verus!
