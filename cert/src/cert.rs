//! The certificate: a term of the calculus and a derivation of `vtyping` for it
//! (`proofs/Certificate/VTyping.v`), one node per constructor, carrying every choice the declarative
//! rules leave to the proof. The derivation's shape follows the term's; `Conv` is the one node
//! with no term of its own.

use crate::env::{CRKind, CSort, Scheme};
use crate::syntax::*;
use crate::table::{Id, Node};
use vstd::prelude::*;

verus! {

/// A derivation node. Each variant is the `vtyping` constructor of the same name; the fields are
/// that constructor's data, and a type the rule can read off its premises is not repeated. A
/// certificate writes a type `T` and a row `R` as numbers of its table; `tree` writes them out.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub enum Deriv<T = Id, R = Id> {
    /// `V_Var`: the instantiation of the scheme's quantified variables.
    Var {
        cs: Vec<(Atom, T)>,
        cr: Vec<(Atom, R)>,
    },
    /// `V_Num`: the type the numeral is read at.
    Num(T),
    Dec,
    True,
    False,
    Unit,
    Str,
    /// `V_Abs`: the atom the binder opens at, and the parameter's type.
    Abs {
        x: Atom,
        t1: T,
        body: Box<Deriv<T, R>>,
    },
    App(Box<Deriv<T, R>>, Box<Deriv<T, R>>),
    /// `V_Let`: the binding's type, the type `tm` that pins variables the `let` keeps
    /// monomorphic, the sort and row kind chosen for each generalized variable, and the atom
    /// the body opens at.
    Let {
        t1: T,
        tm: T,
        ks: CSort,
        rks: CRKind,
        x: Atom,
        value: Box<Deriv<T, R>>,
        body: Box<Deriv<T, R>>,
    },
    /// `V_LetMono`.
    LetMono {
        x: Atom,
        value: Box<Deriv<T, R>>,
        body: Box<Deriv<T, R>>,
    },
    /// `V_Letrec`: the group's row, the sorts and kinds of its generalized variables, the atom
    /// naming the group record in its fields (`p`) and in the body (`q`), and a derivation per
    /// field.
    Letrec {
        row: R,
        ks: CSort,
        rks: CRKind,
        p: Atom,
        q: Atom,
        fields: Vec<Deriv<T, R>>,
        body: Box<Deriv<T, R>>,
    },
    /// `V_Record`: no field is a method.
    Record(Vec<Deriv<T, R>>),
    /// `V_Obj`: the row `rt` a use adds to the shared receiver, and the unrolling fuel of each
    /// method field, in order.
    Obj {
        rt: R,
        fuel: Vec<u32>,
        fields: Vec<Deriv<T, R>>,
    },
    Proj(Box<Deriv<T, R>>),
    /// `V_Conv`: the target type, the only way a type changes.
    Conv {
        to: T,
        inner: Box<Deriv<T, R>>,
    },
    If(Box<Deriv<T, R>>, Box<Deriv<T, R>>, Box<Deriv<T, R>>),
    ToFloat(Box<Deriv<T, R>>),
    Bin(Box<Deriv<T, R>>, Box<Deriv<T, R>>),
    /// `V_Spread`: the base's row holds the field as a `Maybe` entry.
    Spread(Box<Deriv<T, R>>, Box<Deriv<T, R>>),
    /// `V_SpreadL`: the base's row lacks the field.
    SpreadL(Box<Deriv<T, R>>, Box<Deriv<T, R>>),
    Restrict(Box<Deriv<T, R>>),
    /// `V_Fold` and `V_Unfold`: the body of the recursive type.
    Fold {
        mu_body: T,
        inner: Box<Deriv<T, R>>,
    },
    Unfold {
        mu_body: T,
        inner: Box<Deriv<T, R>>,
    },
    /// `V_Con`: the group's parameters.
    Con {
        ts: Vec<T>,
        inner: Box<Deriv<T, R>>,
    },
    /// `V_Match`: the group's parameters, the result type, and a derivation per arm and for the
    /// else.
    Match {
        ts: Vec<T>,
        result: T,
        scrutinee: Box<Deriv<T, R>>,
        arms: Vec<ArmDeriv<T, R>>,
        default: Option<Box<Deriv<T, R>>>,
    },
}

/// `VA_cons`: the atom the arm's payload binder opens at, and the arm's body.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct ArmDeriv<T = Id, R = Id> {
    pub x: Atom,
    pub body: Deriv<T, R>,
}

/// What a certificate failed at: the `vtyping` constructor of the same name, or the check around
/// the derivation (`Host`, `Program`, `Vtyping` for a node that does not fit its term).
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum Rule {
    Abs,
    App,
    Bin,
    Con,
    Conv,
    Fold,
    If,
    Let,
    LetMono,
    Letrec,
    Match,
    Num,
    Obj,
    Proj,
    Record,
    Restrict,
    Spread,
    SpreadL,
    ToFloat,
    Unfold,
    Var,
    ArmCons,
    ArmElse,
    Host,
    Program,
    Vtyping,
}

/// A program and the evidence that it is well typed: the host names it may call (each at a scheme
/// the host can implement), the table of its types and rows, the term, its type, and the
/// derivation.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct Cert {
    pub host: Vec<(Atom, Scheme)>,
    pub nodes: Vec<Node>,
    pub exp: Exp,
    pub ty: Id,
    pub deriv: Deriv,
}

} // verus!

impl std::fmt::Display for Rule {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Rule::Abs => "V_Abs",
            Rule::App => "V_App",
            Rule::Bin => "V_Bin",
            Rule::Con => "V_Con",
            Rule::Conv => "V_Conv",
            Rule::Fold => "V_Fold",
            Rule::If => "V_If",
            Rule::Let => "V_Let",
            Rule::LetMono => "V_LetMono",
            Rule::Letrec => "V_Letrec",
            Rule::Match => "V_Match",
            Rule::Num => "V_Num",
            Rule::Obj => "V_Obj",
            Rule::Proj => "V_Proj",
            Rule::Record => "V_Record",
            Rule::Restrict => "V_Restrict",
            Rule::Spread => "V_Spread",
            Rule::SpreadL => "V_SpreadL",
            Rule::ToFloat => "V_ToFloat",
            Rule::Unfold => "V_Unfold",
            Rule::Var => "V_Var",
            Rule::ArmCons => "VA_cons",
            Rule::ArmElse => "VA_else",
            Rule::Host => "host",
            Rule::Program => "program",
            Rule::Vtyping => "vtyping",
        })
    }
}

/// Why a certificate did not verify: the rule that failed and the condition it could not meet.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq))]
pub struct CertError {
    pub rule: Rule,
    pub why: &'static str,
}

impl std::fmt::Display for CertError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.rule, self.why)
    }
}

#[cfg(not(verus_keep_ghost))]
impl std::error::Error for CertError {}
