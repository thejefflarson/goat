//! The refusal of `foreign` functions a board does not provide (ADR 0029): a
//! module that calls one has an import the board leaves unlinked, and traps.

use crate::Checked;
use crate::error::GoatError;
use crate::hir::walk::for_each_node;
use crate::hir::{Boundary, Expr, ExprKind, Span, Symbol};
use std::collections::{BTreeMap, HashMap, HashSet};

/// A `foreign` function a board provides, with the signature it has there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoardFunction {
    pub module: String,
    pub name: String,
    pub params: Vec<Boundary>,
    pub ret: Boundary,
}

/// Report each place the program names a function `provided` lacks, in source
/// order, whether or not anything runs it. A declaration on its own is allowed,
/// except as the value of an inner block, which hands the function on unnamed.
pub fn refuse_missing(checked: &Checked, provided: &[BoardFunction]) -> Result<(), Vec<GoatError>> {
    let missing = missing_functions(&checked.root, provided);
    let outermost = outermost_lets(&checked.root);
    let mut found: BTreeMap<(usize, usize), (Span, String)> = BTreeMap::new();
    for_each_node(&checked.root, &mut |e| {
        if e.span.in_prelude() {
            return;
        }
        let named = match &e.kind {
            ExprKind::Var { symbol, name } => missing.get(symbol).map(|m| m.message(name)),
            ExprKind::Let {
                symbol,
                name,
                rest: None,
                ..
            } if !outermost.contains(&e.id) => missing.get(symbol).map(|m| m.message(name)),
            _ => None,
        };
        if let Some(message) = named {
            found.insert((e.span.start, e.span.end), (e.span, message));
        }
    });
    if found.is_empty() {
        return Ok(());
    }
    Err(found
        .into_values()
        .map(|(span, message)| GoatError::new(span, message))
        .collect())
}

/// Why a declared function is not one the board provides.
enum Missing<'a> {
    Function,
    Signature(&'a BoardFunction),
}

impl Missing<'_> {
    fn message(&self, name: &str) -> String {
        match self {
            Missing::Function => format!("this board has no `{name}`"),
            Missing::Signature(has) => {
                let params: Vec<&str> = has.params.iter().map(written).collect();
                format!(
                    "this board's `{name}` is `({}) -> {}`",
                    params.join(", "),
                    written(&has.ret)
                )
            }
        }
    }
}

fn written(boundary: &Boundary) -> &str {
    match boundary {
        Boundary::Number => "Number",
        Boundary::Int => "Int",
        Boundary::Bool => "Bool",
        Boundary::Unit => "Unit",
        Boundary::Str => "String",
        Boundary::Foreign(name) => name,
    }
}

fn missing_functions<'a>(
    root: &Expr,
    provided: &'a [BoardFunction],
) -> HashMap<Symbol, Missing<'a>> {
    let mut missing = HashMap::new();
    for_each_node(root, &mut |e| {
        let ExprKind::Let { symbol, value, .. } = &e.kind else {
            return;
        };
        let ExprKind::Foreign {
            module,
            name,
            params,
            ret,
        } = &value.kind
        else {
            return;
        };
        if goat_abi::is_intrinsic(module, name, params, ret) {
            return;
        }
        match provided
            .iter()
            .find(|p| p.module == *module && p.name == *name)
        {
            Some(has) if has.params == *params && has.ret == *ret => {}
            Some(has) => {
                missing.insert(*symbol, Missing::Signature(has));
            }
            None => {
                missing.insert(*symbol, Missing::Function);
            }
        }
    });
    missing
}

/// The `Let`s of the program's own chain of statements.
fn outermost_lets(root: &Expr) -> HashSet<crate::hir::ExprId> {
    let mut found = HashSet::new();
    let mut next = Some(root);
    while let Some(e) = next {
        let ExprKind::Let { rest, .. } = &e.kind else {
            break;
        };
        found.insert(e.id);
        next = rest.as_deref();
    }
    found
}
