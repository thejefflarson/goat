//! Pruning the prelude down to the definitions a program reaches, and grafting a program onto it.

use super::*;
use crate::invariant::required;

/// The names bound by the chain of `Let`s that starts at `root`.
pub(super) fn defined_names(root: &Expr) -> HashMap<String, Symbol> {
    let mut names = HashMap::new();
    let mut next = Some(root);
    while let Some(Expr {
        kind: ExprKind::Let {
            symbol, name, rest, ..
        },
        ..
    }) = next
    {
        names.insert(name.clone(), *symbol);
        next = rest.as_deref();
    }
    names
}

/// A program's chain with the prelude definitions it never reaches removed.
pub struct Pruned {
    pub root: Expr,
    /// The tags the dropped definitions match, which still count as matched.
    pub matched: HashSet<String>,
    /// Every tag the dropped definitions name, bar a host decoder's, which
    /// mono numbers whether or not the code that names it runs.
    pub tags: BTreeSet<String>,
}

/// `root` without the prelude definitions its program never reaches, by name
/// and transitively. Foreign declarations, `_` bindings and the host's
/// `decoders` stay, since a host, a side effect or the interactive contract
/// may depend on them; `decoder_names` are the host's decoder functions. The
/// definitions named in `keep` stay whether or not the program reaches them.
pub fn prune_unreached_prelude(
    root: Expr,
    decoders: &[Decoder],
    decoder_names: &[&str],
    keep: &[&str],
) -> Pruned {
    let mut shells: Vec<Expr> = Vec::new();
    let mut cur = root;
    let mut dangling = false;
    while cur.span.in_prelude() {
        let ExprKind::Let { rest, .. } = &mut cur.kind else {
            break;
        };
        let Some(next) = rest.take() else {
            dangling = true;
            break;
        };
        shells.push(cur);
        cur = *next;
    }
    if dangling {
        shells.push(cur);
        let kept = vec![true; shells.len()];
        return rebuild_chain(shells, None, &kept, decoder_names);
    }
    let tail = cur;

    let index: HashMap<Symbol, usize> = shells
        .iter()
        .enumerate()
        .filter_map(|(i, shell)| match &shell.kind {
            ExprKind::Let { symbol, .. } => Some((*symbol, i)),
            _ => None,
        })
        .collect();
    let by_name: HashMap<&str, usize> = shells
        .iter()
        .enumerate()
        .filter_map(|(i, shell)| match &shell.kind {
            ExprKind::Let { name, .. } => Some((name.as_str(), i)),
            _ => None,
        })
        .collect();
    let mut kept = vec![false; shells.len()];
    let mut pending = Vec::new();
    let reach = |expr: &Expr, kept: &mut Vec<bool>, pending: &mut Vec<usize>| {
        for_each_node(expr, &mut |e| {
            let reached = match &e.kind {
                ExprKind::Var { symbol, .. } => index.get(symbol).into_iter().copied().collect(),
                ExprKind::Builtin(builtin) => builtin
                    .helpers()
                    .iter()
                    .filter_map(|name| by_name.get(name).copied())
                    .collect(),
                _ => Vec::new(),
            };
            for i in reached {
                if !std::mem::replace(&mut kept[i], true) {
                    pending.push(i);
                }
            }
        });
    };
    reach(&tail, &mut kept, &mut pending);
    for decoder in decoders {
        if let Some(&i) = index.get(&decoder.symbol)
            && !std::mem::replace(&mut kept[i], true)
        {
            pending.push(i);
        }
    }
    for (i, shell) in shells.iter().enumerate() {
        if let ExprKind::Let { name, value, .. } = &shell.kind
            && (name == "_"
                || keep.contains(&name.as_str())
                || matches!(value.kind, ExprKind::Foreign { .. }))
            && !kept[i]
        {
            kept[i] = true;
            pending.push(i);
        }
    }
    while let Some(i) = pending.pop() {
        if let ExprKind::Let { value, .. } = &shells[i].kind {
            reach(value, &mut kept, &mut pending);
        }
    }
    rebuild_chain(shells, Some(tail), &kept, decoder_names)
}

/// Relink the `kept` shells in order ahead of `tail`, collecting the tags the
/// others name.
pub(super) fn rebuild_chain(
    shells: Vec<Expr>,
    tail: Option<Expr>,
    kept: &[bool],
    decoder_names: &[&str],
) -> Pruned {
    let mut matched = HashSet::new();
    let mut tags = BTreeSet::new();
    let mut acc = tail.map(Box::new);
    for (shell, keep) in shells.into_iter().zip(kept).rev() {
        if *keep {
            let mut shell = shell;
            if let ExprKind::Let { rest, .. } = &mut shell.kind {
                *rest = acc.take();
            }
            acc = Some(Box::new(shell));
        } else if let ExprKind::Let { name, value, .. } = &shell.kind {
            let numbered = !decoder_names.contains(&name.as_str());
            for_each_node(value, &mut |e| match &e.kind {
                ExprKind::Match { arms, .. } => {
                    for arm in arms {
                        matched.insert(arm.pattern.tag.clone());
                        if numbered {
                            tags.insert(arm.pattern.tag.clone());
                        }
                    }
                }
                ExprKind::Tag { name, .. } if numbered => {
                    tags.insert(name.clone());
                }
                _ => {}
            });
        }
    }
    Pruned {
        root: *required(acc, "a kept link or a tail remains"),
        matched,
        tags,
    }
}

/// Make `user` the `rest` of the last `Let` in the chain at `prelude`.
pub(super) fn graft(prelude: &mut Expr, user: Expr) -> Result<(), GoatError> {
    match &mut prelude.kind {
        ExprKind::Let {
            rest: Some(rest), ..
        } => graft(rest, user),
        ExprKind::Let { rest, .. } => {
            *rest = Some(Box::new(user));
            Ok(())
        }
        _ => Err(GoatError::new(
            prelude.span,
            "the prelude may only contain definitions",
        )),
    }
}
