//! The `init`/`update`/`draw` contract: finding the three functions and the decoders they need.

use super::*;
use std::collections::BTreeMap;

const INTERACTIVE_NAMES: [&str; 3] = ["init", "update", "draw"];

/// What a decoder's field in the root record is labelled with, which no source
/// record can spell.
const DECODER_PREFIX: &str = "@";

/// The value span and symbol of each of `INTERACTIVE_NAMES` the root chain
/// binds exactly once; `None` when one is missing or rebound (a rebinding
/// shadows the first, ADR 0003, and the program runs once).
pub(super) fn contract_bindings(root: &Expr) -> Option<[(Symbol, Span); 3]> {
    let mut found: [Vec<(Symbol, Span)>; 3] = Default::default();
    let mut next = Some(root);
    while let Some(Expr {
        kind:
            ExprKind::Let {
                symbol,
                name,
                value,
                rest,
            },
        ..
    }) = next
    {
        if let Some(i) = contract_index(name) {
            found[i].push((*symbol, value.span));
        }
        next = rest.as_deref();
    }
    let [init, update, draw] = found.map(|f| <[_; 1]>::try_from(f).ok().map(|[b]| b));
    Some([init?, update?, draw?])
}

/// The list destructurings of `block` that must join its chain for
/// [`contract_bindings`] to see them, each by its start: in a block that binds
/// all of `INTERACTIVE_NAMES`, those that bind one or have one bound below them.
pub(super) fn contract_chains(block: Node, start_of: impl Fn(&Node) -> usize) -> HashSet<usize> {
    let mut links = Vec::new();
    let mut next = Some(block);
    while let Some(chain) = next.take() {
        for link in chain.children() {
            if link.is_rule(Rule::Destructure) {
                next = link.children().nth(2);
            }
            links.push(link);
        }
    }
    let mut bound = HashSet::new();
    let mut chains = HashSet::new();
    for link in links.into_iter().rev() {
        let mut parts = link.children();
        match link.rule() {
            Some(Rule::Declaration) => {
                let head = required(parts.next(), "a declaration starts with a name");
                bound.extend(contract_index(head.text()));
            }
            Some(Rule::Destructure) => {
                let pattern = required(parts.next(), "destructuring begins with a pattern");
                for item in pattern.children() {
                    let name = match item.rule() {
                        Some(Rule::RestBinding) => {
                            required(item.first_child(), "`...` is followed by a name")
                        }
                        _ => item,
                    };
                    bound.extend(contract_index(name.text()));
                }
                if pattern.is_rule(Rule::ListPattern) && !bound.is_empty() {
                    chains.insert(start_of(&link));
                }
            }
            _ => {}
        }
    }
    if bound.len() < INTERACTIVE_NAMES.len() {
        chains.clear();
    }
    chains
}

fn contract_index(name: &str) -> Option<usize> {
    INTERACTIVE_NAMES.iter().position(|n| *n == name)
}

/// The functions the chain of `Let`s at `root` imports from a `run_once` module.
pub(super) fn run_once_functions(root: &Expr, run_once: &[RunOnce]) -> HashMap<Symbol, RunOnce> {
    let mut found = HashMap::new();
    let mut next = Some(root);
    while let Some(Expr {
        kind:
            ExprKind::Let {
                symbol,
                value,
                rest,
                ..
            },
        ..
    }) = next
    {
        if let ExprKind::Foreign { module, .. } = &value.kind
            && let Some(host) = run_once.iter().find(|r| r.module == *module)
        {
            found.insert(*symbol, host.clone());
        }
        next = rest.as_deref();
    }
    found
}

impl Lower {
    /// Report each place the program names one of the `run_once` functions, in
    /// source order, whether or not anything runs it.
    pub(super) fn refuse_run_once_uses(
        &mut self,
        root: &Expr,
        run_once: &HashMap<Symbol, RunOnce>,
    ) {
        let mut uses = BTreeMap::new();
        for_each_node(root, &mut |e| {
            if let ExprKind::Var { symbol, name } = &e.kind
                && !e.span.in_prelude()
                && let Some(host) = run_once.get(symbol)
            {
                uses.insert((e.span.start, e.span.end), (e.span, name, host));
            }
        });
        for (span, name, RunOnce { module, instead }) in uses.into_values() {
            self.diag.errors.push(GoatError::new(
                span,
                format!(
                    "`{name}` is a {module} command, and a window program (one with `init`, \
                     `update` and `draw`) has no {module}. Return shapes such as `{instead}` \
                     from `draw` instead."
                ),
            ));
        }
    }

    /// End the root chain of an interactive program with the record its three
    /// bindings make, keeping any trailing expression as a discarded value.
    pub(super) fn make_interactive(
        &mut self,
        root: &mut Expr,
        vocab: &Vocab,
    ) -> Option<Interactive> {
        let [init, update, draw] = contract_bindings(root)?;
        let end = Span::in_file(root.span.end, root.span.end, FileId::User);
        let mut uses = Vec::new();
        let mut fields = Vec::new();
        for (name, (symbol, span)) in INTERACTIVE_NAMES.iter().zip([init, update, draw]) {
            let var = self.node(
                end,
                ExprKind::Var {
                    symbol,
                    name: name.to_string(),
                },
            );
            uses.push(ContractBinding {
                span,
                use_id: var.id,
            });
            fields.push((name.to_string(), var));
        }
        let mut decoders = Vec::new();
        for function in vocab.decoders() {
            let Some((symbol, span)) = self.decoder_symbol(root, function) else {
                self.diag.errors.push(GoatError::new(
                    end,
                    format!("the host's prelude must define `{function}` as a function to decode its events"),
                ));
                continue;
            };
            let var = self.node(
                end,
                ExprKind::Var {
                    symbol,
                    name: function.to_string(),
                },
            );
            decoders.push(Decoder {
                function: function.to_string(),
                symbol,
                binding: ContractBinding {
                    span,
                    use_id: var.id,
                },
            });
            fields.push((format!("{DECODER_PREFIX}{function}"), var));
        }
        let tail = self.node(end, ExprKind::Record { fields });
        self.append_to_chain(root, tail, end);
        Some(Interactive {
            init: uses[0],
            update: uses[1],
            draw: uses[2],
            decoders,
        })
    }

    /// The prelude's own binding of `function`, which a program that rebinds
    /// the name does not replace, if that binding is a function, with the span
    /// of its value.
    pub(super) fn decoder_symbol(&self, root: &Expr, function: &str) -> Option<(Symbol, Span)> {
        let symbol = *self.names.prelude_scope.get(function)?;
        let mut next = Some(root);
        while let Some(Expr {
            kind:
                ExprKind::Let {
                    symbol: s,
                    value,
                    rest,
                    ..
                },
            ..
        }) = next
        {
            if *s == symbol {
                return matches!(value.kind, ExprKind::Func { .. }).then_some((symbol, value.span));
            }
            next = rest.as_deref();
        }
        None
    }

    /// Make `tail` the last thing in the chain of `Let`s at `chain`; an
    /// expression already there runs first, its value discarded.
    pub(super) fn append_to_chain(&mut self, chain: &mut Expr, tail: Expr, span: Span) {
        let mut link = chain;
        while matches!(
            &link.kind,
            ExprKind::Let { rest: Some(next), .. } if matches!(next.kind, ExprKind::Let { .. })
        ) {
            let ExprKind::Let {
                rest: Some(next), ..
            } = &mut link.kind
            else {
                unreachable!("the loop condition matched a link with a successor");
            };
            link = next;
        }
        let ExprKind::Let { rest, .. } = &mut link.kind else {
            unreachable!("the chain holds the bindings found above");
        };
        *rest = Some(Box::new(match rest.take() {
            Some(old) => self.discard(span, *old, tail),
            None => tail,
        }));
    }
}
