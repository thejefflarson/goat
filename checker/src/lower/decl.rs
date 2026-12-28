//! Declarations: local bindings, functions, records, destructuring, and foreign imports.

use super::lists::{Leftover, ListPattern, Then, literal_items, literal_len};
use super::matches::is_program_literal;
use super::tries;
use super::*;
use crate::invariant::required;

/// One link of a block's spine: a name bound to a value for what follows. A
/// `;`-sequenced statement binds its value to a name nothing can mention
/// (`symbol` is `None` until the link is built).
pub(super) struct Binding {
    pub(super) span: Span,
    pub(super) symbol: Option<Symbol>,
    pub(super) name: String,
    pub(super) value: Expr,
}

impl Binding {
    pub(super) fn new(span: Span, symbol: Symbol, name: &str, value: Expr) -> Binding {
        Binding {
            span,
            symbol: Some(symbol),
            name: name.to_string(),
            value,
        }
    }
}

/// What a block's spine still has to build around what follows.
pub(super) enum Link {
    Bind(Binding),
    Fields(Symbol, String, RecordPattern),
}

/// The parts of `pattern = value rest`, with the value lowered.
struct Destructured<'i> {
    pattern: Node<'i>,
    value: Expr,
    source: Symbol,
    rest: Option<Node<'i>>,
}

/// A `foreign` declaration with no signature declares a type.
pub(super) fn is_foreign_type(decl: &Node) -> bool {
    !decl.children().any(|child| child.is_rule(Rule::FnType))
}

/// The names a `{x, y, ...rest}` pattern binds: `(symbol, name, span)` each.
pub(super) struct RecordPattern {
    fields: Vec<(Symbol, String, Span)>,
    rest: Option<(Symbol, String, Span)>,
}

impl Lower {
    /// A binding that is an operand, scoped over the expression after it.
    pub(super) fn lower_local(&mut self, pair: Node) -> Expr {
        let span = self.span_of(&pair);
        let mut inner = pair.children();
        let declaration = required(inner.next(), "a local begins with a declaration");
        let rest = inner.next();
        self.names.scopes.push();
        self.reserve_local(&declaration, rest);
        let mut binding = self.lower_declaration_head(declaration);
        binding.span = span;
        let rest = rest.map(|p| self.lower_expr(p));
        self.names.scopes.pop();
        self.names.scopes.pop();
        self.bound(binding, rest)
    }

    /// A function that is an operand is in one group with the block after it.
    fn reserve_local(&mut self, declaration: &Node, rest: Option<Node>) {
        let mut parts = declaration.children();
        let head = required(parts.next(), "a declaration starts with a name");
        if !is_program_literal(&required(parts.next(), "a declaration has a value")) {
            return;
        }
        let mut seen = HashSet::new();
        self.reserve(&head, &mut seen);
        if let Some(rest) = rest {
            self.names.continuations.insert(self.span_of(&rest).start);
            self.reserve_block(rest, &mut seen);
        }
    }

    /// Bind the declaration's name in a new scope, which the caller pops once
    /// the bindings and statements after it are lowered, and lower its value.
    pub(super) fn lower_declaration_head(&mut self, pair: Node) -> Binding {
        let span = self.span_of(&pair);
        let mut inner = pair.children();
        let name_pair = required(inner.next(), "declaration starts with a name");
        let name = name_pair.text().to_string();
        let value_pair = required(inner.next(), "declaration has a value");

        let shadows_builtin = Builtin::named(&name).is_some();
        if self.file == FileId::User
            && (self.names.prelude_scope.contains_key(&name) || shadows_builtin)
        {
            self.diag.warnings.push(GoatError::new(
                self.span_of(&name_pair),
                format!("`{name}` replaces the built-in `{name}`"),
            ));
        }
        self.names.scopes.push();
        let (symbol, value) = if is_program_literal(&value_pair) {
            let start = self.span_of(&name_pair).start;
            let symbol = match self.names.grouped.remove(&start).flatten() {
                Some(symbol) => {
                    self.bind_as(&name, symbol);
                    symbol
                }
                None => self.bind(&name),
            };
            (symbol, self.lower_expr(value_pair))
        } else {
            let value = if value_pair.is_rule(Rule::ForeignDecl) && is_foreign_type(&value_pair) {
                let symbol = self.bind(&name);
                let value = self.lower_foreign_type(value_pair, &name, symbol);
                return Binding {
                    span,
                    symbol: Some(symbol),
                    name,
                    value,
                };
            } else if value_pair.is_rule(Rule::ForeignDecl) {
                self.lower_foreign(value_pair)
            } else {
                self.lower_expr(value_pair)
            };
            (self.bind(&name), value)
        };
        Binding {
            span,
            symbol: Some(symbol),
            name,
            value,
        }
    }

    pub(super) fn lower_foreign(&mut self, pair: Node) -> Expr {
        let span = self.span_of(&pair);
        let mut inner = pair.children().filter(|p| !p.is_rule(Rule::ForeignKw));
        let module = self.foreign_name(required(inner.next(), "foreign names a module"), "module");
        let name = self.foreign_name(required(inner.next(), "foreign names a function"), "name");
        let signature = required(inner.next(), "foreign has a signature");
        let mut types = signature.children();
        let ret = required(types.next_back(), "a signature ends in a return type");
        let params: Vec<Boundary> = types.map(|t| self.boundary(&t, "take")).collect();
        let ret = self.boundary(&ret, "return");
        if goat_abi::is_intrinsic_module(&module)
            && !goat_abi::is_intrinsic(&module, &name, &params, &ret)
        {
            self.diag.errors.push(GoatError::new(
                span,
                format!(
                    "the compiler provides `{module}` itself and has no function `{name}` of this type"
                ),
            ));
        }
        self.node(
            span,
            ExprKind::Foreign {
                module,
                name,
                params,
                ret,
            },
        )
    }

    /// `image = foreign type "canvas" "image"` declares no value: it names the
    /// host's type `canvas.image` for the signatures after it.
    pub(super) fn lower_foreign_type(&mut self, pair: Node, name: &str, symbol: Symbol) -> Expr {
        let span = self.span_of(&pair);
        let mut inner = pair.children().filter(|p| !p.is_rule(Rule::ForeignKw));
        let module = self.foreign_name(required(inner.next(), "foreign names a module"), "module");
        let host_name = self.foreign_name(required(inner.next(), "foreign names a type"), "name");
        if goat_abi::is_intrinsic_module(&module) {
            self.diag.errors.push(GoatError::new(
                span,
                format!("the compiler provides `{module}` itself and has no type `{host_name}`"),
            ));
        } else if Boundary::named(name).is_some() {
            self.diag.errors.push(GoatError::new(
                span,
                format!("`{name}` is already a type; give the foreign type another name"),
            ));
        } else {
            self.names
                .foreign_types
                .insert(symbol, format!("{module}.{host_name}"));
        }
        self.node(span, ExprKind::Unit)
    }

    pub(super) fn foreign_name(&mut self, pair: Node, what: &str) -> String {
        let span = self.span_of(&pair);
        let text = pair.text();
        let is_string = pair
            .children()
            .next()
            .is_some_and(|p| p.is_rule(Rule::String));
        if is_string {
            return self.decode_string(span, &text[1..text.len() - 1]);
        }
        self.diag.errors.push(GoatError::new(
            span,
            format!("the {what} of a foreign function must be a string in quotes"),
        ));
        String::new()
    }

    /// `verb` is "take" for a parameter and "return" for a result.
    pub(super) fn boundary(&mut self, ty: &Node, verb: &str) -> Boundary {
        let name = ty.text();
        let (shape, hint) = match ty.rule() {
            Some(Rule::TypeName) => {
                if let Some(boundary) = Boundary::named(name) {
                    return boundary;
                }
                if let Some(foreign) = self
                    .resolve(name)
                    .and_then(|symbol| self.names.foreign_types.get(&symbol))
                {
                    return Boundary::Foreign(foreign.clone());
                }
                let hint = self.names.similar_foreign_type(name).map_or_else(
                    || "; the types that cross are Number, Int, Bool, Unit, String and the foreign types declared before this".to_string(),
                    |declared| format!("; did you mean the foreign type `{declared}`?"),
                );
                (format!("`{name}`"), hint)
            }
            Some(Rule::RecordType) => ("a record".to_string(), String::new()),
            Some(Rule::ListType) => ("a list".to_string(), String::new()),
            Some(Rule::FnType) => ("a function".to_string(), String::new()),
            Some(Rule::InferType) => ("`_`".to_string(), "; write the type out".to_string()),
            other => unreachable!("unexpected type rule {other:?}"),
        };
        self.diag.errors.push(GoatError::new(
            self.span_of(ty),
            format!("foreign functions can't {verb} {shape} yet{hint}"),
        ));
        Boundary::Unit
    }

    /// Bind every function name of a block before any of it is lowered, so the
    /// whole block can call each of them.
    pub(super) fn reserve_block(&mut self, block: Node, seen: &mut HashSet<String>) {
        let mut rest = self.reserve_links(block.children(), seen);
        while let Some(chain) = rest {
            self.names.continuations.insert(self.span_of(&chain).start);
            rest = self.reserve_links(chain.children(), seen);
        }
    }

    /// Reserves the function declarations of `links`; returns the chain a
    /// destructure continues into, if that is what ended them.
    fn reserve_links<'i>(
        &mut self,
        links: impl Iterator<Item = Node<'i>>,
        seen: &mut HashSet<String>,
    ) -> Option<Node<'i>> {
        for link in links {
            match link.rule() {
                Some(Rule::Declaration) => {
                    let mut parts = link.children();
                    let head = required(parts.next(), "a declaration starts with a name");
                    let value = required(parts.next(), "a declaration has a value");
                    if is_program_literal(&value) {
                        self.reserve(&head, seen);
                    }
                }
                Some(Rule::Destructure) => return link.children().nth(2),
                _ => {}
            }
        }
        None
    }

    /// Whether code lowered so far uses a function that `chain` goes on to declare.
    fn declares_a_used_function(&self, chain: Node) -> bool {
        let mut chains = vec![chain];
        while let Some(chain) = chains.pop() {
            for link in chain.children() {
                match link.rule() {
                    Some(Rule::Declaration) => {
                        let head = required(link.first_child(), "a declaration starts with a name");
                        let start = self.span_of(&head).start;
                        if let Some(Some(symbol)) = self.names.grouped.get(&start)
                            && self.names.used.contains(symbol)
                        {
                            return true;
                        }
                    }
                    Some(Rule::Destructure) => chains.extend(link.children().nth(2)),
                    _ => {}
                }
            }
        }
        false
    }

    pub(super) fn reserve(&mut self, name_pair: &Node, seen: &mut HashSet<String>) {
        let name = name_pair.text();
        let reserved = seen.insert(name.to_string()).then(|| {
            let symbol = self.fresh_symbol();
            self.bind_as(name, symbol);
            symbol
        });
        self.names
            .grouped
            .insert(self.span_of(name_pair).start, reserved);
    }

    pub(super) fn lower_function(&mut self, pair: Node) -> Expr {
        let outer = std::mem::replace(&mut self.returns, tries::Returns::Program);
        let depth = self.budget.depth;
        let function = self.lower_program(pair);
        self.returns = outer;
        self.budget.depth = depth;
        function
    }

    fn lower_program(&mut self, pair: Node) -> Expr {
        let span = self.span_of(&pair);
        self.names.scopes.push();
        let mut params = Vec::new();
        let mut unpacked = Vec::new();
        let mut list_params = Vec::new();
        let mut body_pair = None;
        let mut self_span = None;
        for child in pair.children() {
            match child.rule() {
                Some(Rule::Params) => {
                    for (position, param) in child.children().enumerate() {
                        let pspan = self.span_of(&param);
                        let name = param.text().to_string();
                        if name == SELF_NAME
                            && !param.is_rule(Rule::ListPattern)
                            && !param.is_rule(Rule::RecordPattern)
                        {
                            if position == 0 {
                                self_span = Some(pspan);
                            } else {
                                self.diag.errors.push(GoatError::new(
                                    pspan,
                                    "`self` has to be the first parameter: `program(self, dt)`.",
                                ));
                            }
                        }
                        if param.is_rule(Rule::ListPattern) {
                            let source = self.fresh_symbol();
                            list_params.push((source, param));
                            params.push(Param {
                                symbol: source,
                                name,
                                span: pspan,
                            });
                            continue;
                        }
                        if param.is_rule(Rule::RecordPattern) {
                            let source = self.fresh_symbol();
                            let pattern = self.bind_record_pattern(param, "parameter");
                            unpacked.push((source, name.clone(), pattern));
                            params.push(Param {
                                symbol: source,
                                name,
                                span: pspan,
                            });
                            continue;
                        }
                        if self.names.scopes.innermost_binds(&name) {
                            self.diag.errors.push(GoatError::new(
                                pspan,
                                format!("duplicate parameter `{name}`"),
                            ));
                        }
                        let symbol = self.bind(&name);
                        params.push(Param {
                            symbol,
                            name,
                            span: pspan,
                        });
                    }
                }
                Some(Rule::Expr) => body_pair = Some(child),
                other => unreachable!("unexpected function child {other:?}"),
            }
        }
        let body = if list_params.is_empty() {
            body_pair.map(|b| self.lower_expr(b))
        } else {
            Some(self.lower_list_params(&list_params, body_pair, span))
        };
        self.names.scopes.pop();

        let mut body = body.unwrap_or_else(|| self.node(span, ExprKind::Unit));
        for (source, name, pattern) in unpacked.into_iter().rev() {
            body = required(
                self.unpack(source, &name, pattern, Some(body)),
                "a body was given",
            );
        }
        let func = self.node(
            span,
            ExprKind::Func {
                params,
                body: Box::new(body),
            },
        );
        if let Some(self_span) = self_span {
            self.rewrites.unclaimed_methods.insert(func.id, self_span);
        }
        func
    }

    /// Bind the names of a `{x, y, ...rest}` pattern in the current scope.
    /// `what` names the construct in the duplicate-name error.
    pub(super) fn bind_record_pattern(&mut self, pair: Node, what: &str) -> RecordPattern {
        let mut pattern = RecordPattern {
            fields: Vec::new(),
            rest: None,
        };
        for item in pair.children() {
            let (name_pair, is_rest) = match item.rule() {
                Some(Rule::RestBinding) => (
                    required(item.first_child(), "`...` is followed by a name"),
                    true,
                ),
                _ => (item, false),
            };
            let span = self.span_of(&name_pair);
            let name = name_pair.text().to_string();
            if self.names.scopes.innermost_binds(&name) {
                self.diag
                    .errors
                    .push(GoatError::new(span, format!("duplicate {what} `{name}`")));
            }
            let symbol = self.bind(&name);
            if is_rest {
                pattern.rest = Some((symbol, name, span));
            } else {
                pattern.fields.push((symbol, name, span));
            }
        }
        pattern
    }

    /// A node built from a fresh use of the pattern's source variable.
    pub(super) fn read_source(
        &mut self,
        (symbol, name): (Symbol, &str),
        span: Span,
        wrap: impl FnOnce(Box<Expr>) -> ExprKind,
    ) -> Expr {
        let var = ExprKind::Var {
            symbol,
            name: name.to_string(),
        };
        let record = self.node(span, var);
        self.node(span, wrap(Box::new(record)))
    }

    /// `x = source.x  y = source.y  rest = source minus x, y` followed by
    /// `body`: a record pattern is sugar for reading its fields.
    pub(super) fn unpack(
        &mut self,
        source: Symbol,
        source_name: &str,
        pattern: RecordPattern,
        body: Option<Expr>,
    ) -> Option<Expr> {
        let labels: Vec<String> = pattern.fields.iter().map(|(_, n, _)| n.clone()).collect();
        let source = (source, source_name);
        let mut bindings = Vec::new();
        for (symbol, name, span) in pattern.fields {
            let label = name.clone();
            let value = self.read_source(source, span, |record| ExprKind::Field { record, label });
            bindings.push((symbol, name, span, value));
        }
        if let Some((symbol, name, span)) = pattern.rest {
            let value =
                self.read_source(source, span, |record| ExprKind::Restrict { record, labels });
            bindings.push((symbol, name, span, value));
        }
        bindings
            .into_iter()
            .rev()
            .fold(body, |rest, (symbol, name, binding_span, value)| {
                Some(self.node(
                    binding_span,
                    ExprKind::Let {
                        symbol,
                        name,
                        value: Box::new(value),
                        rest: rest.map(Box::new),
                    },
                ))
            })
    }

    /// `{x, y} = value rest`: bind `value` once, then each name from it.
    pub(super) fn lower_destructure(&mut self, pair: Node) -> Expr {
        let span = self.span_of(&pair);
        let Destructured {
            pattern: pattern_pair,
            value,
            source,
            rest: rest_pair,
        } = self.destructured(pair);
        let source_name = pattern_pair.text().to_string();
        if pattern_pair.is_rule(Rule::ListPattern) {
            let pattern = self.list_pattern(pattern_pair);
            if Self::takes_items(&pattern, &value) {
                return self.bind_literal_items(pattern, literal_items(value), rest_pair);
            }
            self.refuse_short_literal(&pattern, &value);
            let chained = self.names.contract_chains.contains(&span.start)
                || rest_pair.is_some_and(|rest| self.declares_a_used_function(rest));
            let unpacked = match chained {
                true => self.chain_list_pattern(source, pattern, rest_pair),
                false => self.bind_list_pattern(source, pattern, Then::Rest(rest_pair)),
            };
            return self.node(
                span,
                ExprKind::Let {
                    symbol: source,
                    name: source_name,
                    value: Box::new(value),
                    rest: Some(Box::new(unpacked)),
                },
            );
        }
        let unpacked = {
            self.names.scopes.push();
            let pattern = self.bind_record_pattern(pattern_pair, "name");
            let rest = rest_pair.map(|p| self.lower_expr(p));
            self.names.scopes.pop();
            self.unpack(source, &source_name, pattern, rest)
        };
        self.node(
            span,
            ExprKind::Let {
                symbol: source,
                name: source_name,
                value: Box::new(value),
                rest: unpacked.map(Box::new),
            },
        )
    }

    fn destructured<'i>(&mut self, pair: Node<'i>) -> Destructured<'i> {
        let mut inner = pair.children();
        let pattern = required(inner.next(), "destructuring begins with a pattern");
        let value_pair = required(inner.next(), "destructuring has a value");
        let rest = inner.next();
        let value = self.lower_expr(value_pair);
        let source = self.fresh_symbol();
        Destructured {
            pattern,
            value,
            source,
            rest,
        }
    }

    /// Whether `value` is a list literal of a length `pattern` takes.
    fn takes_items(pattern: &ListPattern, value: &Expr) -> bool {
        literal_len(value).is_some_and(|len| {
            len == pattern.items.len() || (pattern.rest.is_some() && len >= pattern.items.len())
        })
    }

    fn refuse_short_literal(&mut self, pattern: &ListPattern, value: &Expr) {
        if let Some(len) = literal_len(value) {
            let leftover = Leftover {
                takes: pattern.items.len(),
                at_least: pattern.rest.is_some(),
            };
            self.diag
                .errors
                .push(GoatError::new(pattern.span, leftover.too_short(len)));
        }
    }

    /// [`Self::lower_destructure`] as links of the block's own spine, so that what follows
    /// is not inside it: the rest of the block, and what stands for it where there is none.
    pub(super) fn destructure_flat<'i>(
        &mut self,
        pair: Node<'i>,
        spine: &mut Vec<Link>,
    ) -> (Option<Node<'i>>, Option<Expr>) {
        let span = self.span_of(&pair);
        let Destructured {
            pattern,
            value,
            source,
            rest,
        } = self.destructured(pair);
        let source_name = pattern.text().to_string();
        if !pattern.is_rule(Rule::ListPattern) {
            self.names.scopes.push();
            let fields = self.bind_record_pattern(pattern, "name");
            spine.push(Link::Bind(Binding::new(span, source, &source_name, value)));
            spine.push(Link::Fields(source, source_name, fields));
            return (rest, None);
        }
        let pattern = self.list_pattern(pattern);
        let links = if Self::takes_items(&pattern, &value) {
            self.names.scopes.push();
            self.literal_links(&pattern, literal_items(value))
        } else {
            self.refuse_short_literal(&pattern, &value);
            if !self.fits_chain(&pattern) {
                return (None, Some(self.node(pattern.span, ExprKind::Unit)));
            }
            spine.push(Link::Bind(Binding::new(span, source, &source_name, value)));
            self.names.scopes.push();
            self.chain_links(source, &pattern)
        };
        spine.extend(links.into_iter().map(Link::Bind));
        let end = rest
            .is_none()
            .then(|| self.node(pattern.span, ExprKind::Unit));
        (rest, end)
    }

    pub(super) fn lower_record(&mut self, pair: Node) -> Expr {
        let span = self.span_of(&pair);
        let mut base = None;
        let mut spreads = 0;
        let mut fields = Vec::new();
        for (position, item) in pair.children().enumerate() {
            if item.is_rule(Rule::Spread) {
                let item_span = self.span_of(&item);
                let target = required(item.first_child(), "`...` is followed by an expression");
                let target = self.lower_expr(target);
                spreads += 1;
                if spreads > 1 {
                    self.diag.errors.push(GoatError::new(
                        item_span,
                        "can't merge two records of unknown shape here; spread one record and write the other's fields out",
                    ));
                } else if position != 0 {
                    self.diag.errors.push(GoatError::new(
                        item_span,
                        "`...` must come first in a record, so the fields after it override it",
                    ));
                } else {
                    base = Some(target);
                }
                continue;
            }
            debug_assert!(item.is_rule(Rule::Field));
            let mut it = item.children();
            let label_pair = required(it.next(), "a field begins with a label");
            let label_span = self.span_of(&label_pair);
            let label = label_pair.text().to_string();
            let value = self.lower_expr(required(it.next(), "a field has a value"));
            self.rewrites.unclaimed_methods.remove(&value.id);
            if fields.iter().any(|(l, _)| *l == label) {
                self.diag.errors.push(GoatError::new(
                    label_span,
                    format!("duplicate field `{label}` in record"),
                ));
                continue;
            }
            fields.push((label, value));
        }
        match base {
            Some(base) => self.node(
                span,
                ExprKind::Spread {
                    base: Box::new(base),
                    fields,
                },
            ),
            None => self.node(span, ExprKind::Record { fields }),
        }
    }
}
