//! Lowering: the parse tree → the owned, name-resolved [`hir`].
//!
//! This pass does name resolution directly (assigning a fresh [`Symbol`] to
//! each binding and resolving each use to its binder), replacing the old
//! `Renamer`. It also parses literals to values and flattens the parse tree's
//! operator list into a precedence-correct expression tree.

use crate::error::GoatError;
use crate::hir::walk::for_each_node;
use crate::hir::{
    BinOp, Boundary, Builtin, ContractBinding, Decoder, Expr, ExprId, ExprKind, FileId,
    Interactive, MatchArm, Param, Pattern, PatternPayload, Span, Symbol,
};
use crate::invariant::required;
use crate::ty::{Group, Row, SHADOW_MARK, Ty, TypeVar, surface_name};
use crate::vocab::{self, LIST_TAGS, RunOnce, Vocab};
use goat_parser::cst::{Children, Goat, Node};
use goat_parser::interp::{self, Diagnostic};
use goat_parser::lexer;
use goat_parser::rule::Rule;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::iter::Peekable;
use std::sync::Arc;

mod brackets;
mod decl;
mod expr;
mod interactive;
mod known;
mod lists;
mod loops;
mod matches;
pub(crate) use matches::is_program_literal;
pub(crate) use suggest::is_internal_tag;
mod nested;
pub mod payload;
mod prune;
mod suggest;
mod tags;
#[cfg(test)]
mod tests;
mod tries;

pub use known::{Known, PreludeFn};
pub use prune::{Pruned, prune_unreached_prelude};
use prune::{defined_names, graft};

/// Deepest expression tree lowering accepts; deeper input would overflow the
/// recursive passes (inference, codegen) that walk the tree.
// Kept well below the depth at which recursive inference/codegen overflows a
// small (2 MB) thread stack, so any expression the checker accepts is safe to
// walk. No real program nests this deep; pathological input gets a clean error.
const MAX_DEPTH: usize = 256;

/// Most `_` slots one tag group declares; each is a parameter of the group.
const MAX_GROUP_SLOTS: usize = 256;

/// The binder of a list type written in a tag payload, `[_]` or `[Int]`. It
/// lies below every parameter placeholder (`MAX_GROUP_SLOTS` bounds those), so
/// instantiating a group never renames it into a parameter's variable.
const LIST_SLOT_BINDER: TypeVar = Group::SELF - 4096;

const _: () = assert!(Group::param(MAX_GROUP_SLOTS) > LIST_SLOT_BINDER);

/// The name generated bindings for the pieces of a list carry.
const LIST_NAME: &str = "list";

/// The name the number of a `match`'s chosen arm is bound to, which no source
/// can mention.
const ARM_NAME: &str = "@arm";

/// The name a `;`-sequenced value is bound to, which no source can mention.
const DISCARD_NAME: &str = "_";

/// The names a loop's generated bindings carry.
const LOOP_NAME: &str = "loop";

const LOOP_COUNTER_NAME: &str = "count";

const LOOP_START_NAME: &str = "start";

const LOOP_STOP_NAME: &str = "stop";

/// The first parameter that makes a function a method (ADR 0034).
pub const SELF_NAME: &str = "self";

/// The hidden binder of a dot call's computed receiver. No source name can
/// spell it.
pub const RECEIVER_NAME: &str = "@receiver";

/// A call through a dot, `r.f(a)`, rewritten to `(r.f)(r, a)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DotCall {
    /// The whole call.
    pub span: Span,
    /// The `r.f` field access being called.
    pub callee: ExprId,
    /// Where the receiver is written; a diagnostic quotes it from the source.
    pub receiver: Span,
    pub label: String,
    pub receiver_kind: ReceiverKind,
}

/// A field taken out with `::`, `r::f`, which the checker requires to be a
/// function (ADR 0034).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Take {
    /// Where the record is written; a diagnostic quotes it from the source.
    pub receiver: Span,
    /// The whole `r::f`.
    pub span: Span,
    pub label: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReceiverKind {
    /// A variable or a path of field accesses, repeated in the rewrite.
    Path,
    /// Anything else, bound once to a hidden name.
    Computed,
}

pub struct Lowered {
    pub root: Expr,
    /// Each dot call's `App`, by id.
    pub dot_calls: HashMap<ExprId, DotCall>,
    /// Each `r::f`'s `Field`, by id.
    pub takes: HashMap<ExprId, Take>,
    pub known: Known,
    pub errors: Vec<GoatError>,
    pub warnings: Vec<GoatError>,
    pub interactive: Option<Interactive>,
    /// Each tag's place in declaration order: the host's first, then the
    /// prelude's and the program's in source order.
    pub tag_ranks: HashMap<String, u32>,
    /// The tags of each declared group, which a value of the group's type
    /// carries whether or not the program names them all.
    pub tag_groups: Vec<Vec<String>>,
    /// The named groups, which a message calls their types by.
    pub groups: Vec<Arc<Group>>,
    /// Each prelude tag the program replaces, with the program's group.
    pub replaced: HashMap<String, Arc<Group>>,
}

/// Parse and lower `source` on its own, with no prelude and no host.
pub fn lower(source: &str) -> Result<Lowered, Vec<GoatError>> {
    lower_with_prelude("", source)
}

/// Parse and lower `prelude` and `source` separately, then make `source` the
/// `rest` of the prelude's chain of `Let`s, so every prelude name is in scope
/// for it. Spans keep the file they came from. Parse errors abort (every
/// one the recovering parse found is returned); name-resolution errors are collected so the inferer
/// can still run and report type errors in the same pass.
pub fn lower_with_prelude(prelude: &str, source: &str) -> Result<Lowered, Vec<GoatError>> {
    lower_with_vocab(prelude, &Vocab::empty(), source)
}

/// Like [`lower_with_prelude`], with the tags and decoders of `vocab` in scope.
pub fn lower_with_vocab(
    prelude: &str,
    vocab: &Vocab,
    source: &str,
) -> Result<Lowered, Vec<GoatError>> {
    lower_prelude(prelude, vocab)?.lower_user(source)
}

/// A prelude parsed and lowered against a vocabulary, ready to have any number
/// of programs lowered after it. Lowering the prelude dominates the cost of
/// checking a small program, so a host holds this and reuses it.
#[derive(Clone)]
pub struct PreludeLowered {
    ctx: Lower,
    root: Expr,
    vocab: Vocab,
    /// The prelude's functions from the modules of `vocab.run_once`.
    run_once: HashMap<Symbol, RunOnce>,
}

/// Parse and lower `prelude` with the tags and decoders of `vocab` in scope.
/// Parse errors abort; every one the recovering parse found is returned.
pub fn lower_prelude(prelude: &str, vocab: &Vocab) -> Result<PreludeLowered, Vec<GoatError>> {
    let mut ctx = Lower::default();
    for tag in vocab.tag_names() {
        ctx.tags.by_name.insert(tag.to_string(), None);
        ctx.tags.rank(tag);
        ctx.tags.host.insert(tag.to_string());
    }
    let key = Arc::new(vocab.keys.clone());
    for (tag, _) in &key.tags {
        ctx.tags.by_name.insert(tag.clone(), Some(key.clone()));
        ctx.tags.rank(tag);
        ctx.tags.host.insert(tag.clone());
    }
    ctx.tags.declared.push(key);
    let root = ctx.lower_source(prelude, FileId::Prelude)?;
    ctx.tags.prelude = ctx.tags.by_name.clone();
    ctx.names.prelude_scope = defined_names(&root);
    let decoders: Vec<&str> = vocab.decoders();
    ctx.names.hidden = suggest::hidden_symbols(&ctx.names.prelude_scope, &decoders);
    let run_once = interactive::run_once_functions(&root, &vocab.run_once);
    Ok(PreludeLowered {
        run_once,
        ctx,
        root,
        vocab: vocab.clone(),
    })
}

impl PreludeLowered {
    pub fn vocab(&self) -> &Vocab {
        &self.vocab
    }

    /// Whether a window program is refused the prelude's `symbol`.
    pub(crate) fn is_run_once(&self, symbol: Symbol) -> bool {
        self.run_once.contains_key(&symbol)
    }

    /// Lower `source` after the prelude, making it the `rest` of the prelude's
    /// chain of `Let`s, so every prelude name is in scope for it. Spans keep
    /// the file they came from. Parse errors abort; name-resolution errors
    /// are collected so the inferer can still run and report type errors in
    /// the same pass.
    pub fn lower_user(&self, source: &str) -> Result<Lowered, Vec<GoatError>> {
        let mut ctx = self.ctx.clone();
        let mut prelude_root = self.root.clone();
        let mut user_root = ctx.lower_source(source, FileId::User)?;
        // Each unpacking nests the rest of its block in a `match`, which lowers to less code
        // than the flat form, so that form is only for a program the nested one can't hold.
        // If the flat one can't either, the program really is nested: keep the first errors.
        if ctx.budget.exceeded {
            let mut flat = self.ctx.clone();
            flat.budget.flat_unpackings = true;
            let flat_root = flat.lower_source(source, FileId::User)?;
            if !flat.budget.exceeded {
                (ctx, user_root) = (flat, flat_root);
            }
        }

        let mut root = if matches!(prelude_root.kind, ExprKind::Unit) {
            user_root
        } else {
            if let Err(e) = graft(&mut prelude_root, user_root) {
                ctx.diag.errors.push(e);
            }
            prelude_root
        };
        let interactive = ctx.make_interactive(&mut root, &self.vocab);
        if interactive.is_some() {
            ctx.refuse_contract_tries(&mut root);
            ctx.refuse_run_once_uses(&root, &self.run_once);
        }
        let groups = ctx.tags.named_groups(self.ctx.tags.declared.len());
        let diagnostics = ctx.diag.errors.iter_mut().chain(&mut ctx.diag.warnings);
        diagnostics.for_each(GoatError::unmark_tags);
        let replaced = ctx.tags.replacements();
        let tag_groups = ctx.tags.group_labels();
        let mut known = ctx.known;
        known.prelude = PreludeFn::bound_in(&self.ctx.names.prelude_scope);
        known.option = ctx.tags.prelude.get("Some").cloned().flatten();
        known.result = ctx.tags.prelude.get("Ok").cloned().flatten();
        Ok(Lowered {
            replaced,
            root,
            dot_calls: ctx.rewrites.dot_calls,
            takes: ctx.rewrites.takes,
            known,
            errors: ctx.diag.errors,
            warnings: ctx.diag.warnings,
            interactive,
            tag_ranks: ctx.tags.ranks,
            tag_groups,
            groups,
        })
    }
}

/// The names in scope, innermost binding first. A name's bindings are stacked
/// under it, so resolving one costs the same however many scopes are open.
#[derive(Clone, Default)]
struct Scopes {
    visible: HashMap<String, Vec<(Symbol, usize)>>,
    /// Each frame's start in `trail`.
    frames: Vec<usize>,
    /// Every name bound, in order, so a frame is unbound by popping its tail.
    trail: Vec<String>,
    spellings: Option<suggest::Spellings>,
}

impl Scopes {
    /// Every name in scope and every builtin, indexed by spelling from the first
    /// call on, so that a program with no unknown name pays nothing.
    fn index_spellings(&mut self) {
        self.spellings.get_or_insert_with(|| {
            let mut spellings = suggest::Spellings::default();
            self.visible.keys().for_each(|name| spellings.add(name));
            let builtins = Builtin::ALL.into_iter().map(Builtin::name);
            builtins.for_each(|name| spellings.add(name));
            spellings
        });
    }

    fn len(&self) -> usize {
        self.frames.len()
    }

    fn push(&mut self) {
        self.frames.push(self.trail.len());
    }

    fn pop(&mut self) {
        let start = required(self.frames.pop(), "a scope is open to pop");
        while self.trail.len() > start {
            let name = required(self.trail.pop(), "the trail reaches the frame start");
            if let Some(bindings) = self.visible.get_mut(&name) {
                bindings.pop();
                if bindings.is_empty() {
                    self.visible.remove(&name);
                }
            }
        }
    }

    fn truncate(&mut self, len: usize) {
        while self.frames.len() > len {
            self.pop();
        }
    }

    fn bind(&mut self, name: &str, symbol: Symbol) {
        let frame = self.frames.len() - 1;
        self.visible
            .entry(name.to_string())
            .or_default()
            .push((symbol, frame));
        self.trail.push(name.to_string());
        if let Some(spellings) = &mut self.spellings {
            spellings.add(name);
        }
    }

    fn resolve(&self, name: &str) -> Option<Symbol> {
        self.visible.get(name)?.last().map(|(symbol, _)| *symbol)
    }

    /// Whether the innermost scope itself binds `name`.
    fn innermost_binds(&self, name: &str) -> bool {
        self.visible
            .get(name)
            .and_then(|bindings| bindings.last())
            .is_some_and(|(_, frame)| *frame + 1 == self.frames.len())
    }
}

fn span_in(file: FileId, pair: &Node) -> Span {
    let s = pair.span();
    Span::in_file(s.start, s.end, file)
}

/// The lexer skips a `"` with no partner and reads the text after it as code, so
/// every complaint from there on follows from the one missing quote.
fn report_unclosed_text(source: &str, diagnostics: &mut Vec<Diagnostic>) {
    let Some(quote) = lexer::unpaired_quote(source) else {
        return;
    };
    diagnostics.retain(|d| d.too_deep || d.span.end < quote);
    diagnostics.push(Diagnostic {
        span: quote..quote + 1,
        message: "this text has no closing `\"`".into(),
        too_deep: false,
        bare_call: None,
    });
    diagnostics.sort_by_key(|d| d.span.start);
}

/// The counters that number every symbol and expression lowering creates.
#[derive(Clone, Default)]
struct Ids {
    symbol: Symbol,
    expr: ExprId,
}

impl Ids {
    fn fresh_symbol(&mut self) -> Symbol {
        let s = self.symbol;
        self.symbol += 1;
        s
    }

    fn fresh_expr(&mut self) -> ExprId {
        let id = self.expr;
        self.expr += 1;
        id
    }
}

/// What lowering reports: the errors that stop a program and the warnings that don't.
#[derive(Clone, Default)]
struct Diagnostics {
    errors: Vec<GoatError>,
    warnings: Vec<GoatError>,
}

/// Name resolution: what is bound where, and which names are types.
#[derive(Clone, Default)]
struct Names {
    scopes: Scopes,
    /// Function bindings seen by a group pre-pass, keyed by the start of the
    /// binding's name: `Some` is its reserved symbol, `None` a repeat of an
    /// earlier name in the group, which shadows it.
    grouped: HashMap<usize, Option<Symbol>>,
    /// The starts of the expressions that continue a block whose functions
    /// are already bound.
    continuations: HashSet<usize>,
    /// Every binding some use has resolved to.
    used: HashSet<Symbol>,
    /// The starts of the top-level list destructurings that the
    /// `init`/`update`/`draw` contract needs in the block's chain.
    contract_chains: HashSet<usize>,
    /// The names the prelude defines, in scope for the user's source.
    prelude_scope: HashMap<String, Symbol>,
    /// The prelude's names that neither a message nor completion offers.
    hidden: HashSet<Symbol>,
    /// The foreign types in scope by the symbol their declaration binds, each
    /// as the host's `module.name`. A name is a type in a signature only
    /// when it resolves to one of these.
    foreign_types: HashMap<Symbol, String>,
}

/// The tag namespace.
#[derive(Clone, Default)]
struct Tags {
    /// Every tag the source being lowered can name, each with the closed group
    /// it belongs to, if any. A program's own tag takes its name from the
    /// prelude's.
    by_name: HashMap<String, Option<Arc<Group>>>,
    /// The names as the prelude left them, which list syntax still means.
    prelude: HashMap<String, Option<Arc<Group>>>,
    /// The names whose program tag replaces a prelude tag (ADR 0016).
    replaced: HashSet<String>,
    /// Every declared group, the prelude's first, shadowed ones included.
    declared: Vec<Arc<Group>>,
    /// The tags the host provides, which a program may not declare again.
    host: HashSet<String>,
    /// Each tag's place in declaration order, which `<` follows (ADR 0036).
    ranks: HashMap<String, u32>,
}

impl Tags {
    fn rank(&mut self, tag: &str) {
        let next = self.ranks.len() as u32;
        self.ranks.entry(tag.to_string()).or_insert(next);
    }

    /// The label of the tag the source writes as `name`.
    fn label(&self, name: &str) -> String {
        match self.replaced.contains(name) {
            true => format!("{name}{SHADOW_MARK}"),
            false => name.to_string(),
        }
    }

    /// The group of the list's tag `name`: the prelude's, whatever the program
    /// calls its own tags, and the program's only where there is no prelude.
    fn list_group(&self, name: &str) -> Option<Arc<Group>> {
        self.prelude
            .get(name)
            .or_else(|| self.by_name.get(name))
            .cloned()
            .flatten()
    }

    /// The labels of each declared group.
    fn group_labels(&self) -> Vec<Vec<String>> {
        let labels = |g: &Arc<Group>| g.tags.iter().map(|(label, _)| label.clone()).collect();
        self.declared.iter().map(labels).collect()
    }

    fn replacements(&self) -> HashMap<String, Arc<Group>> {
        let group = |name: &String| Some((name.clone(), self.by_name.get(name)?.clone()?));
        self.replaced.iter().filter_map(group).collect()
    }

    /// The groups a message calls by name. One of the prelude's first
    /// `built_in` whose name the program also uses is called goat's.
    fn named_groups(&self, built_in: usize) -> Vec<Arc<Group>> {
        let (prelude, program) = self.declared.split_at(built_in);
        let taken: HashSet<&str> = program.iter().map(|g| g.name.as_str()).collect();
        let prelude = prelude
            .iter()
            .map(|group| match taken.contains(group.name.as_str()) {
                true => Arc::new(Group {
                    name: format!("goat's {}", group.name),
                    ..(**group).clone()
                }),
                false => group.clone(),
            });
        prelude
            .chain(program.iter().cloned())
            .filter(|g| !g.name.is_empty())
            .collect()
    }
}

/// The dot calls and takes lowering rewrites, which the checker later reads
/// back by id, and the methods still waiting for a record to claim them.
#[derive(Clone, Default)]
struct Rewrites {
    dot_calls: HashMap<ExprId, DotCall>,
    takes: HashMap<ExprId, Take>,
    /// Functions whose first parameter is `self`, by id, until a record
    /// literal claims one as a field. Any left over is a `self` outside a
    /// record.
    unclaimed_methods: HashMap<ExprId, Span>,
}

/// How much of the nesting limit the program has used.
#[derive(Clone, Default)]
struct Budget {
    depth: usize,
    /// Something was refused for passing [`MAX_DEPTH`].
    exceeded: bool,
    /// A block's unpackings are lowered beside each other, not each inside the last.
    flat_unpackings: bool,
}

#[derive(Clone, Default)]
struct Lower {
    ids: Ids,
    diag: Diagnostics,
    names: Names,
    tags: Tags,
    rewrites: Rewrites,
    known: Known,
    budget: Budget,
    file: FileId,
    /// What a `?` here would hand its failure back to.
    returns: tries::Returns,
}

impl Lower {
    /// Parse and lower one source text, stamping its spans with `file`. The
    /// prelude's names are in scope when `file` is the user's.
    fn lower_source(&mut self, source: &str, file: FileId) -> Result<Expr, Vec<GoatError>> {
        self.file = file;
        let recovered = interp::parse_recovering(source);
        let mut diagnostics = recovered.diagnostics;
        // Past the nesting limit every other diagnostic is a cascade of it.
        if diagnostics.iter().any(|d| d.too_deep) {
            diagnostics.retain(|d| d.too_deep);
        }
        if !diagnostics.is_empty() {
            report_unclosed_text(source, &mut diagnostics);
            self.ask_for_brackets(&recovered.cst, &mut diagnostics);
            return Err(diagnostics
                .into_iter()
                .map(|d| {
                    if let Some(error) = nested::nested_pattern(recovered.cst.root(), &d, file) {
                        return error;
                    }
                    let message = if d.too_deep {
                        d.message
                    } else {
                        format!("parse error: {}", d.message)
                    };
                    GoatError::new(Span::in_file(d.span.start, d.span.end, file), message)
                })
                .collect());
        }
        let goat = required(
            Goat::cast(recovered.cst.root()),
            "the root is the goat node",
        );
        debug_assert!(self.names.grouped.is_empty() && self.names.continuations.is_empty());
        for decl in goat.tag_decls() {
            tags::declare_tags(&mut self.tags, &mut self.diag, file, decl.node());
        }
        self.names.scopes.push();
        for (name, symbol) in &self.names.prelude_scope {
            self.names.scopes.bind(name, *symbol);
        }
        let root = self.lower_goat(goat);
        self.names.scopes.pop();
        let mut stray: Vec<Span> = self
            .rewrites
            .unclaimed_methods
            .drain()
            .map(|(_, span)| span)
            .collect();
        stray.sort_by_key(|span| (span.start, span.end));
        for span in stray {
            self.diag.errors.push(GoatError::new(
                span,
                "`self` only works in a function written right inside a record, like `{moved: program(self) do … done}`.",
            ));
        }
        Ok(root)
    }

    fn refuse_depth(&mut self, span: Span, message: &str) {
        self.budget.exceeded = true;
        self.diag.errors.push(GoatError::new(span, message));
    }

    fn span_of(&self, pair: &Node) -> Span {
        span_in(self.file, pair)
    }

    fn fresh_symbol(&mut self) -> Symbol {
        self.ids.fresh_symbol()
    }

    fn fresh_id(&mut self) -> ExprId {
        self.ids.fresh_expr()
    }

    fn node(&mut self, span: Span, kind: ExprKind) -> Expr {
        Expr {
            id: self.fresh_id(),
            span,
            kind,
        }
    }

    fn bind(&mut self, name: &str) -> Symbol {
        let symbol = self.fresh_symbol();
        self.bind_as(name, symbol);
        symbol
    }

    fn bind_as(&mut self, name: &str, symbol: Symbol) {
        self.names.scopes.bind(name, symbol);
    }

    /// Resolve a use to the nearest enclosing binding, innermost scope first.
    fn resolve(&self, name: &str) -> Option<Symbol> {
        self.names.scopes.resolve(name)
    }
}
