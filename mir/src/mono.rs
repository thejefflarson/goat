//! Monomorphization: checked HIR to ground-typed MIR, one `Func` per
//! `(binding, ground type)` specialization.

use crate::canon::{TypeId, Types};
use crate::mir::*;
use crate::rc::insert_rc;
use goat_checker::hir::walk::{for_each_node, push_children};
use goat_checker::hir::{self, Boundary, Builtin, Decoder, ExprId, ExprKind, Param, Span, Symbol};
use goat_checker::infer::Typed;
use goat_checker::ty::{Ty, TypeVar};
use goat_checker::{Checked, GoatError, Target, Vocab};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

mod expr;
mod interactive;
mod reload;
mod specialize;
mod structural;
mod tasks;
mod types;

use specialize::generalized_values;
use types::{field_index, instance, match_ty, payload_fields, positional_fields, variant_row};

type Subst = HashMap<TypeVar, Ty>;

// Caps the number of function specializations so a pathologically polymorphic
// but well-typed program cannot cause exponential monomorphization work.
const MAX_SPECS: usize = 50_000;

/// Lower a checked program to MIR and insert its reference counting.
/// Constructs whose runtime support has not landed yet (ADR 0005) come back as
/// spanned diagnostics; well-typed input never panics.
pub fn mono(checked: &Checked) -> Result<Program, Vec<GoatError>> {
    mono_for(checked, Profile::Desktop)
}

/// Like [`mono`], for the number widths of `profile`. An `Int` literal the
/// profile cannot hold becomes a runtime trap, the one an overflowing
/// operation takes (ADR 0017).
pub fn mono_for(checked: &Checked, profile: Profile) -> Result<Program, Vec<GoatError>> {
    mono_with(checked, profile, Tasks::AtSpawn)
}

/// How `spawn` runs a task (ADR 0048).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Tasks {
    /// To the end, at the call, where a failed task stops the program: the boards.
    #[default]
    AtSpawn,
    /// On a thread of the host's, which the native backend runs through host calls. Only a
    /// program on the desktop profile gets threads; the embedded profile's `Int` cannot carry an
    /// address, so it is lowered as [`Tasks::AtSpawn`]. A caller whose host has no thread for an
    /// interactive program's tasks (a wasm window host) asks for [`Tasks::AtSpawn`] itself.
    Threads,
    /// To the end, at the call, on a host that contains a task's failure: the MIR interpreter,
    /// and wasm under wasmtime or in a page (ADR 0050). A task goes through the same host
    /// calls as one on a thread; a channel stays in the program, and a wait on one says so to
    /// the host.
    Caught,
    /// Like [`Tasks::Caught`], on a page that has no thread to give a task (one that is not
    /// cross-origin isolated): a task that would wait says so in the page's words.
    InPage,
}

/// Like [`mono_for`], with `tasks` saying how `spawn` runs a task.
pub fn mono_with(
    checked: &Checked,
    profile: Profile,
    tasks: Tasks,
) -> Result<Program, Vec<GoatError>> {
    lower(checked, profile, tasks, MAX_SPECS, true)
}

/// Like [`mono`], running the prelude's `write_value(describe(x), ..)` as
/// written instead of fusing it. For tests that hold the fusion to the
/// prelude's output.
#[doc(hidden)]
pub fn mono_unfused(checked: &Checked) -> Result<Program, Vec<GoatError>> {
    lower(checked, Profile::Desktop, Tasks::AtSpawn, MAX_SPECS, false)
}

fn lower(
    checked: &Checked,
    profile: Profile,
    tasks: Tasks,
    max_steps: usize,
    fuse: bool,
) -> Result<Program, Vec<GoatError>> {
    let (lambdas, var_tys) = collect_lambdas(&checked.typed, &checked.root, &checked.captures);
    let mut labels = BTreeSet::new();
    collect_tags(&checked.root, &checked.vocab, &mut labels);
    labels.extend(checked.pruned_tags.iter().cloned());
    for group in &checked.tag_groups {
        if group.iter().any(|tag| labels.contains(tag)) {
            labels.extend(group.iter().cloned());
        }
    }
    if checked.interactive.is_some() {
        labels.extend(checked.vocab.key_tag_names().map(String::from));
    }
    let mut foreign = HashMap::new();
    let mut handles = Imports::default();
    collect_foreign(&checked.root, &mut foreign, &mut handles);
    let prelude = prelude_names(&checked.root);
    let mut m = Mono {
        src: Source {
            fuse,
            write_value: prelude.get("write_value").copied(),
            prelude: prelude.clone(),
            profile,
            waiting: match tasks {
                Tasks::InPage => BROWSER_CANNOT_WAIT,
                Tasks::AtSpawn | Tasks::Threads | Tasks::Caught => profile.waiting_message(),
            },
            threads: tasks == Tasks::Threads && profile == Profile::Desktop,
            caught: matches!(tasks, Tasks::Caught | Tasks::InPage) && spawns(&checked.root),
            typed: &checked.typed,
            vocab: &checked.vocab,
            decoders: checked.interactive.as_ref().map_or(&[], |i| &i.decoders),
            lambdas,
            var_tys,
            values: generalized_values(checked),
            foreign,
            tag_ranks: &checked.tag_ranks,
        },
        layouts: Layouts::new(labels),
        imports: handles,
        funcs: Funcs::new(),
        work: Worklist::default(),
        value_ty: None,
    };

    let mut cx = FnCx::new(Subst::new());
    let root_ty = m.src.ground(&checked.typed.root_ty, &cx.subst);
    let mut ret = m.lower_ty(&root_ty);
    let names = checked
        .interactive
        .is_some()
        .then(|| reload::names(checked, &m.src.lambdas));
    if let Some(names) = &names {
        m.work.method_bindings = names
            .sites
            .iter()
            .map(|s| (s.expr, s.binding.clone()))
            .collect();
    }
    // A string root is handed to the host. Any other pointer root is shown by
    // the prelude's `print` at the root's type, so it is not a tail call. A
    // prelude without a `print` drops it.
    let shows_root = checked.interactive.is_none() && ret.is_discarded_root();
    let print = prelude.get("print").filter(|_| shows_root);
    let mut body = m.expr(&mut cx, &checked.root, !shows_root);
    if let Some(&print) = print {
        let use_ty = Ty::Func(vec![root_ty.clone()], Arc::new(Ty::Unit));
        let (print, _) = m.request(&cx.subst, Target::Named(print), use_ty, checked.root.span);
        body = Expr::CallDirect(print, vec![body]);
        ret = MTy::Unit;
    }
    let interactive = if let Some(names) = &names {
        let model = reload::model_ty(&root_ty);
        assert!(
            !reload::holds_handle(&model),
            "the checker rejects a model that holds a foreign type"
        );
        let built = match profile {
            Profile::Desktop => reload::Gen::build(&mut m, names, &model, &mut cx),
            Profile::Embedded => reload::Built::none(&mut m),
        };
        let MTy::Ptr(HeapKind::Record(root_layout)) = ret else {
            unreachable!("an interactive root is a record");
        };
        let (extended_body, extended_layout, sites_slot) = m.extend_root(
            body,
            &mut cx,
            root_layout,
            built.sites_layout,
            built.site_closures,
        );
        body = extended_body;
        ret = MTy::Ptr(HeapKind::Record(extended_layout));
        Some(m.interactive(&root_ty, built.reload, sites_slot))
    } else {
        None
    };
    m.funcs
        .define(FuncId(0), cx.into_func(vec![], None, ret, body));
    let top = top_level(&checked.root);
    let mut origins = BTreeMap::from([(FuncId(0), (top.start, top.end))]);

    let mut step = 0usize;
    while let Some((id, target, subst, capture_tys, span)) = m.work.pending.pop() {
        step += 1;
        if step > max_steps {
            m.work
                .errors
                .push(GoatError::new(span, "program too complex".to_string()));
            break;
        }
        let literal = m.src.lambdas[&target].span;
        if !literal.in_prelude() {
            origins.insert(id, (literal.start, literal.end));
        }
        let func = m.specialize_body(target, subst, capture_tys);
        m.funcs.define(id, func);
    }

    if !m.work.errors.is_empty() {
        let mut seen = Vec::new();
        m.work.errors.retain(|e| {
            let fresh = !seen.contains(e);
            if fresh {
                seen.push(e.clone());
            }
            fresh
        });
        return Err(m.work.errors);
    }

    let method_sites = m
        .work
        .method_funcs
        .clone()
        .into_iter()
        .flat_map(|(func, key)| {
            let key = m.layouts.intern(&key);
            let wrapper = m.funcs.wrappers.get(&func).copied();
            std::iter::once(func)
                .chain(wrapper)
                .map(move |func| MethodSite { func, key })
        })
        .collect();
    let mut program = Program {
        profile,
        funcs: m
            .funcs
            .out
            .into_iter()
            .map(|f| f.expect("func lowered"))
            .collect(),
        entry: FuncId(0),
        layouts: m.layouts.shapes,
        sigs: m.layouts.sigs,
        data: m.layouts.data,
        foreign: m.imports.fns,
        interactive,
        method_sites,
        task_main: m.funcs.task_main,
        origins,
    };
    insert_rc(&mut program);
    Ok(program)
}

/// Where the program's own top level starts: the first node after the prelude's definitions.
fn top_level(root: &hir::Expr) -> Span {
    let mut at = root;
    while let ExprKind::Let {
        rest: Some(rest), ..
    } = &at.kind
        && at.span.in_prelude()
    {
        at = rest;
    }
    at.span
}

/// The prelude's own top-level function definitions by name, which a user
/// definition of the same name does not replace.
fn prelude_names(root: &hir::Expr) -> HashMap<&str, Symbol> {
    let mut names = HashMap::new();
    let mut next = Some(root);
    while let Some(hir::Expr {
        kind:
            ExprKind::Let {
                symbol,
                name,
                value,
                rest,
            },
        span,
        ..
    }) = next
        && span.in_prelude()
    {
        if matches!(value.kind, ExprKind::Func { .. }) {
            names.insert(name.as_str(), *symbol);
        }
        next = rest.as_deref();
    }
    names
}

/// Every tag label in the program, constructed or matched. A host's decoder
/// brings its tags only if something uses it, so a program that never decodes
/// an event is numbered as if its host had no decoder (ADR 0020).
fn collect_tags(root: &hir::Expr, vocab: &Vocab, out: &mut BTreeSet<String>) {
    let decoders = decoder_symbols(root, vocab);
    if tags_outside(root, &decoders, out) {
        tags_outside(root, &HashSet::new(), out);
    }
}

/// The prelude's own binding of each of the host's decoder functions.
fn decoder_symbols(root: &hir::Expr, vocab: &Vocab) -> HashSet<Symbol> {
    let names = vocab.decoders();
    let mut found = HashSet::new();
    let mut next = Some(root);
    while let Some(hir::Expr {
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
        if value.span.in_prelude() && names.contains(&name.as_str()) {
            found.insert(*symbol);
        }
        next = rest.as_deref();
    }
    found
}

/// Add the tags of everything outside the bindings of `skip`; true if
/// anything there refers to one of them.
fn tags_outside(root: &hir::Expr, skip: &HashSet<Symbol>, out: &mut BTreeSet<String>) -> bool {
    let mut uses_skipped = false;
    let mut pending = vec![root];
    while let Some(e) = pending.pop() {
        match &e.kind {
            ExprKind::Let { symbol, rest, .. } if skip.contains(symbol) => {
                pending.extend(rest.as_deref());
                continue;
            }
            ExprKind::Var { symbol, .. } => uses_skipped |= skip.contains(symbol),
            ExprKind::Tag { name, .. } => {
                out.insert(name.clone());
            }
            ExprKind::Match { arms, .. } => {
                out.extend(arms.iter().map(|a| a.pattern.tag.clone()));
            }
            _ => {}
        }
        push_children(e, &mut pending);
    }
    uses_skipped
}

/// The host functions the program imports, in import-index order: first the
/// `<type>-drop` of each foreign type a declaration names (a handle's count
/// reaching zero calls it), then the functions in order of first use. A
/// declaration nothing uses is not here.
#[derive(Default)]
struct Imports {
    fns: Vec<ForeignFn>,
    /// The index in `fns` of each foreign type's `<type>-drop`.
    drops: HashMap<String, ForeignId>,
}

impl Imports {
    fn register(&mut self, foreign: ForeignFn) -> ForeignId {
        ForeignId(intern_index(&mut self.fns, foreign) as u32)
    }

    fn handle(&mut self, qualified: &str) -> MTy {
        let id = *self.drops.entry(qualified.to_string()).or_insert_with(|| {
            let id = ForeignId(self.fns.len() as u32);
            let (module, name) = qualified.rsplit_once('.').unwrap_or(("", qualified));
            self.fns.push(ForeignFn {
                module: module.to_string(),
                name: format!("{name}-drop"),
                params: vec![MTy::Ptr(HeapKind::Handle(id))],
                ret: MTy::Unit,
            });
            id
        });
        MTy::Ptr(HeapKind::Handle(id))
    }

    fn boundary(&mut self, b: &Boundary) -> MTy {
        match b {
            Boundary::Number => MTy::Float,
            Boundary::Int => MTy::Int,
            Boundary::Bool => MTy::Bool,
            Boundary::Unit => MTy::Unit,
            Boundary::Str => MTy::Ptr(HeapKind::Str),
            Boundary::Foreign(name) => self.handle(name),
        }
    }
}

/// Whether the program can start a task: what needs no task calls imports none.
fn spawns(root: &hir::Expr) -> bool {
    let mut found = false;
    for_each_node(root, &mut |e| {
        found |= matches!(e.kind, ExprKind::Builtin(Builtin::Spawn));
    });
    found
}

/// The host function each `foreign` binding names.
fn collect_foreign(root: &hir::Expr, out: &mut HashMap<Symbol, ForeignFn>, imports: &mut Imports) {
    for_each_node(root, &mut |e| {
        if let ExprKind::Let { symbol, value, .. } = &e.kind
            && let ExprKind::Foreign {
                module,
                name,
                params,
                ret,
            } = &value.kind
        {
            out.insert(
                *symbol,
                ForeignFn {
                    module: module.clone(),
                    name: name.clone(),
                    params: params.iter().map(|b| imports.boundary(b)).collect(),
                    ret: imports.boundary(ret),
                },
            );
        }
    });
}

/// `e`, of type `ty`, as the `Float` nearest it: the one place an `Int`
/// widens.
fn widen(e: Expr, ty: &Ty) -> Expr {
    match (e, ty) {
        (Expr::Const(Const::Int(n)), _) => Expr::Const(Const::Float(n as f64)),
        (e, Ty::Int) => Expr::IntToFloat(Box::new(e)),
        (e, _) => e,
    }
}

#[derive(Clone)]
struct Lambda<'a> {
    /// The whole literal.
    span: Span,
    params: &'a [Param],
    body: &'a hir::Expr,
    /// The literal's type, in terms of the type variables its body is checked
    /// against.
    ty: &'a Ty,
    /// The enclosing variables the closure holds, in `Capture` index order.
    /// Function bindings are never captured: each use re-materializes them.
    captures: Vec<Symbol>,
}

struct Collector<'a> {
    typed: &'a Typed,
    captures: &'a HashMap<Target, Vec<Symbol>>,
    lambdas: HashMap<Target, Lambda<'a>>,
    var_tys: HashMap<Symbol, Cow<'a, Ty>>,
}

/// Find every function literal, its captures, and the type template of every
/// variable a closure might capture.
fn collect_lambdas<'a>(
    typed: &'a Typed,
    root: &'a hir::Expr,
    captures: &'a HashMap<Target, Vec<Symbol>>,
) -> (HashMap<Target, Lambda<'a>>, HashMap<Symbol, Cow<'a, Ty>>) {
    let mut c = Collector {
        typed,
        captures,
        lambdas: HashMap::new(),
        var_tys: HashMap::new(),
    };
    c.walk(root);
    (c.lambdas, c.var_tys)
}

impl<'a> Collector<'a> {
    fn walk(&mut self, root: &'a hir::Expr) {
        let typed = self.typed;
        let mut pending = vec![root];
        while let Some(e) = pending.pop() {
            match &e.kind {
                ExprKind::Let {
                    symbol,
                    value,
                    rest,
                    ..
                } => {
                    pending.extend(rest.as_deref());
                    match &value.kind {
                        ExprKind::Func { params, body } => {
                            let ty = &typed.schemes[symbol].ty;
                            self.lambda(Target::Named(*symbol), value.span, ty, params, body);
                        }
                        _ => {
                            self.var_tys
                                .insert(*symbol, Cow::Borrowed(&typed.node_types[&value.id]));
                            pending.push(value);
                        }
                    }
                }
                ExprKind::Func { params, body } => {
                    let ty = &typed.node_types[&e.id];
                    self.lambda(Target::Anon(e.id), e.span, ty, params, body);
                }
                ExprKind::Match { arms, .. } => {
                    for binder in arms.iter().flat_map(|a| a.pattern.payload.binders()) {
                        self.var_tys.insert(
                            binder.symbol,
                            Cow::Borrowed(&typed.binder_types[&binder.symbol]),
                        );
                    }
                    push_children(e, &mut pending);
                }
                _ => push_children(e, &mut pending),
            }
        }
    }

    fn lambda(
        &mut self,
        target: Target,
        span: Span,
        ty: &'a Ty,
        params: &'a [Param],
        body: &'a hir::Expr,
    ) {
        // A function whose type mentions itself through a record is a `μ`
        // at the head; its parameters are those of the unfolding.
        match ty {
            Ty::Func(args, _) => {
                for (param, ty) in params.iter().zip(args) {
                    self.var_tys.insert(param.symbol, Cow::Borrowed(ty));
                }
            }
            Ty::Rec(..) => {
                if let Ty::Func(args, _) = ty.unfold_head() {
                    for (param, ty) in params.iter().zip(args) {
                        self.var_tys.insert(param.symbol, Cow::Owned(ty));
                    }
                }
            }
            _ => {}
        }
        self.lambdas.insert(
            target,
            Lambda {
                span,
                params,
                body,
                ty,
                captures: self.captures[&target].clone(),
            },
        );
        self.walk(body);
    }
}

/// A function literal at one instantiation: its target, its type at the use,
/// and the types of its captured variables.
type SpecKey = (Target, Ty, Vec<Ty>);

/// The most specialized functions one program may need. Specialization is
/// exponential in the program: a chain of generic functions that each call the
/// next at two different types needs a copy per type path, from types of
/// constant size, so no checker-side size bound reaches it.
const MAX_SPECIALIZATIONS: usize = 1 << 14;

/// The lowering in progress. Each part owns one kind of state, and a function
/// takes the parts it reads or writes.
struct Mono<'a> {
    src: Source<'a>,
    layouts: Layouts,
    imports: Imports,
    funcs: Funcs,
    work: Worklist,
    /// The prelude's `Value` type, which `describe` builds; known once a use of
    /// `describe` has been seen.
    value_ty: Option<Ty>,
}

impl Mono<'_> {
    fn lower_ty(&mut self, ty: &Ty) -> MTy {
        self.layouts.lower_ty(&self.imports, ty)
    }

    fn deriver(&mut self) -> structural::Deriver<'_> {
        structural::Deriver {
            layouts: &mut self.layouts,
            imports: &self.imports,
            funcs: &mut self.funcs,
            tag_ranks: self.src.tag_ranks,
            value_ty: self.value_ty.as_ref(),
        }
    }
}

/// What the checker and the host fix before lowering starts; never written.
struct Source<'a> {
    profile: Profile,
    /// What a task that would wait stops the program with.
    waiting: &'static str,
    /// Whether `spawn` and `channel` call the host's threads and locks instead of running at the
    /// call.
    threads: bool,
    /// Whether `spawn` calls the host to run a task at once and catch its failure.
    caught: bool,
    typed: &'a Typed,
    /// What the host sends and draws, which the interactive glue marshals.
    vocab: &'a Vocab,
    /// The host's decoder functions, which its event constructors call.
    decoders: &'a [Decoder],
    lambdas: HashMap<Target, Lambda<'a>>,
    var_tys: HashMap<Symbol, Cow<'a, Ty>>,
    /// The value of each generalized value binding. A use lowers the value at
    /// the use's type, so no copy is bound or captured.
    values: HashMap<Symbol, &'a hir::Expr>,
    /// The host function of each `foreign` binding.
    foreign: HashMap<Symbol, ForeignFn>,
    /// Each label's place in declaration order, which `<` follows. A label the
    /// checker did not rank sorts last.
    tag_ranks: &'a HashMap<String, u32>,
    /// Whether to turn the prelude's `write_value(describe(x), ..)` into the
    /// derived writer of `x`'s type.
    fuse: bool,
    /// The prelude's `write_value`, when the program reaches it.
    write_value: Option<Symbol>,
    /// The prelude's own function definitions by name, which the compiler calls for the
    /// built-ins it lowers (`channel` calls the `queue_*` functions).
    prelude: HashMap<&'a str, Symbol>,
}

/// The program's types as the tables a `Program` carries: signatures, heap
/// layouts and string data, plus the memo tables that keep a type's lowering
/// unique.
struct Layouts {
    sigs: Vec<Sig>,
    shapes: Vec<Layout>,
    data: Vec<Vec<u8>>,
    /// The variant types lowered and the types they are made of.
    types: Types,
    /// The layout of each variant type. Types in one `Family` share an id. A
    /// recursive layout names itself, so a type is registered here before its
    /// payloads are lowered: reaching it again finds the id instead of lowering
    /// it forever.
    variants: HashMap<TypeId, LayoutId>,
    /// The lowering of each `μ` over a function or record, keyed by canonical
    /// form. Registered before the body is lowered, so a back edge finds it.
    rec_tys: HashMap<Ty, MTy>,
    families: Vec<Family>,
    /// The global tag number of each label, in sorted label order.
    tags: HashMap<String, u32>,
}

impl Layouts {
    fn new(labels: BTreeSet<String>) -> Layouts {
        Layouts {
            sigs: Vec::new(),
            shapes: Vec::new(),
            data: Vec::new(),
            types: Types::default(),
            variants: HashMap::new(),
            rec_tys: HashMap::new(),
            families: Vec::new(),
            tags: labels.into_iter().zip(0..).collect(),
        }
    }
}

/// The functions of the output program by id, and the ones the compiler
/// makes for itself rather than from a source literal.
struct Funcs {
    /// `None` while a function is reserved but not yet lowered.
    out: Vec<Option<Func>>,
    /// The zero-capture closure wrapper for each function used as a value. The
    /// wrappers are the funcref-table members: the functions with an `env`.
    wrappers: HashMap<FuncId, FuncId>,
    /// The equality, printing and arithmetic functions derived from types.
    derived: HashMap<(structural::Derived, Ty), FuncId>,
    /// The function that calls a foreign binding with its own parameters, for
    /// one used as a value.
    foreign_fns: HashMap<Symbol, FuncId>,
    /// The function that makes the handle of each task built-in, by its use type.
    tasks: HashMap<(Builtin, Ty), FuncId>,
    /// The function that calls a spawned task's job, once a program spawns on threads.
    task_main: Option<FuncId>,
}

impl Funcs {
    /// Slot 0 is the entry function, filled last.
    fn new() -> Funcs {
        Funcs {
            out: vec![None],
            wrappers: HashMap::new(),
            derived: HashMap::new(),
            foreign_fns: HashMap::new(),
            tasks: HashMap::new(),
            task_main: None,
        }
    }

    fn reserve(&mut self) -> FuncId {
        self.out.push(None);
        FuncId(self.out.len() as u32 - 1)
    }

    fn push(&mut self, func: Func) -> FuncId {
        let id = self.reserve();
        self.define(id, func);
        id
    }

    fn define(&mut self, id: FuncId, func: Func) {
        self.out[id.0 as usize] = Some(func);
    }
}

/// The specializations asked for and not yet lowered, and the bookkeeping that
/// bounds them.
#[derive(Default)]
struct Worklist {
    specs: HashMap<SpecKey, FuncId>,
    /// Each specialization still to lower, with the use site that asked for it.
    pending: Vec<(FuncId, Target, Subst, Vec<Ty>, Span)>,
    errors: Vec<GoatError>,
    /// The top-level binding each method literal sits in, by literal.
    method_bindings: HashMap<ExprId, String>,
    /// Each specialization of a method literal, with its binding.
    method_funcs: Vec<(FuncId, String)>,
}

/// The variant types that share one layout. A layout is a table from the global
/// tag number to payload slots, and every use of a value must see the same
/// table, so a value matched at two widths (`[A]` and `[A, B]`) needs both
/// types in one family. The layout is the union of the members' tags. That is
/// width-independent because a cell is sized and dispatched by its stored tag,
/// and sound because members agree on every tag they share: the checker's row
/// unification guarantees it for the types of one value, and `Mono::agrees`
/// enforces it before a type joins.
struct Family {
    layout: LayoutId,
    /// The payload type of each tag some member has, from its first provider.
    payloads: HashMap<String, TypeId>,
}

/// Variant types assumed to join a family while `Mono::agrees` checks them: a
/// recursive type is compared against a family with itself assumed in it.
type Assumed = Vec<(TypeId, LayoutId)>;

struct FnCx {
    subst: Subst,
    locals: HashMap<Symbol, Local>,
    /// The `Capture` index of each captured variable.
    captures: HashMap<Symbol, usize>,
    /// A capturing function's own name and `env`; the name refers to the
    /// closure being run, never to a stored capture.
    self_env: Option<(Symbol, Local)>,
    next: u32,
    tys: BTreeMap<Local, MTy>,
}

impl FnCx {
    fn new(subst: Subst) -> FnCx {
        FnCx {
            subst,
            locals: HashMap::new(),
            captures: HashMap::new(),
            self_env: None,
            next: 0,
            tys: BTreeMap::new(),
        }
    }

    fn fresh(&mut self, ty: MTy) -> Local {
        self.next += 1;
        let local = Local(self.next - 1);
        self.tys.insert(local, ty);
        local
    }

    fn into_func(self, params: Vec<(Local, MTy)>, env: Option<Env>, ret: MTy, body: Expr) -> Func {
        Func {
            params,
            env,
            ret,
            body,
            locals: self.tys,
            borrowed: Default::default(),
        }
    }
}

/// The index of `item` in `items`, pushing it first if absent.
fn intern_index<T: PartialEq>(items: &mut Vec<T>, item: T) -> usize {
    items.iter().position(|i| *i == item).unwrap_or_else(|| {
        items.push(item);
        items.len() - 1
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use goat_testkit::turtle::check_with_prelude;

    #[test]
    fn the_step_limit_blames_the_use_site_that_asked_for_the_specialization() {
        let src = "double = program(x) do x + x done\ndouble(2)";
        let checked = check_with_prelude("tag List = Empty | Link(_, List)", src).expect("checks");
        let errors =
            lower(&checked, Profile::Desktop, Tasks::AtSpawn, 0, true).expect_err("step limit");
        let [error] = &errors[..] else {
            panic!("one error: {errors:?}");
        };
        assert_eq!(error.message, "program too complex");
        assert!(!error.span.in_prelude());
        assert_eq!(&src[error.span.start..error.span.end], "double");
    }
}

#[cfg(test)]
mod nesting_growth {
    use super::*;

    const HEADER: &str = "tag P = A([_]) | B([{v: _}]) | E(_)\n";

    /// The steps taken over types while lowering a value nested `depth` levels, wrapped in
    /// each of `wraps` in turn.
    fn work(wraps: &[(&str, &str)], depth: usize) -> usize {
        let value = wraps
            .iter()
            .cycle()
            .take(depth)
            .fold("1".to_string(), |inner, (open, close)| {
                format!("{open}{inner}{close}")
            });
        let checked = goat_testkit::turtle::check(&format!("{HEADER}x = {value}\nprint(1)"))
            .expect("type-checks");
        let before = crate::canon::work();
        mono(&checked).expect("monomorphizes");
        crate::canon::work() - before
    }

    /// Twice the depth is at most about four times the steps.
    #[test]
    fn the_steps_over_a_nested_values_types_grow_no_faster_than_its_depth_squared() {
        let list = ("A([", "])");
        let record = ("B([{v: ", "}])");
        let bare = ("E(", ")");
        for wraps in [&[list][..], &[record], &[bare], &[list, bare, record]] {
            let (half, full) = (work(wraps, 15), work(wraps, 30));
            assert!(full <= 5 * half, "{wraps:?}: {half} steps, then {full}");
        }
    }
}
