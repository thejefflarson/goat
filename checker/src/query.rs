//! Editor queries over a program that may be half typed (ADR 0022 §4): which
//! names are in scope at a cursor, what type an expression has, and the
//! completions those give. The parser recovers a tree from any buffer; this
//! module *heals* a copy of that tree's source into a program the strict
//! parser accepts, runs lowering and inference on it, and reads the answers
//! back at the original offsets. Nothing here reports an error: a buffer the
//! checker cannot make sense of yields fewer answers, not a diagnostic.
//!
//! Healing sets aside what the parser could not place (`ERROR` nodes), the
//! half-typed word at the cursor (`.fo`, an arm head `Ci`), and fills each
//! `MISSING` piece with text that checks: a keyword, a bracket, or
//! `trap("")`, an expression of any type. The unfinished access at the cursor
//! becomes such an expression too, one that holds its receiver.

mod model;

use crate::hir::walk::for_each_node;
use crate::hir::{Builtin, Expr, ExprId, ExprKind, FileId};
use crate::infer::{ProgramFacts, Typed, infer_partial};
use crate::lower::{PreludeLowered, RECEIVER_NAME, is_internal_tag, is_program_literal};
use crate::ty::{Row, Scheme, Ty, surface_name};
use crate::vocab::Vocab;
use goat_parser::cst::{Child, Cst, Goat, Match, Node, TagCase};
use goat_parser::interp::parse_recovering;
use goat_parser::lexer;
use goat_parser::query::Role;
use goat_parser::rule::Rule;
use goat_unify::stats::Stats;
use model::ModelRead;
use std::collections::{HashMap, HashSet};
use std::ops::Range;

/// The keywords that can begin an expression, besides the function-literal ones.
const OPERAND_KEYWORDS: [&str; 7] = ["if", "match", "repeat", "for", "true", "false", "not"];

fn operand_keywords() -> impl Iterator<Item = &'static str> {
    OPERAND_KEYWORDS.into_iter().chain(lexer::FUNCTION_KEYWORDS)
}

/// Where a name in scope comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    Program,
    Prelude,
    Builtin,
}

/// A name in scope, with what is known about its value.
#[derive(Clone, Debug, PartialEq)]
pub struct Binding {
    pub name: String,
    pub origin: Origin,
    pub ty: Option<Ty>,
    /// The parameter names, when the value is a `program` or a builtin.
    pub params: Option<Vec<String>>,
}

#[derive(Clone, Debug)]
struct Known {
    ty: Option<Ty>,
    params: Option<Vec<String>>,
}

struct Program {
    root: Expr,
    /// Whether it binds what makes it a window program.
    interactive: bool,
    typed: Typed,
    /// The prelude's tag names the program has replaced.
    replaced: HashSet<String>,
}

/// A buffer made checkable: its text, and where the fills went.
#[derive(Default)]
struct Healed {
    source: String,
    /// `(offset in the buffer, bytes filled in there)`, by offset.
    fills: Vec<(usize, usize)>,
}

impl Healed {
    /// `offset` of the buffer in the healed text. A fill at `offset` sits
    /// before a span that starts there and after one that ends there.
    fn map(&self, offset: usize, ends: bool) -> usize {
        let shift: usize = self
            .fills
            .iter()
            .filter(|(at, _)| *at < offset || (*at == offset && !ends))
            .map(|(_, len)| len)
            .sum();
        offset + shift
    }
}

/// Which expressions [`Analysis::type_of`] can be asked about.
enum Asked {
    Any,
    /// The one at this span of the buffer, or none at all.
    Only(Option<Range<usize>>),
    /// The record a field is being completed on, at this span.
    Receiver(Range<usize>),
}

pub struct Analysis {
    cst: Cst,
    healed: Healed,
    program: Option<Program>,
    /// What each binder of the program is, by name and healed start offset.
    binders: HashMap<(String, usize), Known>,
    prelude: Vec<Binding>,
    tags: Vec<TagInfo>,
    /// The [`Asked::Receiver`]'s type, when it reads a window program's model.
    model_receiver: Option<Ty>,
}

impl Analysis {
    /// Analyze `cst`, the recovered tree of a buffer, against a host's
    /// `prelude` source and its `lowered` form. `cursor` picks the half-typed
    /// word to set aside.
    pub fn new(prelude: &str, lowered: &PreludeLowered, cst: Cst, cursor: usize) -> Analysis {
        Analysis::asking(prelude, lowered, cst, cursor, Asked::Any)
    }

    /// Writing a type out costs its whole size, so only those `asked` for are written, with the
    /// ones the binders take theirs from.
    fn asking(
        prelude: &str,
        lowered: &PreludeLowered,
        cst: Cst,
        cursor: usize,
        asked: Asked,
    ) -> Analysis {
        let vocab = lowered.vocab();
        let mut healed = heal(&cst, cursor);
        let user = lowered.lower_user(&healed.source).or_else(|_| {
            healed = Healed::default();
            lowered.lower_user("")
        });
        let mut model_receiver = None;
        let program = user.ok().map(|user| {
            let mut facts = ProgramFacts::new(user.dot_calls, user.takes, healed.source.clone());
            facts.known = user.known;
            facts.groups = user.groups;
            let replaced = user.replaced.keys().cloned().collect();
            facts.replaced = user.replaced;
            let model = match (&asked, &user.interactive) {
                (Asked::Receiver(span), Some(contract)) => {
                    node_at(&user.root, &healed, span.clone())
                        .and_then(|receiver| ModelRead::of(&user.root, contract, receiver))
                }
                _ => None,
            };
            facts.reads = match asked {
                Asked::Any => None,
                Asked::Only(span) => Some(types_read(&user.root, &healed, span)),
                Asked::Receiver(span) => Some(types_read(&user.root, &healed, Some(span))),
            };
            if let (Some(reads), Some(model)) = (&mut facts.reads, &model) {
                reads.insert(model.init);
            }
            let (typed, _) = infer_partial(
                &user.root,
                user.interactive.as_ref(),
                vocab,
                facts,
                &mut Stats::default(),
            );
            model_receiver = model.and_then(|model| model.record(&typed));
            Program {
                interactive: user.interactive.is_some(),
                root: user.root,
                typed,
                replaced,
            }
        });
        let (binders, prelude_names) = program
            .as_ref()
            .map(|program| read_binders(program, lowered))
            .unwrap_or_default();
        Analysis {
            tags: tags(prelude, vocab, &cst),
            cst,
            healed,
            program,
            binders,
            prelude: prelude_names,
            model_receiver,
        }
    }

    pub fn cst(&self) -> &Cst {
        &self.cst
    }

    /// The type of the expression `node` covers, when the checker settled one.
    pub fn type_of(&self, node: Node) -> Option<Ty> {
        self.type_of_span(node.trimmed_span())
    }

    /// [`Analysis::type_of`] for the expression at `span`.
    pub fn type_of_span(&self, span: Range<usize>) -> Option<Ty> {
        let program = self.program.as_ref()?;
        let found = node_at(&program.root, &self.healed, span)?;
        program.typed.node_types.get(&found.id).cloned()
    }

    /// `ty` as a kid reads it: a group by its name, a type variable as a letter.
    pub fn show(&self, ty: &Ty) -> String {
        match &self.program {
            Some(program) => program.typed.show(ty),
            None => ty.to_string(),
        }
    }

    /// The names visible at `offset`: the program's own, innermost and latest
    /// first, then the prelude's that a program is meant to call and the builtins.
    pub fn scope_at(&self, offset: usize) -> Vec<Binding> {
        let mut own: Vec<Binding> = Vec::new();
        for (name, start) in visible_names(&self.cst, offset).into_iter().rev() {
            if own.iter().any(|b| b.name == name) {
                continue;
            }
            let known = self
                .binders
                .get(&(name.clone(), self.healed.map(start, false)));
            own.push(Binding {
                name,
                origin: Origin::Program,
                ty: known.and_then(|k| k.ty.clone()),
                params: known.and_then(|k| k.params.clone()),
            });
        }
        let shadowed = |name: &str| own.iter().any(|b| b.name == name);
        let prelude = self.prelude.iter().filter(|b| !shadowed(&b.name)).cloned();
        let builtins = Builtin::ALL
            .iter()
            .filter(|b| !shadowed(b.name()))
            .map(|b| Binding {
                name: b.name().into(),
                origin: Origin::Builtin,
                ty: None,
                params: Some(match b {
                    Builtin::Describe => vec!["value".into()],
                    Builtin::WriteText => vec!["text".into()],
                    Builtin::WriteNumber | Builtin::WriteWhole => vec!["number".into()],
                    Builtin::EndLine | Builtin::Channel => Vec::new(),
                    Builtin::Trap => vec!["message".into()],
                    Builtin::BoundedChannel => vec!["capacity".into()],
                    Builtin::Spawn => vec!["task".into()],
                }),
            });
        let rest: Vec<Binding> = prelude.chain(builtins).collect();
        own.extend(rest);
        own
    }

    /// Every tag a program may use, the program's own first.
    pub fn tags(&self) -> &[TagInfo] {
        &self.tags
    }

    fn suggested_tags(&self) -> impl Iterator<Item = &TagInfo> {
        self.tags.iter().filter(|tag| !tag.internal)
    }
}

/// The expression of `root` that `span` of the buffer covers.
fn node_at<'a>(root: &'a Expr, healed: &Healed, span: Range<usize>) -> Option<&'a Expr> {
    let (start, end) = (healed.map(span.start, false), healed.map(span.end, true));
    let slack = |to: usize| {
        healed
            .source
            .get(end..to)
            .is_some_and(|s| s.trim().is_empty())
    };
    let mut found = None;
    for_each_node(root, &mut |e| {
        let at = e.span;
        if found.is_none()
            && at.file == FileId::User
            && at.start == start
            && at.end >= end
            && slack(at.end)
        {
            found = Some(e);
        }
    });
    found
}

/// The expressions whose types an analysis reads: the functions, whose types give their
/// parameters', and the one `asked` for.
fn types_read(root: &Expr, healed: &Healed, asked: Option<Range<usize>>) -> HashSet<ExprId> {
    let mut read: HashSet<ExprId> = asked
        .and_then(|span| node_at(root, healed, span))
        .map(|e| e.id)
        .into_iter()
        .collect();
    for_each_node(root, &mut |e| {
        if e.span.file == FileId::User && matches!(e.kind, ExprKind::Func { .. }) {
            read.insert(e.id);
        }
    });
    read
}

/// A scheme's type for the editor: a quantified variable that can only be a
/// number reads as `Number`, not as a bare variable.
fn shown(typed: &Typed, scheme: &Scheme) -> Ty {
    scheme
        .vars
        .iter()
        .filter(|var| typed.number_vars.contains(var))
        .fold(scheme.ty.clone(), |ty, var| ty.substitute(*var, &Ty::Float))
}

fn known(typed: &Typed, symbol: &u32, value: &Expr) -> Known {
    let params = match &value.kind {
        ExprKind::Func { params, .. } => Some(params.iter().map(|p| p.name.clone()).collect()),
        _ => None,
    };
    Known {
        ty: typed.schemes.get(symbol).map(|s| shown(typed, s)),
        params,
    }
}

/// The program's binders with their types, keyed by name and start offset, and
/// the names the prelude offers it.
fn read_binders(
    program: &Program,
    lowered: &PreludeLowered,
) -> (HashMap<(String, usize), Known>, Vec<Binding>) {
    let typed = &program.typed;
    let mut binders = HashMap::new();
    for_each_node(&program.root, &mut |e| {
        if e.span.file != FileId::User {
            return;
        }
        match &e.kind {
            ExprKind::Let {
                symbol,
                name,
                value,
                ..
            } if name != RECEIVER_NAME => {
                binders.insert((name.clone(), e.span.start), known(typed, symbol, value));
            }
            ExprKind::Func { params, .. } => {
                let args = match typed.node_types.get(&e.id) {
                    Some(Ty::Func(args, _)) => args.as_slice(),
                    _ => &[],
                };
                for (p, ty) in params
                    .iter()
                    .zip(args.iter().map(Some).chain(std::iter::repeat(None)))
                {
                    let known = Known {
                        ty: ty.cloned(),
                        params: None,
                    };
                    binders.insert((p.name.clone(), p.span.start), known);
                }
            }
            ExprKind::Match { arms, .. } => {
                for p in arms.iter().flat_map(|arm| arm.pattern.payload.binders()) {
                    let known = Known {
                        ty: typed.binder_types.get(&p.symbol).cloned(),
                        params: None,
                    };
                    binders.insert((p.name.clone(), p.span.start), known);
                }
            }
            _ => {}
        }
    });
    let mut prelude = Vec::new();
    let mut next = Some(&program.root);
    while let Some(Expr {
        span,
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
        if span.file != FileId::Prelude {
            break;
        }
        let refused = program.interactive && lowered.is_run_once(*symbol);
        if name != "_" && !refused && !lowered.is_hidden(*symbol) {
            let known = known(typed, symbol, value);
            prelude.push(Binding {
                name: name.clone(),
                origin: Origin::Prelude,
                ty: known.ty,
                params: known.params,
            });
        }
        next = rest.as_deref();
    }
    (binders, prelude)
}

/// A tag a program may use.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TagInfo {
    pub name: String,
    /// The payload as declared, empty for a bare tag.
    pub payload: String,
    /// The closed group the tag belongs to, when its declaration names one.
    pub group: Option<usize>,
    /// One of the prelude's own, offered only to a `match` on a value that has it.
    pub internal: bool,
}

/// The tags `cst` declares, numbering each group from `next_group`.
pub(crate) fn declared_tags(cst: &Cst, next_group: &mut usize) -> Vec<TagInfo> {
    let source = cst.source();
    let mut found = Vec::new();
    let decls = Goat::cast(cst.root())
        .into_iter()
        .flat_map(|goat| goat.tag_decls());
    for decl in decls {
        let cases: Vec<_> = decl.cases().collect();
        let payload = |case: &TagCase| {
            let types: Vec<&str> = case
                .node()
                .children()
                .skip(1)
                .map(|ty| &source[ty.trimmed_span()])
                .collect();
            types.join(", ")
        };
        let flat = decl.group().is_none()
            && matches!(cases.as_slice(), [case] if case.node().children().count() == 1);
        let group = (!flat).then(|| {
            *next_group += 1;
            *next_group - 1
        });
        found.extend(cases.iter().filter_map(|case| {
            Some(TagInfo {
                name: case.name()?.text().to_string(),
                payload: payload(case),
                group,
                internal: false,
            })
        }));
    }
    found
}

/// Every tag a program may use: its own declarations first, in order, then the
/// prelude's (the list's `Empty` and `Link` among them) and the host's by name.
fn tags(prelude: &str, vocab: &Vocab, cst: &Cst) -> Vec<TagInfo> {
    let mut groups = 0;
    let mut tags = declared_tags(cst, &mut groups);
    let bare = |name: &str, payload: String| TagInfo {
        name: name.into(),
        payload,
        group: None,
        internal: false,
    };
    let from_prelude = declared_tags(&parse_recovering(prelude).cst, &mut groups);
    let mut rest: Vec<TagInfo> = from_prelude
        .into_iter()
        .map(|tag| TagInfo {
            internal: is_internal_tag(&tag.name),
            ..tag
        })
        .chain(
            vocab
                .events
                .iter()
                .map(|e| bare(&e.name, e.payload.to_string())),
        )
        .chain(
            vocab
                .shapes
                .iter()
                .map(|s| bare(&s.name, s.payload.to_string())),
        )
        .chain(vocab.keys.tags.iter().map(|(name, payload)| TagInfo {
            group: Some(groups),
            ..bare(name, payload.to_string())
        }))
        .collect();
    rest.sort_by(|a, b| a.name.cmp(&b.name));
    tags.extend(rest);
    let mut seen = HashSet::new();
    tags.retain(|t| seen.insert(t.name.clone()));
    tags
}

/// The names a pattern or parameter list binds, each with the offset it starts at.
fn pattern_names(node: Node) -> Vec<(String, usize)> {
    let mut names = Vec::new();
    let mut pending = vec![node];
    while let Some(n) = pending.pop() {
        if n.is_rule(Rule::Name) {
            names.push((n.text().to_string(), n.span().start));
        } else {
            let at = pending.len();
            pending.extend(n.children());
            pending[at..].reverse();
        }
    }
    names
}

/// Whether `node` has the direct token `word` ending at or before `offset`.
fn passed(cst: &Cst, node: Node, word: &str, offset: usize) -> bool {
    node.elements().any(|e| {
        matches!(e, Child::Token(t) if t.end <= offset && &cst.source()[t.start..t.end] == word)
    })
}

/// The functions of `block` and of what follows its destructurings, the last
/// first, each with the offset of its name.
fn block_functions(block: Node) -> Vec<(String, usize)> {
    let mut found = Vec::new();
    let mut next = Some(block);
    while let Some(links) = next.take() {
        for link in links.children() {
            match link.rule() {
                Some(Rule::Declaration)
                    if link
                        .child(Rule::Value)
                        .is_some_and(|value| is_program_literal(&value)) =>
                {
                    if let Some(name) = link.child(Rule::Name) {
                        found.push((name.text().to_string(), name.span().start));
                    }
                }
                Some(Rule::Destructure) => next = link.child(Rule::Expr),
                _ => {}
            }
        }
    }
    found.reverse();
    found
}

/// The names in scope at `offset`, a later entry shadowing an earlier one, each
/// with the offset of its name: what is bound above, and every function of the
/// blocks around.
pub(crate) fn visible_names(cst: &Cst, offset: usize) -> Vec<(String, usize)> {
    let path = cst.enclosing_path(offset);
    let mut found = Vec::new();
    for (i, node) in path.iter().enumerate() {
        let unfinished = path.get(i + 1).map(Node::span);
        let before = |child: &Node| {
            child.trimmed_span().end < offset
                && !(child.is_open() && Some(child.span()) == unfinished)
        };
        let Some(rule) = node.rule() else { continue };
        let continues = i > 0 && path[i - 1].is_rule(Rule::Destructure);
        if rule == Rule::Expr && !continues {
            found.extend(block_functions(*node));
        }
        match rule {
            Rule::Expr | Rule::Local => {
                for decl in node.children_of(Rule::Declaration).filter(before) {
                    if let Some(name) = decl.child(Rule::Name) {
                        found.push((name.text().to_string(), name.span().start));
                    }
                }
            }
            Rule::Destructure => {
                if node.child(Rule::Value).is_some_and(|v| before(&v)) {
                    for pattern in node.children().filter(|c| {
                        matches!(c.rule(), Some(Rule::RecordPattern | Rule::ListPattern))
                    }) {
                        found.extend(pattern_names(pattern));
                    }
                }
            }
            Rule::Function if passed(cst, *node, "do", offset) => {
                if let Some(params) = node.child(Rule::Params) {
                    found.extend(pattern_names(params));
                }
            }
            Rule::Arm if passed(cst, *node, "then", offset) => {
                if let Some(head) = node.children().next() {
                    // The tag's own name is not a binding.
                    let tag = usize::from(head.is_rule(Rule::Pattern));
                    found.extend(pattern_names(head).into_iter().skip(tag));
                }
            }
            Rule::CountLoop | Rule::EachLoop if passed(cst, *node, "do", offset) => {
                if let Some(name) = node.child(Rule::Name) {
                    found.push((name.text().to_string(), name.span().start));
                }
            }
            _ => {}
        }
    }
    if let Some(block) = path.last().and_then(|node| block_ahead(cst, *node, offset)) {
        found.extend(block_functions(block));
    }
    found
}

/// The block `node` holds that only trivia separates from a cursor before it.
fn block_ahead<'a>(cst: &Cst, node: Node<'a>, offset: usize) -> Option<Node<'a>> {
    let tokens = cst.root().tokens();
    node.children_of(Rule::Expr).find(|block| {
        let start = block.trimmed_span().start;
        offset <= start
            && tokens
                .iter()
                .all(|t| t.is_trivia() || t.end <= offset || t.start >= start)
    })
}

/// Whether `expected`, a `MISSING` node's label, is text the grammar spells
/// rather than the name of a rule.
fn is_literal(expected: &str) -> bool {
    !expected.starts_with(|c: char| c.is_alphabetic()) || lexer::keywords().contains(&expected)
}

/// Text that stands in for a missing piece and checks.
fn fill(expected: &str) -> String {
    if is_literal(expected) {
        return format!(" {expected} ");
    }
    match expected {
        "tag_case" => " Hole ",
        "number" => " 0 ",
        "string" => " \"\" ",
        "the end" => "",
        _ => " trap(\"\") ",
    }
    .into()
}

/// Text to write around a receiver so that it keeps its type, whatever that is,
/// and the whole can stand wherever the access could have: a statement, a
/// loop's body, a condition, a callee. It opens with `{`, which cannot turn the
/// line above into a call.
const HOLD: (&str, &str) = ("{receiver: ", ", any: trap(\"\")}.any");

/// The receiver of the access the cursor is in, and where that access's dot is.
fn receiver_at(cst: &Cst, cursor: usize) -> Option<(Range<usize>, usize)> {
    let context = cst.token_context(cursor);
    match context.role {
        Role::Field { base } => Some((base, context.previous?.start)),
        _ => None,
    }
}

/// Whether the parser placed all of `node`.
fn is_whole(node: Node) -> bool {
    let mut pending = vec![node];
    while let Some(node) = pending.pop() {
        if node.is_error() || node.is_missing() {
            return false;
        }
        pending.extend(node.children());
    }
    true
}

/// For each `for x in xs do` around `offset`, a binding of `x` to one of the
/// items of `xs`, to write after its `do`. A loop is a function of its own that
/// works on any list, so without this `x` has only the type its uses give it.
fn loop_items(cst: &Cst, offset: usize) -> Vec<(usize, String)> {
    cst.enclosing_path(offset)
        .into_iter()
        .filter(|node| node.is_rule(Rule::EachLoop))
        .filter_map(|node| {
            let name = node.child(Rule::Name)?.text();
            let list = node
                .child(Rule::Expr)
                .filter(|list| is_whole(*list))?
                .text();
            let after_do = node.elements().find_map(|e| match e {
                Child::Token(t) if t.end <= offset && &cst.source()[t.start..t.end] == "do" => {
                    Some(t.end)
                }
                _ => None,
            })?;
            let binding = format!(
                " {name} = match {list} do [head, ...tail] then head else trap(\"\") done; "
            );
            Some((after_do, binding))
        })
        .collect()
}

fn heal(cst: &Cst, cursor: usize) -> Healed {
    let receiver = receiver_at(cst, cursor);
    let mut blanks: Vec<Range<usize>> = Vec::new();
    let mut fills = receiver
        .as_ref()
        .map_or_else(Vec::new, |(_, dot)| loop_items(cst, *dot));
    let mut pending = vec![cst.root()];
    while let Some(node) = pending.pop() {
        let span = node.trimmed_span();
        let touches = span.start < cursor && cursor <= span.end;
        if node.is_error() {
            blanks.push(node.span());
            continue;
        }
        if node.is_missing() {
            fills.push((node.span().start, fill(node.expected().unwrap_or(""))));
            continue;
        }
        match node.rule() {
            Some(Rule::Access | Rule::Take)
                if touches || node.children().any(|c| c.is_missing()) =>
            {
                if let Some((base, _)) = receiver.as_ref().filter(|(_, dot)| *dot == span.start) {
                    fills.push((base.start, HOLD.0.into()));
                    fills.push((span.end, HOLD.1.into()));
                }
                blanks.push(span)
            }
            Some(Rule::Arm)
                if node.children().next().is_some_and(|head| {
                    let head = head.span();
                    head.start <= cursor && cursor <= head.end
                }) =>
            {
                blanks.push(span)
            }
            // An `else` keeps the scrutinee's type open to the arms about to be
            // written, instead of narrowing it to the ones so far.
            Some(Rule::MatchExpr)
                if (node.is_open() || touches)
                    && Match::cast(node).is_some_and(|m| m.otherwise().is_none()) =>
            {
                let source = cst.source();
                let done = node
                    .elements()
                    .filter_map(|e| match e {
                        Child::Token(t) if &source[t.start..t.end] == "done" => Some(t),
                        _ => None,
                    })
                    .last();
                fills.extend(done.map(|t| (t.start, " else trap(\"\") ".to_string())));
                for child in node.children() {
                    if child.expected() == Some("done") {
                        fills.push((child.span().start, " else trap(\"\") done ".into()));
                    } else {
                        pending.push(child);
                    }
                }
            }
            _ => {
                let at = pending.len();
                pending.extend(node.children());
                pending[at..].reverse();
            }
        }
    }
    let mut source = cst.source().to_string();
    for range in blanks {
        let blank = " ".repeat(range.len());
        source.replace_range(range, &blank);
    }
    fills.sort_by_key(|(at, _)| *at);
    for (at, text) in fills.iter().rev() {
        source.insert_str(*at, text);
    }
    Healed {
        source,
        fills: fills.iter().map(|(at, text)| (*at, text.len())).collect(),
    }
}

/// The labels of a row with their types, in order.
pub fn row_fields(row: &Row) -> Vec<(&str, &Ty)> {
    let mut out = Vec::new();
    let mut next = row;
    while let Row::Extend {
        label, field, rest, ..
    }
    | Row::Maybe {
        label, field, rest, ..
    } = next
    {
        out.push((label.as_str(), field.as_ref()));
        next = rest;
    }
    out
}

/// Whether a row can hold labels beyond the ones it lists.
fn row_is_open(row: &Row) -> bool {
    match row {
        Row::Empty => false,
        Row::Var(_) => true,
        Row::Extend { rest, .. } | Row::Maybe { rest, .. } => row_is_open(rest),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ItemKind {
    Variable,
    Function,
    Keyword,
    Tag,
    Field,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Item {
    pub label: String,
    pub kind: ItemKind,
    /// What follows the label in a list: a signature or a type.
    pub detail: String,
}

/// What can be typed at a cursor, best first, from the offset where the word
/// being typed starts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Completions {
    pub from: usize,
    pub items: Vec<Item>,
}

fn item(label: &str, kind: ItemKind, detail: impl Into<String>) -> Item {
    Item {
        label: label.into(),
        kind,
        detail: detail.into(),
    }
}

fn binding_item(analysis: &Analysis, b: &Binding) -> Item {
    let is_function = b.params.is_some() || matches!(b.ty, Some(Ty::Func(..)));
    let kind = if is_function {
        ItemKind::Function
    } else {
        ItemKind::Variable
    };
    let detail = match (&b.params, &b.ty) {
        (Some(params), _) => format!("({})", params.join(", ")),
        (None, Some(Ty::Var(_)) | None) => String::new(),
        (None, Some(ty)) => analysis.show(ty),
    };
    item(&b.name, kind, detail)
}

/// A tag's payload as the detail of a completion: nothing for a bare tag.
fn payload_detail(analysis: &Analysis, payload: &Ty) -> String {
    if *payload == Ty::Unit {
        String::new()
    } else {
        analysis.show(payload)
    }
}

/// How many times a buffer is punctuated and read again. The parser gives up on
/// the rest of a statement at a forgotten `;`, so one reading can hide the next.
const PUNCTUATION_ROUNDS: usize = 8;

/// The tree of the buffer with each `;` forgotten before `offset` written in,
/// and `offset` in that text: nothing is known about what follows such a gap.
fn punctuate(mut cst: Cst, mut offset: usize) -> (Cst, usize) {
    for _ in 0..PUNCTUATION_ROUNDS {
        let mut gaps = Vec::new();
        let mut pending = vec![cst.root()];
        while let Some(node) = pending.pop() {
            if node.expected() == Some(";") && node.span().start < offset {
                gaps.push(node.span().start);
            }
            pending.extend(node.children());
        }
        if gaps.is_empty() {
            break;
        }
        gaps.sort_unstable();
        let mut source = cst.source().to_string();
        for &gap in gaps.iter().rev() {
            source.insert(gap, ';');
        }
        offset += gaps.len();
        cst = parse_recovering(&source).cst;
    }
    (cst, offset)
}

/// Complete `source` at the byte `offset`, with a host's `prelude` source and
/// its `lowered` form. `None` where nothing completes: a comment, a string, a
/// number, a name being introduced.
pub fn complete(
    prelude: &str,
    lowered: &PreludeLowered,
    source: &str,
    offset: usize,
) -> Option<Completions> {
    let mut offset = offset.min(source.len());
    while !source.is_char_boundary(offset) {
        offset -= 1;
    }
    let (cst, at) = punctuate(parse_recovering(source).cst, offset);
    let context = cst.token_context(at);
    if context.role == Role::Nothing && context.expected.is_empty() {
        return None;
    }
    let asked = match &context.role {
        Role::Field { base } => Asked::Receiver(base.clone()),
        Role::ArmPattern { scrutinee, .. } => Asked::Only(scrutinee.clone()),
        _ => Asked::Only(None),
    };
    let analysis = Analysis::asking(prelude, lowered, cst, at, asked);
    let source = analysis.cst().source();
    let prefix = &source[context.prefix.clone()];
    let lowered = prefix.to_lowercase();

    let mut items: Vec<Item> = Vec::new();
    match &context.role {
        Role::Field { base } => {
            let ty = match &analysis.model_receiver {
                Some(model) => model.clone(),
                None => analysis.type_of_span(base.clone())?.unfold_head(),
            };
            let Ty::Record(row) = ty else { return None };
            items.extend(
                row_fields(&row)
                    .into_iter()
                    .map(|(label, ty)| item(label, ItemKind::Field, analysis.show(ty))),
            );
        }
        Role::ArmPattern { scrutinee, covered } => {
            let variant = scrutinee
                .clone()
                .and_then(|span| analysis.type_of_span(span))
                .map(|ty| ty.unfold_head());
            let (mut known, open) = match &variant {
                Some(Ty::Variant(row)) => (row_fields(row), row_is_open(row)),
                _ => (Vec::new(), true),
            };
            // An arm can't name a goat tag the program's own has replaced.
            let replaced = analysis.program.as_ref().map(|p| &p.replaced);
            known.retain(|(label, _)| replaced.is_none_or(|r| !r.contains(*label)));
            let known: Vec<_> = known
                .into_iter()
                .map(|(label, ty)| (surface_name(label), ty))
                .collect();
            let declared = |tag: &TagInfo| {
                let payload = known
                    .iter()
                    .find(|(name, _)| *name == tag.name)
                    .map_or(tag.payload.clone(), |(_, ty)| payload_detail(&analysis, ty));
                item(&tag.name, ItemKind::Tag, payload)
            };
            let group = known
                .iter()
                .find_map(|(name, _)| analysis.tags().iter().find(|t| t.name == *name)?.group);
            match group {
                Some(group) => items.extend(
                    analysis
                        .tags()
                        .iter()
                        .filter(|t| t.group == Some(group))
                        .map(declared),
                ),
                None => {
                    items.extend(
                        known.iter().map(|(tag, ty)| {
                            item(tag, ItemKind::Tag, payload_detail(&analysis, ty))
                        }),
                    );
                    if open {
                        items.extend(analysis.suggested_tags().map(declared));
                    }
                }
            }
            items.retain(|i| !covered.contains(&i.label));
            items.extend(["else", "done"].map(|k| item(k, ItemKind::Keyword, "")));
        }
        Role::Operand => {
            items.extend(
                analysis
                    .scope_at(context.prefix.start)
                    .iter()
                    .map(|b| binding_item(&analysis, b)),
            );
            items.extend(
                analysis
                    .suggested_tags()
                    .map(|t| item(&t.name, ItemKind::Tag, t.payload.clone())),
            );
            let foreign = (context
                .previous
                .is_some_and(|t| &source[t.start..t.end] == "="))
            .then_some("foreign");
            items.extend(
                operand_keywords()
                    .chain(foreign)
                    .map(|k| item(k, ItemKind::Keyword, "")),
            );
        }
        Role::Nothing => {}
    }
    items.extend(
        context
            .expected
            .iter()
            .map(|k| item(k, ItemKind::Keyword, "")),
    );

    let mut seen = HashSet::new();
    items.retain(|i| {
        i.label != prefix
            && i.label.to_lowercase().starts_with(&lowered)
            && seen.insert(i.label.clone())
    });
    Some(Completions {
        from: offset - prefix.len(),
        items,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower::lower_prelude;

    #[test]
    fn completion_writes_out_only_the_types_it_reads() {
        let lowered = lower_prelude("", &Vocab::empty()).expect("an empty prelude lowers");
        let source = "a = {x: 1, y: 2}\nf = program(p) do p.x + a.y done\nf(a)";
        let written = |asked| {
            let cst = parse_recovering(source).cst;
            let analysis = Analysis::asking("", &lowered, cst, 0, asked);
            analysis.program.expect("a program").typed.node_types.len()
        };
        let argument = source.len() - 2..source.len() - 1;
        assert_eq!(written(Asked::Only(None)), 1, "the one function");
        assert_eq!(written(Asked::Only(Some(argument))), 2);
        assert!(written(Asked::Any) > 10);
    }
}
