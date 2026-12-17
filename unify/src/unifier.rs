//! The unifier over the checker's types: the substitution, the constraint tables, and the
//! algorithms that bind variables, unify types and rows, tie recursive knots and settle absent
//! fields. A failure is data (a [`Raised`] with the [`Marks`] where it happened); the checker
//! writes the message after unifying has gone on.

use crate::budget::{Assumed, Budget, Knots, MAX_UNFOLDINGS_PER_UNIFY};
use crate::envtrack;
use crate::kinds::{Kind, Kinds, Offender, Violation, is_list_tag};
use crate::plain::{self, Assume, Outside};
use crate::span::Span;
use crate::stats;
pub use crate::store::Marks;
use crate::store::Store;
use crate::table::{Table, Trail};
use crate::ty::{ABSENT, Origin, PRESENT, Row, Ty, TypeVar};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};
use std::ops::Deref;
use std::rc::Rc;
use std::sync::Arc;
use vstd::prelude::Ghost;

/// How deep [`plain::unify_plain`] recurses before it hands the pair to the rest of the
/// unifier, which then starts it afresh.
const PLAIN_FUEL: u32 = 256;

/// The unifier as [`plain::Outside`] sees it: the store lives in the plain unifier's hands, so
/// each call puts it back in the unifier for as long as the call runs.
struct Rest<'u> {
    unifier: &'u mut Unifier,
    span: Span,
}

fn row_kind(variant: bool) -> RowKind {
    if variant {
        RowKind::Variant
    } else {
        RowKind::Record
    }
}

impl Rest<'_> {
    fn with<T>(&mut self, store: &mut Store, f: impl FnOnce(&mut Unifier) -> T) -> T {
        std::mem::swap(&mut self.unifier.store, store);
        let result = f(self.unifier);
        std::mem::swap(&mut self.unifier.store, store);
        result
    }
}

impl Outside for Rest<'_> {
    fn within_budget(&mut self, store: &mut Store, ty: &Ty) -> bool {
        self.with(store, |u| u.within_unfold_budget(ty))
    }

    fn binding(&mut self, store: &Store, var: TypeVar, ty: &Ty) {
        self.unifier.check_binding(store, var, ty);
    }

    fn row_binding(&mut self, var: TypeVar) {
        self.unifier.check_row_binding(var);
    }

    fn note_bound(&mut self, var: TypeVar) {
        self.unifier.bound.push(var);
    }

    fn too_complex(&mut self, store: &mut Store) {
        let span = self.span;
        self.with(store, |u| u.report_too_complex(span));
    }

    fn clash(&mut self, store: &mut Store, a: &Ty, b: &Ty) {
        let (span, failure) = (
            self.span,
            UnifyFailure::Mismatch {
                a: a.clone(),
                b: b.clone(),
            },
        );
        self.with(store, |u| u.raise(span, failure));
    }

    fn not_number(&mut self, store: &mut Store, t: &Ty, found_is_number: bool) {
        let (span, failure) = (
            self.span,
            UnifyFailure::NotNumber {
                ty: t.clone(),
                found_is_number,
            },
        );
        self.with(store, |u| u.raise(span, failure));
    }

    fn method_flag(&mut self, store: &mut Store, label: &str) {
        let (span, failure) = (
            self.span,
            UnifyFailure::MethodFlag {
                label: label.to_string(),
            },
        );
        self.with(store, |u| u.raise(span, failure));
    }

    fn arity(&mut self, store: &mut Store, a: &Ty, b: &Ty) {
        let (span, failure) = (
            self.span,
            UnifyFailure::Arity {
                a: a.clone(),
                b: b.clone(),
            },
        );
        self.with(store, |u| u.raise(span, failure));
    }

    fn unexpected_label(
        &mut self,
        store: &mut Store,
        label: &str,
        a: &Row,
        b: &Row,
        variant: bool,
    ) {
        let failure = UnifyFailure::Unexpected {
            kind: row_kind(variant),
            label: label.to_string(),
            rows: [a.clone(), b.clone()],
        };
        let span = self.span;
        self.with(store, |u| u.raise(span, failure));
    }

    fn missing_label(&mut self, store: &mut Store, label: &str, a: &Row, b: &Row, variant: bool) {
        let failure = UnifyFailure::Missing {
            kind: row_kind(variant),
            label: label.to_string(),
            rows: [a.clone(), b.clone()],
        };
        let span = self.span;
        self.with(store, |u| u.raise(span, failure));
    }

    fn within_row_budget(&mut self, store: &mut Store, row: &Row) -> bool {
        self.with(store, |u| {
            u.spend_on_row(row, &Budget::for_unfolding()).is_some()
        })
    }

    fn fields_clash(&mut self, store: &mut Store, a: &Ty, b: &Ty) -> bool {
        self.with(store, |u| u.fields_clash(a, b))
    }

    fn forced_absent(&mut self, store: &mut Store, label: &str, a: &Ty, b: &Ty) {
        let span = self.span;
        self.with(store, |u| {
            let why = Forced::Clash {
                a: u.shown(a),
                b: u.shown(b),
            };
            u.forced_absent.push(ForcedAbsent {
                label: label.to_string(),
                span,
                why,
            });
        });
    }

    fn entry_start(&mut self) -> usize {
        self.unifier.settled
    }

    fn entry_done(&mut self, start: usize, a: &Origin, b: &Origin) {
        let (span, unifier) = (self.span, &mut *self.unifier);
        unifier.settled = unifier.raised.len();
        let Some(element) = a.0.or(b.0).filter(|o| *o != span && !o.in_prelude()) else {
            return;
        };
        for raised in &mut unifier.raised[start..] {
            raised.element.get_or_insert((span, element));
        }
    }

    fn escape_row(&mut self, store: &mut Store, a: &Row, b: &Row, variant: bool) {
        let span = self.span;
        let kind = row_kind(variant);
        self.with(store, |u| {
            if cfg!(debug_assertions) {
                stats::row_escaped(u.escape_reason(a, b));
            }
            u.unify_row(a, b, span, kind);
        });
    }

    fn surfaced(&mut self, grown: TypeVar, first: TypeVar) {
        self.unifier.note_surfaced(grown, first);
    }

    fn note_rows(&mut self, plain: bool) {
        stats::rows_finished(plain);
    }

    fn assume(&mut self, a: &Ty, b: &Ty) -> Assume {
        let unifier = &mut *self.unifier;
        if a == b {
            Assume::Same
        } else if unifier.assumed.len() > MAX_UNFOLDINGS_PER_UNIFY {
            Assume::TooMany
        } else if unifier.assumed.insert(pair_hash(a, b), a, b) {
            Assume::New
        } else {
            Assume::Hit
        }
    }

    fn escape(&mut self, store: &mut Store, a: &Ty, b: &Ty) {
        let span = self.span;
        self.with(store, |u| {
            if cfg!(debug_assertions) {
                stats::row_escaped(u.escape_reason_ty(a, b));
            }
            u.unify_node(a, b, span);
        });
    }
}

/// A hash map for keys that are small integers or addresses, where the default
/// hasher's resistance to crafted keys buys nothing and costs a lookup most of
/// its time.
pub type IdMap<K, V> = HashMap<K, V, BuildHasherDefault<IdHasher>>;

#[derive(Default)]
pub struct IdHasher(u64);

/// A hasher that folds every write into its state, for hashing a structure
/// piece by piece at a fraction of the default hasher's cost per piece.
#[derive(Default)]
pub struct FoldHasher(u64);

impl Hasher for FoldHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.write_u64(u64::from(*byte));
        }
    }

    fn write_u64(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    fn write_u32(&mut self, word: u32) {
        self.write_u64(u64::from(word));
    }

    fn write_usize(&mut self, word: usize) {
        self.write_u64(word as u64);
    }
}

impl Hasher for IdHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.0 = (self.0 ^ u64::from(*byte)).wrapping_mul(0x100_0000_01b3);
        }
    }

    fn write_u32(&mut self, id: u32) {
        self.write_u64(u64::from(id));
    }

    fn write_usize(&mut self, id: usize) {
        self.write_u64(id as u64);
    }

    fn write_u64(&mut self, id: u64) {
        self.0 = id.wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(26);
    }
}

/// What an occurs check has already searched, which holds no match: a
/// variable or a shared recursive body is searched once however often it is
/// mentioned.
#[derive(Default)]
pub struct Seen {
    vars: HashSet<TypeVar>,
    row_vars: HashSet<TypeVar>,
    bodies: HashSet<*const Ty>,
}

/// Types and rows resolved since the substitution last changed.
#[derive(Default)]
pub struct Resolved {
    epoch: u64,
    vars: IdMap<TypeVar, Ty>,
    rows: IdMap<TypeVar, Row>,
}

/// A substitution that remembers which variables were bound since
/// the variables bound since a caller last looked last looked. Each binding records its trail
/// position and none is deleted, so the store can be read as it stood at an
/// earlier [`Marks`]. A variable is rebound only where a presence already tied
/// to another variable is settled.
pub type Bindings<T> = Table<Rc<T>>;

/// A unification failure as data. The message is written after unifying has
/// gone on, by reading the substitutions as they stood at `mark`.
pub struct Raised {
    pub span: Span,
    pub mark: Marks,
    pub failure: UnifyFailure,
    /// Where a list element that held the clash was written, with the span the
    /// clash was raised at: the message points at the element and notes the
    /// use.
    pub element: Option<(Span, Span)>,
}

pub enum UnifyFailure {
    TooComplex,
    Cycle {
        var: TypeVar,
        ty: Ty,
    },
    RowCycle(RowKind),
    /// A number met a type that is not one. `found_is_number` says which side
    /// of the message the number is on.
    NotNumber {
        ty: Ty,
        found_is_number: bool,
    },
    Violation {
        violation: Violation,
        whole: Ty,
    },
    Arity {
        a: Ty,
        b: Ty,
    },
    Mismatch {
        a: Ty,
        b: Ty,
    },
    HiddenLabel {
        label: String,
        forced: Option<usize>,
    },
    Unexpected {
        kind: RowKind,
        label: String,
        rows: [Row; 2],
    },
    Missing {
        kind: RowKind,
        label: String,
        rows: [Row; 2],
    },
    Presence,
    MethodFlag {
        label: String,
    },
}

/// A spread onto a record whose field is not known to be there: when the
/// presence `pres` of the open entry settles present, the entry's own field
/// type `field` must equal the type `value` the spread wrote; when it settles
/// absent the equation is dropped (ADR 0033).
#[derive(Clone)]
pub struct Held {
    pub label: String,
    pub pres: TypeVar,
    pub field: Ty,
    pub value: Ty,
    pub rest: Row,
    pub span: Span,
    pub copied: Copied,
}

/// What a spread copies, for the message when it would change a field's type.
#[derive(Clone)]
pub enum Copied {
    Named(String),
    Anonymous,
    /// An open entry of a scheme's type, held again at a use of the scheme:
    /// the mismatch is the plain one.
    Instance,
}

/// How much of a type the assumed-equal set hashes. A pair is found again by
/// equality, so this only spreads the pairs over buckets.
pub const FINGERPRINT_DEPTH: usize = 8;

/// The hash [`Assumed`] files a pair of types under.
pub fn pair_hash(a: &Ty, b: &Ty) -> u64 {
    let mut hasher = FoldHasher::default();
    a.fingerprint(&mut hasher, FINGERPRINT_DEPTH);
    b.fingerprint(&mut hasher, FINGERPRINT_DEPTH);
    hasher.finish()
}

/// A type seen through the substitution: borrowed when nothing was bound, or
/// the shared type a variable is bound to.
/// A reading past this many nodes is counted as outside the class rather than walked on.
const READING_NODES: usize = 1 << 16;

#[derive(Default)]
struct Reading {
    vars: HashSet<TypeVar>,
    rows: HashSet<TypeVar>,
    nodes: usize,
    maybe: bool,
    rec: bool,
}

pub enum Head<'a> {
    Borrowed(&'a Ty),
    Shared(Rc<Ty>),
}

impl Deref for Head<'_> {
    type Target = Ty;
    fn deref(&self) -> &Ty {
        match self {
            Head::Borrowed(ty) => ty,
            Head::Shared(ty) => ty,
        }
    }
}

/// A budget ran out, and the error is reported.
pub struct Spent;

/// How [`Unifier::unify_row`] sees past the front of a row.
pub enum Peel<'r> {
    Done,
    Bound(Rc<Row>),
    Rest(&'r Row),
    /// A field known present, as a plain field, the rest left unresolved:
    /// resolving the whole row here would walk it with no budget.
    Present(Row),
}

/// Whether two types have different heads, so no substitution makes them
/// equal. A variable, a recursive type and a variant never clash by head.
pub fn heads_clash(a: &Ty, b: &Ty) -> bool {
    fn code(ty: &Ty) -> Option<u8> {
        match ty {
            Ty::Int => Some(0),
            Ty::Float => Some(1),
            Ty::Bool => Some(2),
            Ty::Unit => Some(3),
            Ty::Str => Some(4),
            Ty::Func(..) => Some(5),
            Ty::Record(_) => Some(6),
            Ty::Foreign(_) => Some(7),
            Ty::Var(_) | Ty::Variant(_) | Ty::Rec(..) => None,
        }
    }
    if let (Ty::Foreign(x), Ty::Foreign(y)) = (a, b) {
        return x != y;
    }
    matches!((code(a), code(b)), (Some(x), Some(y)) if x != y)
}

/// `row`'s first field when it is `label`: whether it is there (a presence),
/// its type, its method flag, and the rest of the row.
pub fn front<'r>(row: &'r Row, label: &str) -> Option<(Ty, &'r Ty, &'r Ty, &'r Row)> {
    match row {
        Row::Extend {
            label: l,
            field,
            method,
            rest,
            ..
        } if l == label => Some((PRESENT, field, method, rest)),
        Row::Maybe {
            label: l,
            pres,
            field,
            method,
            rest,
        } if l == label => Some((Ty::Var(*pres), field, method, rest)),
        _ => None,
    }
}

/// Where `row`'s first field, if it is `label`, was written.
pub fn origin_at(row: &Row, label: &str) -> Option<Span> {
    match row {
        Row::Extend { label: l, at, .. } if l == label => at.0,
        _ => None,
    }
}

/// Measures a type with its variables followed through the substitution, as
/// the terms it has and the levels it nests, giving up past a [`Budget`]. A
/// large type a variable stands for is measured once however often it is
/// mentioned, since the substitution does not change during the walk, so a
/// record whose receiver appears at every method costs its size as a graph,
/// not as the tree it unfolds to.
pub struct Extent<'a> {
    inf: &'a Unifier,
    budget: &'a Budget,
    sizes: Sizes,
}

/// What an [`Extent`] has measured: the large types variables and `Rec` bodies
/// stand for. It is valid only while the substitution does not change.
#[derive(Default)]
pub struct Sizes {
    vars: IdMap<TypeVar, Size>,
    row_vars: IdMap<TypeVar, Size>,
    bodies: IdMap<*const Ty, Size>,
}

/// A measured type: its terms and the levels below its head.
#[derive(Clone, Copy)]
pub struct Size {
    terms: usize,
    height: usize,
}

/// Types smaller than this are measured again at each mention: remembering
/// one costs more than walking it.
pub const WORTH_REMEMBERING: usize = 24;

impl Size {
    const LEAF: Size = Size {
        terms: 1,
        height: 0,
    };

    /// This type with `child` below it.
    fn over(&mut self, child: Size) {
        self.terms += child.terms;
        self.height = self.height.max(child.height + 1);
    }
}

impl<'a> Extent<'a> {
    fn new(inf: &'a Unifier, budget: &'a Budget, sizes: Sizes) -> Self {
        Extent { inf, budget, sizes }
    }

    fn within(&self, size: Size, depth: usize) -> Option<Size> {
        (size.terms <= self.budget.terms && depth + size.height <= self.budget.levels)
            .then_some(size)
    }

    fn ty(&mut self, ty: &Ty, depth: usize) -> Option<Size> {
        (depth <= self.budget.levels).then_some(())?;
        let mut size = Size::LEAF;
        match ty {
            Ty::Var(v) => {
                if let Some(bound) = self.inf.subst.get(v) {
                    let below = match self.sizes.vars.get(v) {
                        Some(&known) => known,
                        None => {
                            let below = self.ty(bound, depth + 1)?;
                            if below.terms >= WORTH_REMEMBERING {
                                self.sizes.vars.insert(*v, below);
                            }
                            below
                        }
                    };
                    size.over(below);
                }
            }
            Ty::Func(args, ret) => {
                for part in args.iter().chain(std::iter::once(&**ret)) {
                    size.over(self.ty(part, depth + 1)?);
                }
            }
            Ty::Record(row) | Ty::Variant(row) => size.over(self.row(row, depth + 1)?),
            Ty::Rec(_, body) => {
                let key = Arc::as_ptr(body);
                let below = match self.sizes.bodies.get(&key) {
                    Some(&known) => known,
                    None => {
                        let below = self.ty(body, depth + 1)?;
                        if below.terms >= WORTH_REMEMBERING {
                            self.sizes.bodies.insert(key, below);
                        }
                        below
                    }
                };
                size.over(below);
            }
            Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_) => {}
        }
        self.within(size, depth)
    }

    fn row(&mut self, row: &Row, depth: usize) -> Option<Size> {
        (depth <= self.budget.levels).then_some(())?;
        let mut size = Size::LEAF;
        match row {
            Row::Var(v) => {
                if let Some(bound) = self.inf.row_subst.get(v) {
                    let below = match self.sizes.row_vars.get(v) {
                        Some(&known) => known,
                        None => {
                            let below = self.row(bound, depth + 1)?;
                            if below.terms >= WORTH_REMEMBERING {
                                self.sizes.row_vars.insert(*v, below);
                            }
                            below
                        }
                    };
                    size.over(below);
                }
            }
            Row::Extend { field, rest, .. } => {
                size.over(self.ty(field, depth + 1)?);
                size.over(self.row(rest, depth + 1)?);
            }
            Row::Maybe {
                pres, field, rest, ..
            } => {
                // An absent entry is no part of the type, and the loop cut leaves its
                // field pointing back at the row it was cut from.
                if self.inf.resolve(&Ty::Var(*pres)) != ABSENT {
                    size.over(self.ty(field, depth + 1)?);
                }
                size.over(self.row(rest, depth + 1)?);
            }
            Row::Empty => {}
        }
        self.within(size, depth)
    }
}

/// Which table of constraints a variable's lives in.
#[derive(Clone, Copy)]
pub enum KindMap {
    Ty,
    Row,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RowKind {
    Record,
    Variant,
}

/// What a cycle-closing substitution replaces: a type variable, or every
/// record or variant type whose row is exactly this one (a row variable,
/// possibly behind a prefix of labels).
#[derive(Clone, PartialEq, Eq)]
pub enum Hole {
    Ty(TypeVar),
    Mention(RowKind, Row),
}

impl RowKind {
    pub fn noun(self) -> &'static str {
        match self {
            RowKind::Record => "record",
            RowKind::Variant => "variant",
        }
    }

    pub fn wrap(self, row: Row) -> Ty {
        match self {
            RowKind::Record => Ty::Record(row),
            RowKind::Variant => Ty::Variant(row),
        }
    }
}

/// Where a mention sits, as the cycle through it would see it. A cycle is
/// guarded when it passes through a variant payload, or through both a record
/// field and a function type (parameter or result).
#[derive(Clone, Copy, Default)]
pub struct Guard {
    tag: bool,
    field: bool,
    func: bool,
}

impl Guard {
    fn tag(self) -> Self {
        Self { tag: true, ..self }
    }
    fn field(self) -> Self {
        Self {
            field: true,
            ..self
        }
    }
    fn func(self) -> Self {
        Self { func: true, ..self }
    }
    fn guarded(self) -> bool {
        self.tag || (self.field && self.func)
    }
}

/// `row`, which sits under the recursive types `bound` (outermost first), with
/// each of their binders replaced by the type it names. A mention under a
/// binder carries that binder in its prefix; unfolding makes it comparable to
/// the same mention outside.
pub fn unfolded(row: &Row, kind: RowKind, bound: &[&Ty]) -> Row {
    if bound.is_empty() {
        return row.clone();
    }
    let closed = bound.iter().rev().fold(kind.wrap(row.clone()), |ty, rec| {
        let Ty::Rec(binder, _) = rec else { return ty };
        ty.substitute(*binder, rec)
    });
    match closed {
        Ty::Record(row) | Ty::Variant(row) => row,
        _ => unreachable!("substitution keeps the constructor"),
    }
}

/// Whether `ty` is the mention `hole` names, up to unfolding the enclosing
/// recursive types `bound`.
pub fn is_mention(ty: &Ty, hole: &Hole, bound: &[&Ty]) -> bool {
    match (hole, ty) {
        (Hole::Mention(kind @ RowKind::Record, m), Ty::Record(row))
        | (Hole::Mention(kind @ RowKind::Variant, m), Ty::Variant(row)) => {
            row_shape(row) == row_shape(m) && unfolded(row, *kind, bound) == *m
        }
        _ => false,
    }
}

/// Replace the mentions of `hole` in `ty` with `with`, but only the guarded
/// ones (see [`Guard`]); `at` says where `ty` already sits and `bound` which
/// recursive types enclose it. A mention left behind is a cycle that is not
/// guarded.
pub fn plug<'a>(ty: &'a Ty, hole: &Hole, with: &Ty, at: Guard, bound: &mut Vec<&'a Ty>) -> Ty {
    if at.guarded()
        && (matches!(ty, Ty::Var(v) if *hole == Hole::Ty(*v)) || is_mention(ty, hole, bound))
    {
        return with.clone();
    }
    match ty {
        Ty::Func(args, ret) => Ty::Func(
            args.iter()
                .map(|a| plug(a, hole, with, at.func(), bound))
                .collect(),
            Arc::new(plug(ret, hole, with, at.func(), bound)),
        ),
        Ty::Record(row) => Ty::Record(plug_row(row, hole, with, at.field(), bound)),
        Ty::Variant(row) => Ty::Variant(plug_row(row, hole, with, at.tag(), bound)),
        Ty::Rec(binder, body) => {
            bound.push(ty);
            let body = plug(body, hole, with, at, bound);
            bound.pop();
            Ty::Rec(*binder, Arc::new(body))
        }
        other => other.clone(),
    }
}

/// [`plug`] over the fields of a row, which already sit at `at`.
pub fn plug_row<'a>(
    row: &'a Row,
    hole: &Hole,
    with: &Ty,
    at: Guard,
    bound: &mut Vec<&'a Ty>,
) -> Row {
    match row {
        Row::Extend {
            label,
            field,
            method,
            at: origin,
            rest,
        } => Row::Extend {
            label: label.clone(),
            field: Arc::new(plug(field, hole, with, at, bound)),
            method: method.clone(),
            at: *origin,
            rest: Arc::new(plug_row(rest, hole, with, at, bound)),
        },
        Row::Maybe {
            label,
            pres,
            field,
            method,
            rest,
        } => Row::Maybe {
            label: label.clone(),
            pres: *pres,
            field: Arc::new(plug(field, hole, with, at, bound)),
            method: method.clone(),
            rest: Arc::new(plug_row(rest, hole, with, at, bound)),
        },
        other => other.clone(),
    }
}

/// The row, unfolded (see [`unfolded`]), of the first `kind` type at a guarded
/// position whose row ends in the row variable `x`.
pub fn find_mention<'a>(
    row: &'a Row,
    x: TypeVar,
    kind: RowKind,
    at: Guard,
    bound: &mut Vec<&'a Ty>,
) -> Option<Row> {
    let (Row::Extend { field, rest, .. } | Row::Maybe { field, rest, .. }) = row else {
        return None;
    };
    find_mention_in(field, x, kind, at, bound).or_else(|| find_mention(rest, x, kind, at, bound))
}

pub fn find_mention_in<'a>(
    ty: &'a Ty,
    x: TypeVar,
    kind: RowKind,
    at: Guard,
    bound: &mut Vec<&'a Ty>,
) -> Option<Row> {
    match ty {
        Ty::Func(args, ret) => args
            .iter()
            .find_map(|t| find_mention_in(t, x, kind, at.func(), bound))
            .or_else(|| find_mention_in(ret, x, kind, at.func(), bound)),
        Ty::Record(row) | Ty::Variant(row) => {
            let is_variant = matches!(ty, Ty::Variant(_));
            if at.guarded()
                && is_variant == (kind == RowKind::Variant)
                && row_shape(row).1 == Some(x)
            {
                return Some(unfolded(row, kind, bound));
            }
            let inner = if is_variant { at.tag() } else { at.field() };
            find_mention(row, x, kind, inner, bound)
        }
        Ty::Rec(_, body) => {
            bound.push(ty);
            let found = find_mention_in(body, x, kind, at, bound);
            bound.pop();
            found
        }
        _ => None,
    }
}

/// `row` with its tail replaced by `tail`.
pub fn replace_tail(row: &Row, tail: Row) -> Row {
    match row {
        Row::Extend {
            label,
            field,
            method,
            at,
            rest,
        } => Row::Extend {
            label: label.clone(),
            field: field.clone(),
            method: method.clone(),
            at: *at,
            rest: Arc::new(replace_tail(rest, tail)),
        },
        Row::Maybe {
            label,
            pres,
            field,
            method,
            rest,
        } => Row::Maybe {
            label: label.clone(),
            pres: *pres,
            field: field.clone(),
            method: method.clone(),
            rest: Arc::new(replace_tail(rest, tail)),
        },
        _ => tail,
    }
}

pub fn occurs(var: TypeVar, ty: &Ty) -> bool {
    match ty {
        Ty::Var(v) => *v == var,
        Ty::Func(args, ret) => args.iter().any(|a| occurs(var, a)) || occurs(var, ret),
        Ty::Record(row) | Ty::Variant(row) => occurs_row(var, row),
        Ty::Rec(_, body) => occurs(var, body),
        _ => false,
    }
}

pub fn occurs_row(var: TypeVar, row: &Row) -> bool {
    match row {
        Row::Empty => false,
        Row::Var(v) => *v == var,
        Row::Extend { field, rest, .. } | Row::Maybe { field, rest, .. } => {
            occurs(var, field) || occurs_row(var, rest)
        }
    }
}

/// The labels of a resolved row, and its tail variable if the row is open.
pub fn row_shape(row: &Row) -> (Vec<String>, Option<TypeVar>) {
    let mut labels = Vec::new();
    let mut cursor = row;
    loop {
        match cursor {
            Row::Extend { label, rest, .. } | Row::Maybe { label, rest, .. } => {
                labels.push(label.clone());
                cursor = rest;
            }
            Row::Var(v) => return (labels, Some(*v)),
            Row::Empty => return (labels, None),
        }
    }
}

/// A field taken as absent because its type can never meet a constraint (a
/// function in a record that is compared), or because the two sides' field
/// types never unify, with what the checker needs to say why when a later use
/// needs the field. The types are already read through the substitution as it
/// stood then.
pub struct ForcedAbsent {
    pub label: String,
    pub span: Span,
    pub why: Forced,
}

pub enum Forced {
    /// Two entries of the label whose field types have different heads.
    Clash { a: Ty, b: Ty },
    /// The field would hold the record it sits in.
    Cycle,
    /// A constraint on the record: the error it would have raised had the
    /// field been present.
    Violation {
        violation: Violation,
        whole: Ty,
        op: Option<&'static str>,
    },
}

/// The substitutions, constraint tables and bookkeeping of one inference run,
/// and the unifier that works on them.
#[derive(Default)]
pub struct Unifier {
    pub store: Store,
    resolved: RefCell<Resolved>,
    /// The `Rec` binders [`Unifier::resolve`] is inside, whose variables the
    /// substitution must not touch.
    shadowed: RefCell<Vec<TypeVar>>,
    /// Sizes measured while finishing, kept across types for the same reason:
    /// a large `μ` mentioned by many nodes is measured once.
    finished_sizes: RefCell<Sizes>,
    /// Pairs of types [`Unifier::unify_ty`] is already unifying or has unified,
    /// within one top-level [`Unifier::unify`].
    assumed: Assumed<Ty>,
    /// Knots tied within the current top-level unify; see
    /// [`crate::budget::MAX_KNOTS_PER_UNIFY`].
    knots: Knots,
    /// Whether the current top-level unify already reported a spent budget.
    too_complex: bool,
    /// Failures raised and not yet written as errors.
    pub raised: Vec<Raised>,
    /// How many of `raised` an enclosing list element has already seen.
    settled: usize,
    /// The operator and place of the constraint being applied, so a field it
    /// decides is absent can say why when a later use needs it.
    pub sort_site: Option<(Span, Option<&'static str>)>,
    /// Fields decided absent for a reason a later use can quote.
    pub forced_absent: Vec<ForcedAbsent>,
    /// The equations spreads onto open entries hold until the entry's presence
    /// settles.
    pub held: Vec<Held>,
    /// The span of the expression being inferred, which a variable created now
    /// takes as its origin.
    pub cursor: Option<Span>,
    /// Where each variable was created, for the label a failed call carries.
    /// Instantiating a scheme copies its variables' origins, so a type that
    /// came from a helper still points into the helper.
    pub origins: IdMap<TypeVar, Span>,
    /// The variables [`Unifier::unify`] bound to a type, for a caller that
    /// indexes variables by what mentions them.
    pub bound: Vec<TypeVar>,
    /// The variables some environment scheme quantifies, each with how many schemes do.
    /// [`Unifier::bind_var`] binds one of them only the ways `envtrack::owed` allows.
    quantified: BTreeMap<TypeVar, usize>,
}

impl Deref for Unifier {
    type Target = Store;

    fn deref(&self) -> &Store {
        &self.store
    }
}

impl Unifier {
    /// Notes that an environment scheme quantifies `vars`.
    pub fn quantify(&mut self, vars: &[TypeVar]) {
        for &v in vars {
            *self.quantified.entry(v).or_default() += 1;
        }
    }

    /// Notes that an environment scheme that quantified `vars` is gone.
    pub fn unquantify(&mut self, vars: &[TypeVar]) {
        for v in vars {
            if let Some(n) = self.quantified.get_mut(v) {
                *n -= 1;
                if *n == 0 {
                    self.quantified.remove(v);
                }
            }
        }
    }

    /// Binds `var` to `ty`. A constant a presence is decided to goes through the verified
    /// `envtrack::decide_present` and `decide_absent`. A variable a scheme quantifies is bound
    /// only to such a constant, or to another quantified variable that is still unbound
    /// (`envtrack::settle_present`); anything else is a bug in the checker, not in the program,
    /// as in `Store::bind_ty`'s acyclicity check.
    pub fn bind_var(&mut self, var: TypeVar, ty: Ty) {
        self.check_binding(&self.store, var, &ty);
        match ty {
            Ty::Unit => envtrack::decide_present(&mut self.store, var),
            Ty::Bool => envtrack::decide_absent(&mut self.store, var),
            Ty::Var(r) if self.quantified.contains_key(&var) => envtrack::settle_present(
                &mut self.store,
                var,
                r,
                Ghost::assume_new(),
                Ghost::assume_new(),
            ),
            ty => self.store.bind_ty(var, Rc::new(ty)),
        }
    }

    /// Stops when `var` is quantified: no row variable a scheme quantifies is ever bound.
    fn check_row_binding(&self, var: TypeVar) {
        assert!(
            !self.quantified.contains_key(&var),
            "a quantified row variable is bound"
        );
    }

    /// Stops when `var` is quantified and `ty` is neither a presence constant nor another
    /// quantified variable `store` leaves unbound. The verified plain unifier calls this for each
    /// bind it makes, through [`Outside::binding`].
    fn check_binding(&self, store: &Store, var: TypeVar, ty: &Ty) {
        if !self.quantified.contains_key(&var) {
            return;
        }
        let allowed = match ty {
            Ty::Unit | Ty::Bool => true,
            Ty::Var(r) => self.quantified.contains_key(r) && store.bound_ty(r).is_none(),
            _ => false,
        };
        assert!(allowed, "a quantified variable is bound to `{ty:?}`");
    }

    /// Unify `a` with `b`, raising each failure at `span`. The caller writes
    /// the failures it finds in [`Unifier::raised`].
    pub fn unify(&mut self, a: &Ty, b: &Ty, span: Span) {
        if stats::classing_calls() {
            stats::call_classed(self.call_class(a, b));
        }
        self.unify_ty(a, b, span);
        self.assumed.clear();
        self.knots.reset();
        self.too_complex = false;
    }

    /// Hand over the failures raised so far, in the order raised.
    pub fn take_raised(&mut self) -> Vec<Raised> {
        self.settled = 0;
        std::mem::take(&mut self.raised)
    }

    /// Read the substitutions and constraint tables as they stood at `marks`.
    pub fn view(&mut self, marks: Marks) {
        self.store.view(marks);
    }

    /// Read the tables as they stand now, after a [`Unifier::view`].
    pub fn view_now(&mut self) {
        self.view(Marks {
            tys: Trail::MAX,
            rows: Trail::MAX,
            kinds: Trail::MAX,
            row_kinds: Trail::MAX,
        });
    }

    /// Ids stop at `TypeVar::MAX`, where `ids_spent` is raised once and every
    /// later variable aliases it; the caller reports that before codegen could
    /// see an unsound type.
    pub fn fresh_id(&mut self) -> TypeVar {
        let v = self.store.take_id();
        self.note_origin(v);
        v
    }

    /// Records the span being inferred as the origin of the variable `v` just taken.
    pub fn note_origin(&mut self, v: TypeVar) {
        if let Some(span) = self.cursor
            && !span.in_prelude()
        {
            self.origins.insert(v, span);
        }
    }

    /// Records where the three ids `first..first + 3`, taken to grow the row variable `grown`,
    /// came from, as [`Self::fresh_id`] and [`Self::surface`] do.
    fn note_surfaced(&mut self, grown: TypeVar, first: TypeVar) {
        if let Some(span) = self.cursor
            && !span.in_prelude()
        {
            for id in first..first + 3 {
                self.origins.insert(id, span);
            }
        }
        if let Some(origin) = self.origins.get(&grown).copied() {
            self.origins.insert(first + 1, origin);
        }
    }

    pub fn fresh(&mut self) -> Ty {
        Ty::Var(self.fresh_id())
    }

    pub fn fresh_row(&mut self) -> Row {
        Row::Var(self.fresh_id())
    }

    /// `bound`, the type `var` is bound to, resolved. A variable's resolution
    /// is kept until the next binding, and its parts are shared by every type
    /// that mentions the variable, so a receiver mentioned at each method is
    /// built once.
    fn resolve_bound(&self, var: TypeVar, bound: &Ty) -> Ty {
        self.refresh_resolved();
        if let Some(hit) = self.resolved.borrow().vars.get(&var) {
            return hit.clone();
        }
        let resolved = self.unshadowed(|| self.resolve(bound));
        self.resolved
            .borrow_mut()
            .vars
            .insert(var, resolved.clone());
        resolved
    }

    /// Run `f` with no `Rec` binder shadowing: a binding's own type is
    /// resolved the same wherever the variable is mentioned.
    fn unshadowed<T>(&self, f: impl FnOnce() -> T) -> T {
        let outer = std::mem::take(&mut *self.shadowed.borrow_mut());
        let out = f();
        *self.shadowed.borrow_mut() = outer;
        out
    }

    fn resolve_row_bound(&self, var: TypeVar, bound: &Row) -> Row {
        self.refresh_resolved();
        if let Some(hit) = self.resolved.borrow().rows.get(&var) {
            return hit.clone();
        }
        let resolved = self.unshadowed(|| self.resolve_row(bound));
        self.resolved
            .borrow_mut()
            .rows
            .insert(var, resolved.clone());
        resolved
    }

    /// Forget resolutions the substitution has since changed.
    fn refresh_resolved(&self) {
        let epoch = self.subst.epoch() + self.row_subst.epoch();
        let mut resolved = self.resolved.borrow_mut();
        if resolved.epoch != epoch {
            resolved.epoch = epoch;
            resolved.vars.clear();
            resolved.rows.clear();
        }
    }

    /// [`Self::resolve`], keeping `ty` itself when nothing in it changes.
    fn shared(&self, ty: &Arc<Ty>) -> Arc<Ty> {
        match self.resolved_ty(ty) {
            Some(resolved) => Arc::new(resolved),
            None => Arc::clone(ty),
        }
    }

    fn shared_row(&self, row: &Arc<Row>) -> Arc<Row> {
        match self.resolved_row(row) {
            Some(resolved) => Arc::new(resolved),
            None => Arc::clone(row),
        }
    }

    fn shared_spine(&self, row: &Arc<Row>) -> Arc<Row> {
        let resolved = self.resolve_spine(row);
        if resolved == **row {
            Arc::clone(row)
        } else {
            Arc::new(resolved)
        }
    }

    /// Follow the substitution to the type's current best-known form.
    pub fn resolve(&self, ty: &Ty) -> Ty {
        self.resolved_ty(ty).unwrap_or_else(|| ty.clone())
    }

    /// `ty` followed through the substitution, or `None` when nothing in it
    /// changes, so an unchanged part is shared instead of rebuilt and compared.
    fn resolved_ty(&self, ty: &Ty) -> Option<Ty> {
        match ty {
            Ty::Var(v) if self.shadowed.borrow().contains(v) => None,
            Ty::Var(v) => self.subst.get(v).map(|bound| self.resolve_bound(*v, bound)),
            Ty::Func(args, ret) => {
                let new_args: Vec<Option<Ty>> = args.iter().map(|a| self.resolved_ty(a)).collect();
                let new_ret = self.resolved_ty(ret);
                if new_ret.is_none() && new_args.iter().all(Option::is_none) {
                    return None;
                }
                let args = args
                    .iter()
                    .zip(new_args)
                    .map(|(old, new)| new.unwrap_or_else(|| old.clone()))
                    .collect();
                let ret = new_ret.map_or_else(|| Arc::clone(ret), Arc::new);
                Some(Ty::Func(args, ret))
            }
            Ty::Record(row) => self.resolved_row(row).map(Ty::Record),
            Ty::Variant(row) => self.resolved_row(row).map(Ty::Variant),
            Ty::Rec(binder, body) => {
                self.shadowed.borrow_mut().push(*binder);
                let body = self.resolved_ty(body);
                self.shadowed.borrow_mut().pop();
                body.map(|body| Ty::Rec(*binder, Arc::new(body)))
            }
            _ => None,
        }
    }

    /// The record a receiver variable stands for while its literal is being
    /// inferred.
    pub fn self_def(&self, ty: &Ty) -> Option<&Ty> {
        match ty {
            Ty::Var(v) => self.self_defs.get(v).map(|def| &**def),
            _ => None,
        }
    }

    /// `ty` with each receiver variable in it replaced by the recursive type
    /// it stands for, for output a person reads.
    pub fn open_selves(&self, ty: Ty) -> Ty {
        if self.self_defs.is_empty() {
            return ty;
        }
        self.open_selves_except(ty, &mut Vec::new())
    }

    fn open_selves_except(&self, ty: Ty, opened: &mut Vec<TypeVar>) -> Ty {
        let mut vars = BTreeSet::new();
        ty.free_vars(&mut vars);
        vars.into_iter().fold(ty, |ty, var| {
            let Some(def) = self.self_defs.get(&var).filter(|_| !opened.contains(&var)) else {
                return ty;
            };
            opened.push(var);
            let body = self.open_selves_except(self.resolve(def), opened);
            opened.pop();
            ty.substitute(var, &Ty::Rec(var, Arc::new(body)))
        })
    }

    pub fn is_scalar(&self, var: TypeVar) -> bool {
        self.kinds.get(&var).is_some_and(|kinds| kinds.is_scalar())
    }

    /// The resolved type in its final shape: every variable substituted, and
    /// recursive types folded back to their `μ` form.
    pub fn finish(&self, ty: &Ty) -> Ty {
        self.open_selves(self.resolve(ty)).into_folded()
    }

    /// [`Self::finish`] for a message: a literal whose type is still open
    /// reads as `Number`, not as a bare variable.
    pub fn shown(&self, ty: &Ty) -> Ty {
        self.shown_where(ty, |var| self.is_scalar(var))
    }

    pub fn shown_where(&self, ty: &Ty, is_number: impl Fn(TypeVar) -> bool) -> Ty {
        let resolved = self.finish(ty);
        let mut vars = BTreeSet::new();
        resolved.free_vars(&mut vars);
        vars.into_iter()
            .filter(|var| is_number(*var))
            .fold(resolved, |ty, var| ty.substitute(var, &Ty::Int))
    }

    /// [`Self::resolve_row`] down the row's own links only: the labels, the
    /// presence of each and the tail are settled, and field types are left as
    /// they are, for code that finds a label or unifies one field at a time and
    /// resolves a field when it reaches it.
    pub fn resolve_spine(&self, row: &Row) -> Row {
        match row {
            Row::Var(v) => match self.row_subst.get(v) {
                Some(r) => self.resolve_spine(r),
                None => Row::Var(*v),
            },
            Row::Extend {
                label,
                field,
                method,
                at,
                rest,
            } => Row::Extend {
                label: label.clone(),
                field: field.clone(),
                method: self.shared(method),
                at: *at,
                rest: self.shared_spine(rest),
            },
            Row::Maybe {
                label,
                pres,
                field,
                method,
                rest,
            } => match self.resolve(&Ty::Var(*pres)) {
                present if present == PRESENT => Row::Extend {
                    at: Default::default(),
                    label: label.clone(),
                    field: field.clone(),
                    method: self.shared(method),
                    rest: self.shared_spine(rest),
                },
                absent if absent == ABSENT => self.resolve_spine(rest),
                Ty::Var(pres) => Row::Maybe {
                    label: label.clone(),
                    pres,
                    field: field.clone(),
                    method: self.shared(method),
                    rest: self.shared_spine(rest),
                },
                _ => unreachable!("a presence variable is bound to a presence or a variable"),
            },
            Row::Empty => Row::Empty,
        }
    }

    pub fn resolve_row(&self, row: &Row) -> Row {
        self.resolved_row(row).unwrap_or_else(|| row.clone())
    }

    /// [`Self::resolved_ty`] for a row.
    fn resolved_row(&self, row: &Row) -> Option<Row> {
        match row {
            Row::Var(v) => self
                .row_subst
                .get(v)
                .map(|bound| self.resolve_row_bound(*v, bound)),
            Row::Extend {
                label,
                field,
                method,
                at,
                rest,
            } => {
                let (new_field, new_method, new_rest) = (
                    self.resolved_ty(field),
                    self.resolved_ty(method),
                    self.resolved_row(rest),
                );
                if new_field.is_none() && new_method.is_none() && new_rest.is_none() {
                    return None;
                }
                Some(Row::Extend {
                    label: label.clone(),
                    field: new_field.map_or_else(|| Arc::clone(field), Arc::new),
                    method: new_method.map_or_else(|| Arc::clone(method), Arc::new),
                    at: *at,
                    rest: new_rest.map_or_else(|| Arc::clone(rest), Arc::new),
                })
            }
            Row::Maybe {
                label,
                pres,
                field,
                method,
                rest,
            } => match self.resolve(&Ty::Var(*pres)) {
                present if present == PRESENT => Some(Row::Extend {
                    at: Default::default(),
                    label: label.clone(),
                    field: self.shared(field),
                    method: self.shared(method),
                    rest: self.shared_row(rest),
                }),
                absent if absent == ABSENT => Some(self.resolve_row(rest)),
                Ty::Var(resolved) => {
                    let (new_field, new_method, new_rest) = (
                        self.resolved_ty(field),
                        self.resolved_ty(method),
                        self.resolved_row(rest),
                    );
                    if resolved == *pres
                        && new_field.is_none()
                        && new_method.is_none()
                        && new_rest.is_none()
                    {
                        return None;
                    }
                    Some(Row::Maybe {
                        label: label.clone(),
                        pres: resolved,
                        field: new_field.map_or_else(|| Arc::clone(field), Arc::new),
                        method: new_method.map_or_else(|| Arc::clone(method), Arc::new),
                        rest: new_rest.map_or_else(|| Arc::clone(rest), Arc::new),
                    })
                }
                _ => unreachable!("a presence variable is bound to a presence or a variable"),
            },
            Row::Empty => None,
        }
    }

    /// Unify `a` with `b`. The plain fragment (variables, constructors and functions) is
    /// unified by [`plain::unify_plain`], which Verus proves sound; the rest of this
    /// function is called for any pair that leaves it.
    fn unify_ty(&mut self, a: &Ty, b: &Ty, span: Span) {
        let mut store = std::mem::take(&mut self.store);
        let mut rest = Rest {
            unifier: self,
            span,
        };
        plain::unify_plain(&mut store, &mut rest, a, b, PLAIN_FUEL);
        self.store = store;
    }

    /// Where a call stands against `plain::mg_arm`, the class `unify_plain`'s most-general claim
    /// covers: a variable against a type that is neither it nor a record, or two inputs whose
    /// readings hold no entry of uncertain presence and no recursive type.
    fn call_class(&self, a: &Ty, b: &Ty) -> stats::CallClass {
        let (ha, hb) = (self.head(a), self.head(b));
        let binds =
            |x: &Ty, t: &Ty| matches!(x, Ty::Var(_)) && x != t && !matches!(t, Ty::Record(_));
        if binds(&ha, &hb) || binds(&hb, &ha) {
            return stats::CallClass::Covered;
        }
        let mut seen = Reading::default();
        self.read_ty(a, &mut seen);
        self.read_ty(b, &mut seen);
        if seen.maybe {
            stats::CallClass::Maybe
        } else if seen.nodes > READING_NODES {
            stats::CallClass::Large
        } else if seen.rec {
            stats::CallClass::Rec
        } else {
            stats::CallClass::Covered
        }
    }

    fn read_ty(&self, ty: &Ty, seen: &mut Reading) {
        seen.nodes += 1;
        if seen.maybe || seen.nodes > READING_NODES {
            return;
        }
        match ty {
            Ty::Var(v) => {
                if seen.vars.insert(*v)
                    && let Some(bound) = self.subst.get(v).cloned()
                {
                    self.read_ty(&bound, seen);
                }
            }
            Ty::Func(args, ret) => {
                args.iter().for_each(|arg| self.read_ty(arg, seen));
                self.read_ty(ret, seen);
            }
            Ty::Record(row) | Ty::Variant(row) => self.read_row(row, seen),
            Ty::Rec(..) => seen.rec = true,
            _ => {}
        }
    }

    fn read_row(&self, row: &Row, seen: &mut Reading) {
        seen.nodes += 1;
        match row {
            Row::Var(v) => {
                if seen.rows.insert(*v)
                    && let Some(bound) = self.row_subst.get(v).cloned()
                {
                    self.read_row(&bound, seen);
                }
            }
            Row::Extend {
                field,
                method,
                rest,
                ..
            } => {
                self.read_ty(field, seen);
                self.read_ty(method, seen);
                self.read_row(rest, seen);
            }
            Row::Maybe { .. } => seen.maybe = true,
            Row::Empty => {}
        }
    }

    /// Why [`plain::unify_plain`] gave the pair up, for [`stats`].
    fn escape_reason_ty(&self, a: &Ty, b: &Ty) -> stats::Escape {
        let (ha, hb) = (self.head(a), self.head(b));
        let heads = [&*ha, &*hb];
        if heads.iter().any(|t| self.self_def(t).is_some()) {
            stats::Escape::Receivers
        } else if heads.iter().any(|t| matches!(t, Ty::Rec(..))) {
            stats::Escape::Rec
        } else if heads.iter().any(|t| matches!(t, Ty::Variant(..))) {
            stats::Escape::Variant
        } else if heads
            .iter()
            .any(|t| matches!(t, Ty::Var(v) if !self.is_unkinded(v)))
        {
            stats::Escape::TyVarKinds
        } else if heads.iter().any(|t| matches!(t, Ty::Var(_))) {
            stats::Escape::TyVarOccurs
        } else {
            stats::Escape::FuelOrLost
        }
    }

    /// Why [`plain::unify_plain`] gave the row pair up, for [`stats`].
    fn escape_reason(&self, a: &Row, b: &Row) -> stats::Escape {
        let (a, b) = (self.resolve_spine(a), self.resolve_spine(b));
        match (&a, &b) {
            (Row::Var(v), other) | (other, Row::Var(v)) => {
                if self.row_kinds.contains_key(v) || self.lacks.contains_key(v) {
                    stats::Escape::VarConstrained
                } else if !matches!(other, Row::Var(_) | Row::Empty) {
                    stats::Escape::Presence
                } else {
                    stats::Escape::VarOccurs
                }
            }
            (Row::Maybe { .. }, _) | (_, Row::Maybe { .. }) => stats::Escape::Presence,
            (Row::Extend { label: l1, .. }, Row::Extend { label: l2, .. }) if l1 != l2 => {
                stats::Escape::LabelsDiffer
            }
            (Row::Extend { .. }, Row::Extend { .. }) => stats::Escape::MethodFlags,
            (Row::Empty, Row::Extend { .. }) | (Row::Extend { .. }, Row::Empty) => {
                stats::Escape::ClosedAgainstEntry
            }
            _ => stats::Escape::Other,
        }
    }

    fn meet_at_float(&self, x: TypeVar, y: TypeVar) -> bool {
        let receiver = |v: TypeVar| self.self_def(&Ty::Var(v)).is_some();
        !receiver(x)
            && !receiver(y)
            && self
                .store
                .kinds_of(&x)
                .is_some_and(|k| k.meet_at_float(self.store.kinds_of(&y)))
    }

    pub(crate) fn unify_node(&mut self, a: &Ty, b: &Ty, span: Span) {
        let (a_held, b_held) = (self.head(a), self.head(b));
        let (mut a, mut b): (&Ty, &Ty) = (&a_held, &b_held);
        if self.unify_selves(a, b, span) {
            return;
        }
        // Between two variables the newer is bound to the older, so a variable
        // unified once per statement stays one link from its root.
        if self.self_def(a).is_some()
            || matches!((a, b), (Ty::Var(x), Ty::Var(y)) if x < y && self.self_def(b).is_none())
        {
            std::mem::swap(&mut a, &mut b);
        }
        match (a, b) {
            (Ty::Var(x), Ty::Var(y)) if x == y => {}
            (Ty::Var(x), Ty::Var(y)) if self.meet_at_float(*x, *y) => {
                let quot_first = self.store.kinds_of(x).is_some_and(|k| k.is_quot());
                let (q, l) = if quot_first { (*x, *y) } else { (*y, *x) };
                self.unify_node(&Ty::Var(q), &Ty::Float, span);
                self.unify_node(&Ty::Var(l), &Ty::Float, span);
            }
            (Ty::Var(x), t) | (t, Ty::Var(x)) => {
                if !self.within_unfold_budget(t) {
                    self.report_too_complex(span);
                    return;
                }
                let bound = if !self.occurs_deep(*x, t) {
                    t.clone()
                } else if let Some(rec) = self.tie_ty_knot(*x, &self.resolve(t)) {
                    if !self.within_unfold_budget(&rec) {
                        self.report_too_complex(span);
                        return;
                    }
                    rec
                } else {
                    let failure = UnifyFailure::Cycle {
                        var: *x,
                        ty: t.clone(),
                    };
                    self.raise(span, failure);
                    return;
                };
                let bound = Rc::new(bound);
                let kinds = self.store.take_kinds(x);
                let verdict = kinds.map_or(Ok(()), |kinds| self.constrain(&bound, kinds));
                match (verdict, kinds) {
                    (Err(violation), Some(kinds))
                        if kinds.is_scalar() && violation.offender != Offender::Both =>
                    {
                        // The number stays a number, so one mismatch is not
                        // followed by others about the type it would have taken.
                        self.store.set_kinds(*x, kinds);
                        let failure = UnifyFailure::NotNumber {
                            ty: (*bound).clone(),
                            found_is_number: matches!(a, Ty::Var(v) if v == x),
                        };
                        self.raise(span, failure);
                    }
                    (verdict, _) => {
                        self.bind_var(*x, (*bound).clone());
                        self.bound.push(*x);
                        if let Err(violation) = verdict {
                            let failure = UnifyFailure::Violation {
                                violation,
                                whole: (*bound).clone(),
                            };
                            self.raise(span, failure);
                        }
                    }
                }
            }
            (Ty::Rec(..), _) | (_, Ty::Rec(..)) => {
                // Termination: unfolding a `Rec` re-exposes the same `Rec` at
                // every back-edge, so unifying two recursive types would
                // otherwise recurse forever. A pair already in `assumed` is
                // being unified further up (or already was), so it is taken as
                // equal and returns at once. The set only grows within one
                // top-level `unify`, and its pairs are drawn from the finitely
                // many distinct sub-terms of the two types and their
                // unfoldings (a regular tree has finitely many), so the
                // recursion depth is bounded.
                if a == b {
                    return;
                }
                if self.assumed.len() > MAX_UNFOLDINGS_PER_UNIFY {
                    self.report_too_complex(span);
                    return;
                }
                if self.assumed.insert(pair_hash(a, b), a, b) {
                    if !self.within_unfold_budget(a) || !self.within_unfold_budget(b) {
                        self.report_too_complex(span);
                        return;
                    }
                    let unfold = |ty: &Ty| matches!(ty, Ty::Rec(..)).then(|| ty.unfold_head());
                    let (a_open, b_open) = (unfold(a), unfold(b));
                    self.unify_ty(
                        a_open.as_ref().unwrap_or(a),
                        b_open.as_ref().unwrap_or(b),
                        span,
                    );
                }
            }
            (Ty::Int, Ty::Int)
            | (Ty::Float, Ty::Float)
            | (Ty::Str, Ty::Str)
            | (Ty::Bool, Ty::Bool)
            | (Ty::Unit, Ty::Unit) => {}
            (Ty::Foreign(x), Ty::Foreign(y)) if x == y => {}
            (Ty::Func(a_args, a_ret), Ty::Func(b_args, b_ret)) => {
                if a_args.len() != b_args.len() {
                    let failure = UnifyFailure::Arity {
                        a: a.clone(),
                        b: b.clone(),
                    };
                    self.raise(span, failure);
                    return;
                }
                for (x, y) in a_args.iter().zip(b_args) {
                    self.unify_ty(y, x, span);
                }
                self.unify_ty(a_ret, b_ret, span);
            }
            (Ty::Record(a_row), Ty::Record(b_row)) => {
                self.unify_row(a_row, b_row, span, RowKind::Record);
            }
            (Ty::Variant(a_row), Ty::Variant(b_row)) => {
                self.unify_row(a_row, b_row, span, RowKind::Variant);
            }
            _ => {
                let failure = UnifyFailure::Mismatch {
                    a: a.clone(),
                    b: b.clone(),
                };
                self.raise(span, failure);
            }
        }
    }

    fn report_too_complex(&mut self, span: Span) {
        if !self.too_complex {
            self.too_complex = true;
            self.raise(span, UnifyFailure::TooComplex);
        }
    }

    pub fn mark(&self) -> Marks {
        self.store.mark()
    }

    /// Record a unification failure as data. Unifying goes on past it, so its
    /// message is written later, from the substitutions as they stand at the
    /// mark taken here.
    fn raise(&mut self, span: Span, failure: UnifyFailure) {
        self.raised.push(Raised {
            span,
            mark: self.mark(),
            failure,
            element: None,
        });
    }

    /// Unify where a side is a receiver variable. It is never bound: against a
    /// plain variable the plain one is bound to it (left to the caller), and
    /// against any other type its record is unified instead. Whether the pair
    /// is settled here.
    fn unify_selves(&mut self, a: &Ty, b: &Ty, span: Span) -> bool {
        if self.self_defs.is_empty() {
            return false;
        }
        let shared_def = |ty: &Ty| match ty {
            Ty::Var(v) => self.self_defs.get(v).cloned(),
            _ => None,
        };
        let (a_def, b_def) = (shared_def(a), shared_def(b));
        match (a_def, b_def) {
            (None, None) => false,
            (Some(_), Some(_)) if a == b => true,
            (Some(def), None) if !matches!(b, Ty::Var(_)) => {
                self.unify_through(a, b, &def, b, span);
                true
            }
            (None, Some(def)) if !matches!(a, Ty::Var(_)) => {
                self.unify_through(a, b, a, &def, span);
                true
            }
            (Some(a_def), Some(b_def)) => {
                self.unify_through(a, b, &a_def, &b_def, span);
                true
            }
            _ => false,
        }
    }

    fn unify_through(&mut self, a: &Ty, b: &Ty, left: &Ty, right: &Ty, span: Span) {
        if self.assumed.len() > MAX_UNFOLDINGS_PER_UNIFY {
            self.report_too_complex(span);
        } else if self.assumed.insert(pair_hash(a, b), a, b) {
            self.unify_ty(left, right, span);
        }
    }

    /// Unify a field's types. A list element carries where it was written, so
    /// a clash inside it is reported there, with a note at the use.
    fn unify_element(&mut self, a: &Ty, b: &Ty, origin: Option<Span>, span: Span) {
        let first = self.settled;
        self.unify_ty(a, b, span);
        self.settled = self.raised.len();
        let Some(element) = origin.filter(|o| *o != span && !o.in_prelude()) else {
            return;
        };
        for raised in &mut self.raised[first..] {
            raised.element.get_or_insert((span, element));
        }
    }

    /// `x` would sit inside the row it is bound to. Decide absent every entry
    /// on a path from the row to `x` whose presence is undecided and whose rest
    /// lacks its label; returns whether any was.
    fn cut_row_cycle(&mut self, x: TypeVar, row: &Row, span: Span) -> bool {
        let mut cuts = Vec::new();
        self.row_cuts(x, &self.resolve_row(row), &mut cuts);
        let cut = !cuts.is_empty();
        for (pres, label) in cuts {
            self.forced_absent.push(ForcedAbsent {
                label,
                span,
                why: Forced::Cycle,
            });
            self.bind_var(pres, ABSENT);
        }
        cut
    }

    fn row_cuts(&self, x: TypeVar, row: &Row, out: &mut Vec<(TypeVar, String)>) {
        let mut row = row;
        loop {
            match row {
                Row::Empty | Row::Var(_) => return,
                Row::Extend { field, rest, .. } => {
                    self.ty_cuts(x, field, out);
                    row = rest;
                }
                Row::Maybe {
                    pres,
                    label,
                    field,
                    rest,
                    ..
                } => {
                    match self.resolve(&Ty::Var(*pres)) {
                        Ty::Var(root) => {
                            if self.occurs_deep(x, field) && self.row_lacks(rest, label) {
                                out.push((root, label.clone()));
                            }
                            self.ty_cuts(x, field, out);
                        }
                        settled if settled != ABSENT => self.ty_cuts(x, field, out),
                        _ => {}
                    }
                    row = rest;
                }
            }
        }
    }

    fn ty_cuts(&self, x: TypeVar, ty: &Ty, out: &mut Vec<(TypeVar, String)>) {
        match ty {
            Ty::Func(args, ret) => {
                for t in args.iter().chain([&**ret]) {
                    self.ty_cuts(x, t, out);
                }
            }
            Ty::Record(row) | Ty::Variant(row) => self.row_cuts(x, row, out),
            Ty::Rec(_, body) => self.ty_cuts(x, body, out),
            _ => {}
        }
    }

    pub fn unify_row(&mut self, a: &Row, b: &Row, span: Span, kind: RowKind) {
        match self.peel(a) {
            Peel::Done => {}
            Peel::Bound(row) => return self.unify_row(&row, b, span, kind),
            Peel::Rest(row) => return self.unify_row(row, b, span, kind),
            Peel::Present(row) => return self.unify_row(&row, b, span, kind),
        }
        match self.peel(b) {
            Peel::Done => {}
            Peel::Bound(row) => return self.unify_row(a, &row, span, kind),
            Peel::Rest(row) => return self.unify_row(a, row, span, kind),
            Peel::Present(row) => return self.unify_row(a, &row, span, kind),
        }
        match (a, b) {
            (Row::Empty, Row::Empty) => {}
            (Row::Var(x), Row::Var(y)) if x == y => {}
            (Row::Var(x), other) | (other, Row::Var(x)) => {
                let mut settled = None;
                if let Some(banned) = self.lacks.get(x).cloned() {
                    if let Some(label) = self.lack(other, &banned) {
                        let failure = UnifyFailure::HiddenLabel {
                            forced: self.forced_absent.iter().position(|f| f.label == label),
                            label,
                        };
                        self.raise(span, failure);
                    }
                    // `lack` made entries absent, so they are no part of the row bound.
                    if !matches!(other, Row::Var(_) | Row::Empty) {
                        settled = Some(self.resolve_spine(other));
                    }
                }
                if matches!(&settled, Some(Row::Var(y)) if y == x) {
                    return;
                }
                let other = settled.as_ref().unwrap_or(other);
                if self.spend_on_row(other, &Budget::for_unfolding()).is_none() {
                    self.report_too_complex(span);
                    return;
                }
                let bound = if !self.occurs_row_deep(*x, other) {
                    other.clone()
                } else if let Some(rec) = self.tie_row_knot(*x, kind, &self.resolve_row(other)) {
                    if self.spend_on_row(&rec, &Budget::for_unfolding()).is_none() {
                        self.report_too_complex(span);
                        return;
                    }
                    rec
                } else if self.cut_row_cycle(*x, other, span) && !self.occurs_row_deep(*x, other) {
                    other.clone()
                } else {
                    self.raise(span, UnifyFailure::RowCycle(kind));
                    return;
                };
                let bound = Rc::new(bound);
                self.check_row_binding(*x);
                self.store.bind_row(*x, bound.clone());
                if let Some(kinds) = self.store.take_row_kinds(x) {
                    for kind_to_check in kinds.iter() {
                        let mut seen = Vec::new();
                        self.sort_site = Some((span, None));
                        let verdict = self.constrain_row(
                            &bound,
                            kind_to_check,
                            &mut seen,
                            matches!(kind, RowKind::Record).then_some(&*bound),
                        );
                        self.sort_site = None;
                        if let Err(violation) = verdict {
                            let whole = kind.wrap(Row::clone(&bound));
                            let failure = UnifyFailure::Violation {
                                violation,
                                whole: whole.clone(),
                            };
                            self.raise(span, failure);
                            break;
                        }
                    }
                }
            }
            (
                Row::Maybe {
                    label,
                    pres,
                    field,
                    method,
                    rest,
                },
                _,
            ) => match front(b, label) {
                Some((b_pres, b_field, b_method, b_rest)) => {
                    let pres_ty = Ty::Var(*pres);
                    if self.must_be_absent(label, &pres_ty, field, rest, &b_pres, b_field, b_rest) {
                        self.settle_absent(label, (&pres_ty, field), (&b_pres, b_field), span);
                    } else {
                        self.unify_presence(&pres_ty, &b_pres, span);
                        self.unify_method(label, method, b_method, span);
                        self.unify_ty(field, b_field, span);
                    }
                    self.unify_row(rest, b_rest, span, kind);
                }
                None => match self.surface_bounded(label, b, true, span) {
                    Err(Spent) => {}
                    Ok(Some((b_pres, b_field, b_method, b_rest))) => {
                        let pres_ty = Ty::Var(*pres);
                        if self.must_be_absent(
                            label, &pres_ty, field, rest, &b_pres, &b_field, &b_rest,
                        ) {
                            self.settle_absent(label, (&pres_ty, field), (&b_pres, &b_field), span);
                        } else {
                            self.unify_presence(&pres_ty, &b_pres, span);
                            self.unify_method(label, method, &b_method, span);
                            self.unify_ty(field, &b_field, span);
                        }
                        self.unify_row(rest, &b_rest, span, kind);
                    }
                    Ok(None) => {
                        self.unify_presence(&Ty::Var(*pres), &ABSENT, span);
                        self.unify_row(rest, b, span, kind);
                    }
                },
            },
            (
                Row::Extend {
                    label,
                    field,
                    method,
                    at,
                    rest,
                },
                _,
            ) => match front(b, label) {
                Some((b_pres, b_field, b_method, b_rest)) => {
                    self.unify_presence(&PRESENT, &b_pres, span);
                    self.unify_method(label, method, b_method, span);
                    let origin = at.0.or_else(|| origin_at(b, label));
                    self.unify_element(field, b_field, origin, span);
                    self.unify_row(rest, b_rest, span, kind);
                }
                None => match self.surface_bounded(label, b, false, span) {
                    Err(Spent) => {}
                    Ok(Some((b_pres, b_field, b_method, b_rest))) => {
                        self.unify_presence(&PRESENT, &b_pres, span);
                        self.unify_method(label, method, &b_method, span);
                        self.unify_element(field, &b_field, at.0, span);
                        self.unify_row(rest, &b_rest, span, kind);
                    }
                    Ok(None) => {
                        let failure = UnifyFailure::Unexpected {
                            kind,
                            label: label.clone(),
                            rows: [a.clone(), b.clone()],
                        };
                        self.raise(span, failure);
                    }
                },
            },
            (Row::Empty, Row::Maybe { pres, rest, .. }) => {
                self.unify_presence(&Ty::Var(*pres), &ABSENT, span);
                self.unify_row(&Row::Empty, rest, span, kind);
            }
            (Row::Empty, Row::Extend { label, .. }) => {
                let failure = UnifyFailure::Missing {
                    kind,
                    label: label.clone(),
                    rows: [a.clone(), b.clone()],
                };
                self.raise(span, failure);
            }
        }
    }

    /// [`Self::surface`] on a row that is within [`crate::budget::MAX_UNFOLDED_TERMS`], for
    /// surfacing resolves the whole row.
    fn surface_bounded(
        &mut self,
        label: &str,
        row: &Row,
        optional: bool,
        span: Span,
    ) -> Result<Option<(Ty, Ty, Ty, Row)>, Spent> {
        if self.spend_on_row(row, &Budget::for_unfolding()).is_none() {
            self.report_too_complex(span);
            return Err(Spent);
        }
        Ok(self.surface(label, row, optional))
    }

    /// What stands between `row` and its first field: a row variable bound to
    /// a row, a field known to be absent, or a field known to be present.
    fn peel<'r>(&self, row: &'r Row) -> Peel<'r> {
        match row {
            Row::Var(v) => self
                .row_subst
                .get(v)
                .cloned()
                .map_or(Peel::Done, Peel::Bound),
            Row::Maybe {
                label,
                pres,
                field,
                method,
                rest,
            } => match self.resolve(&Ty::Var(*pres)) {
                absent if absent == ABSENT => Peel::Rest(rest),
                present if present == PRESENT => Peel::Present(Row::Extend {
                    at: Default::default(),
                    label: label.clone(),
                    field: field.clone(),
                    method: method.clone(),
                    rest: rest.clone(),
                }),
                _ => Peel::Done,
            },
            _ => Peel::Done,
        }
    }

    /// `ty`, followed through the substitution until its outermost
    /// constructor or an unbound variable shows, without copying anything.
    pub fn head<'a>(&self, ty: &'a Ty) -> Head<'a> {
        let Ty::Var(v) = ty else {
            return Head::Borrowed(ty);
        };
        let Some(mut bound) = self.subst.get(v).cloned() else {
            return Head::Borrowed(ty);
        };
        while let Ty::Var(next) = &*bound {
            let Some(deeper) = self.subst.get(next).cloned() else {
                break;
            };
            bound = deeper;
        }
        Head::Shared(bound)
    }

    pub fn occurs_deep(&self, var: TypeVar, ty: &Ty) -> bool {
        self.occurs_in(var, ty, &mut Seen::default())
    }

    pub fn occurs_row_deep(&self, var: TypeVar, row: &Row) -> bool {
        self.occurs_in_row(var, row, &mut Seen::default())
    }

    fn occurs_in(&self, var: TypeVar, ty: &Ty, seen: &mut Seen) -> bool {
        match ty {
            Ty::Var(v) => {
                *v == var
                    || self.subst.get(v).is_some_and(|bound| {
                        seen.vars.insert(*v) && self.occurs_in(var, bound, seen)
                    })
            }
            Ty::Func(args, ret) => {
                args.iter().any(|a| self.occurs_in(var, a, seen)) || self.occurs_in(var, ret, seen)
            }
            Ty::Record(row) | Ty::Variant(row) => self.occurs_in_row(var, row, seen),
            Ty::Rec(_, body) => {
                seen.bodies.insert(Arc::as_ptr(body)) && self.occurs_in(var, body, seen)
            }
            _ => false,
        }
    }

    fn occurs_in_row(&self, var: TypeVar, row: &Row, seen: &mut Seen) -> bool {
        match row {
            Row::Empty => false,
            Row::Var(v) => {
                *v == var
                    || self.row_subst.get(v).is_some_and(|bound| {
                        seen.row_vars.insert(*v) && self.occurs_in_row(var, bound, seen)
                    })
            }
            Row::Extend { field, rest, .. } => {
                self.occurs_in(var, field, seen) || self.occurs_in_row(var, rest, seen)
            }
            Row::Maybe {
                pres, field, rest, ..
            } => {
                (self.resolve(&Ty::Var(*pres)) != ABSENT && self.occurs_in(var, field, seen))
                    || self.occurs_in_row(var, rest, seen)
            }
        }
    }

    fn spend_knot(&mut self) -> Option<()> {
        self.knots.spend()
    }

    /// `x = t` where `t` mentions `x`: the recursive type `μv. t[x := v]`, if
    /// every mention is guarded (see [`Guard`]).
    fn tie_ty_knot(&mut self, x: TypeVar, t: &Ty) -> Option<Ty> {
        self.spend_knot()?;
        let binder = self.fresh_id();
        let body = plug(
            t,
            &Hole::Ty(x),
            &Ty::Var(binder),
            Guard::default(),
            &mut Vec::new(),
        );
        (!occurs(x, &body)).then(|| Ty::Rec(binder, Arc::new(body)))
    }

    /// `x = row` where `row` mentions `x`. Allowed only when every mention is
    /// the same `kind` type, `[x]` or `[l: t | x]` (and likewise for records),
    /// guarded (see [`Guard`]): that type is then `row` behind the prefix, so
    /// it is the recursive type `μv. [prefix | row[mention := v]]`. `x` becomes
    /// `row` with that type in place of the mentions.
    fn tie_row_knot(&mut self, x: TypeVar, kind: RowKind, row: &Row) -> Option<Row> {
        self.spend_knot()?;
        let under_tag = match kind {
            RowKind::Variant => Guard::default().tag(),
            RowKind::Record => Guard::default().field(),
        };
        let mention = find_mention(row, x, kind, under_tag, &mut Vec::new())?;
        let hole = Hole::Mention(kind, mention.clone());
        let binder = self.fresh_id();
        let inner = plug_row(row, &hole, &Ty::Var(binder), under_tag, &mut Vec::new());
        if occurs_row(x, &inner) {
            return None;
        }
        let rec = Ty::Rec(binder, Arc::new(kind.wrap(replace_tail(&mention, inner))));
        if occurs(x, &rec) {
            return None;
        }
        Some(plug_row(row, &hole, &rec, under_tag, &mut Vec::new()))
    }

    /// Surface `label` in `row`, returning whether it is present, its field
    /// type, and the row without it. An open row (ending in a row variable) is
    /// grown with a fresh field, present unless `optional`; a closed row
    /// missing the label yields `None`. Fields ahead of `label` keep their
    /// position and their presence. The recursion is as deep as the row is
    /// long, which [`crate::budget::MAX_TYPE_TERMS`] caps: every row grows by one inferred
    /// expression at a time and each is checked.
    fn surface(&mut self, label: &str, row: &Row, optional: bool) -> Option<(Ty, Ty, Ty, Row)> {
        let resolved = self.resolve_spine(row);
        self.surface_resolved(label, resolved, optional)
    }

    /// [`Self::surface`] on a row already resolved, which its tail is too, so
    /// the walk down it resolves nothing again.
    fn surface_resolved(
        &mut self,
        label: &str,
        row: Row,
        optional: bool,
    ) -> Option<(Ty, Ty, Ty, Row)> {
        match row {
            Row::Empty => None,
            Row::Extend {
                label: l2,
                field,
                method,
                at,
                rest,
            } => {
                if l2 == label {
                    Some((
                        PRESENT,
                        Arc::unwrap_or_clone(field),
                        Arc::unwrap_or_clone(method),
                        Arc::unwrap_or_clone(rest),
                    ))
                } else {
                    let (p, f, m, r) =
                        self.surface_resolved(label, Arc::unwrap_or_clone(rest), optional)?;
                    Some((
                        p,
                        f,
                        m,
                        Row::Extend {
                            label: l2,
                            field,
                            method,
                            at,
                            rest: Arc::new(r),
                        },
                    ))
                }
            }
            Row::Maybe {
                label: l2,
                pres,
                field,
                method,
                rest,
            } => {
                if l2 == label {
                    Some((
                        Ty::Var(pres),
                        Arc::unwrap_or_clone(field),
                        Arc::unwrap_or_clone(method),
                        Arc::unwrap_or_clone(rest),
                    ))
                } else {
                    let (p, f, m, r) =
                        self.surface_resolved(label, Arc::unwrap_or_clone(rest), optional)?;
                    Some((
                        p,
                        f,
                        m,
                        Row::Maybe {
                            label: l2,
                            pres,
                            field,
                            method,
                            rest: Arc::new(r),
                        },
                    ))
                }
            }
            Row::Var(v) => {
                let mut banned = self.lacks.get(&v).cloned().unwrap_or_default();
                if banned.contains(label) {
                    return None;
                }
                let kinds = self.row_kinds.get(&v).copied().unwrap_or_default();
                if kinds.appendable() && !is_list_tag(label) {
                    return None;
                }
                let field = self.fresh();
                let rest = self.fresh_row();
                if let Some(origin) = self.origins.get(&v).copied()
                    && let Row::Var(r) = &rest
                {
                    self.origins.insert(*r, origin);
                }
                let method = self.fresh();
                banned.insert(label.to_string());
                self.lack(&rest, &banned);
                if let (Ty::Var(f), Row::Var(r)) = (&field, &rest) {
                    self.store.set_kinds(*f, kinds.for_fields());
                    self.store.set_row_kinds(*r, kinds);
                }
                let (pres, grown) = if optional {
                    let pres = self.fresh_id();
                    (
                        Ty::Var(pres),
                        Row::Maybe {
                            label: label.to_string(),
                            pres,
                            field: Arc::new(field.clone()),
                            method: Arc::new(method.clone()),
                            rest: Arc::new(rest.clone()),
                        },
                    )
                } else {
                    (
                        PRESENT,
                        Row::Extend {
                            at: Default::default(),
                            label: label.to_string(),
                            field: Arc::new(field.clone()),
                            method: Arc::new(method.clone()),
                            rest: Arc::new(rest.clone()),
                        },
                    )
                };
                self.check_row_binding(v);
                self.store.bind_row(v, Rc::new(grown));
                Some((pres, field, method, rest))
            }
        }
    }

    /// Make two method flags agree: a variable takes the other side, and a
    /// field cannot be a method in one record and a plain value in the other.
    pub fn unify_method(&mut self, label: &str, a: &Ty, b: &Ty, span: Span) {
        let (a, b) = (self.resolve(a), self.resolve(b));
        match (&a, &b) {
            _ if a == b => {}
            (Ty::Var(v), other) | (other, Ty::Var(v)) => {
                self.bind_var(*v, other.clone());
            }
            _ => {
                let failure = UnifyFailure::MethodFlag {
                    label: label.to_string(),
                };
                self.raise(span, failure);
            }
        }
    }

    /// Whether two entries of `label` whose presences are both still open can
    /// only be absent: their field types have different heads, so a present
    /// entry would need two types that never unify, and an absent entry is no
    /// field because each rest lacks the label. Field types that could still
    /// become the same are unified as before.
    #[allow(clippy::too_many_arguments)]
    fn must_be_absent(
        &self,
        label: &str,
        a_pres: &Ty,
        a_field: &Ty,
        a_rest: &Row,
        b_pres: &Ty,
        b_field: &Ty,
        b_rest: &Row,
    ) -> bool {
        matches!(self.head(a_pres).deref(), Ty::Var(_))
            && matches!(self.head(b_pres).deref(), Ty::Var(_))
            && self.fields_clash(a_field, b_field)
            && self.row_lacks(a_rest, label)
            && self.row_lacks(b_rest, label)
    }

    /// Whether no substitution makes two field types equal, by their heads or
    /// by a variable's constraints a scalar cannot meet (a numeral's type is not
    /// a `String`).
    pub fn fields_clash(&self, a: &Ty, b: &Ty) -> bool {
        let (a, b) = (self.head(a), self.head(b));
        match (&*a, &*b) {
            (Ty::Var(v), Ty::Var(w)) => match (self.kinds.get(v), self.kinds.get(w)) {
                (Some(x), Some(y)) if v != w => {
                    let mut joined = *x;
                    for kind in y.iter() {
                        joined = joined.with(kind);
                    }
                    joined.conflicts()
                }
                _ => false,
            },
            (Ty::Var(v), t) | (t, Ty::Var(v)) => self
                .kinds
                .get(v)
                .is_some_and(|kinds| kinds.iter().any(|kind| self.never_meets(t, kind))),
            (x, y) => heads_clash(x, y),
        }
    }

    /// Join two open presences and decide them absent, remembering why for a
    /// later use of the field.
    fn settle_absent(
        &mut self,
        label: &str,
        (a_pres, a_field): (&Ty, &Ty),
        (b_pres, b_field): (&Ty, &Ty),
        span: Span,
    ) {
        let (a, b) = (self.shown(a_field), self.shown(b_field));
        self.forced_absent.push(ForcedAbsent {
            label: label.to_string(),
            span,
            why: Forced::Clash { a, b },
        });
        self.unify_presence(a_pres, b_pres, span);
        if let Ty::Var(pres) = self.resolve(a_pres) {
            self.bind_var(pres, ABSENT);
        }
    }

    /// Whether `row` has no field `label`, by a closed end or by a row
    /// variable that never gains it.
    pub fn row_lacks(&self, row: &Row, label: &str) -> bool {
        match self.resolve_spine(row) {
            Row::Empty => true,
            Row::Var(v) => self
                .lacks
                .get(&v)
                .is_some_and(|banned| banned.contains(label)),
            Row::Extend { label: l, rest, .. } | Row::Maybe { label: l, rest, .. } => {
                l != label && self.row_lacks(&rest, label)
            }
        }
    }

    /// Make two presences agree: a variable takes the other side, and a field
    /// cannot be both there and not.
    fn unify_presence(&mut self, a: &Ty, b: &Ty, span: Span) {
        let (a, b) = (self.resolve(a), self.resolve(b));
        match (&a, &b) {
            _ if a == b => {}
            (Ty::Var(v), other) | (other, Ty::Var(v)) => {
                self.bind_var(*v, other.clone());
            }
            _ => self.raise(span, UnifyFailure::Presence),
        }
    }

    /// Record that `row` may never gain `labels`: pin them on its tail
    /// variable. A label `row` already has makes this impossible, and is
    /// returned.
    pub fn lack(&mut self, row: &Row, labels: &BTreeSet<String>) -> Option<String> {
        let resolved = self.resolve_spine(row);
        self.lack_resolved(resolved, labels)
    }

    /// [`Self::lack`] on a row already resolved, which its tail is too.
    fn lack_resolved(&mut self, row: Row, labels: &BTreeSet<String>) -> Option<String> {
        match row {
            Row::Empty => None,
            Row::Var(v) => {
                if !labels.is_empty() {
                    let mut banned = self.lacks.get(&v).cloned().unwrap_or_default();
                    banned.extend(labels.iter().cloned());
                    self.store.ban_labels(v, banned);
                }
                None
            }
            Row::Extend { label, rest, .. } => {
                if labels.contains(&label) {
                    Some(label)
                } else {
                    self.lack_resolved(Arc::unwrap_or_clone(rest), labels)
                }
            }
            Row::Maybe {
                label, pres, rest, ..
            } => {
                if labels.contains(&label) {
                    self.bind_var(pres, ABSENT);
                }
                self.lack_resolved(Arc::unwrap_or_clone(rest), labels)
            }
        }
    }

    /// Require `ty` to satisfy every constraint in `kinds`. A variable inside
    /// `ty` takes on the constraint, to be checked when it is bound; a type that
    /// can never satisfy it is a [`Violation`].
    pub fn constrain(&mut self, ty: &Ty, kinds: Kinds) -> Result<(), Violation> {
        kinds
            .iter()
            .try_for_each(|kind| self.constrain_kind(ty, kind, &mut Vec::new()))
    }

    /// `bound` holds the `μ` binders around `ty`: they stand for the type being
    /// walked, which is already being checked.
    fn constrain_kind(
        &mut self,
        ty: &Ty,
        kind: Kind,
        bound: &mut Vec<TypeVar>,
    ) -> Result<(), Violation> {
        let ty = self.resolve(ty);
        let fail = |ty: &Ty| {
            Err(Violation {
                kind,
                offender: Offender::Type(ty.clone()),
            })
        };
        match (&ty, kind) {
            (Ty::Var(v), _) if bound.contains(v) => Ok(()),
            (Ty::Var(v), _) if self.self_defs.contains_key(v) => {
                let def = self.self_defs.get(v).cloned().expect("checked just above");
                bound.push(*v);
                let result = self.constrain_kind(&def, kind, bound);
                bound.pop();
                result
            }
            (Ty::Var(v), _) => self.add_kind(KindMap::Ty, *v, kind),
            (Ty::Int, Kind::Quot) => fail(&ty),
            (
                Ty::Int | Ty::Float,
                Kind::Eq | Kind::Numeric | Kind::Ordered | Kind::Literal | Kind::Quot,
            ) => Ok(()),
            (Ty::Str, Kind::Eq | Kind::Appendable) => Ok(()),
            (Ty::Bool | Ty::Unit | Ty::Foreign(_), Kind::Eq) => Ok(()),
            (Ty::Record(row), Kind::Eq | Kind::Numeric | Kind::Quot) => {
                self.constrain_row(row, kind, bound, Some(row))
            }
            (Ty::Variant(row), Kind::Eq) => self.constrain_row(row, kind, bound, None),
            (Ty::Variant(row), Kind::Appendable) => self.constrain_list(row),
            (Ty::Rec(binder, body), Kind::Eq) => {
                bound.push(*binder);
                let result = self.constrain_kind(body, kind, bound);
                bound.pop();
                result
            }
            (Ty::Rec(..), Kind::Appendable) => match ty.unfold_head() {
                Ty::Variant(row) => self.constrain_list(&row),
                _ => fail(&ty),
            },
            _ => fail(&ty),
        }
    }

    /// A field whose presence is still open takes the constraint on its type,
    /// unless that type could never meet it: then the field is absent, the one
    /// way the record can satisfy the constraint. `whole` is the record's row
    /// when it is one that may be decided that way.
    fn constrain_row(
        &mut self,
        row: &Row,
        kind: Kind,
        bound: &mut Vec<TypeVar>,
        whole: Option<&Row>,
    ) -> Result<(), Violation> {
        match self.resolve_row(row) {
            Row::Empty => Ok(()),
            Row::Var(v) => self.add_kind(KindMap::Row, v, kind),
            Row::Maybe {
                label,
                pres,
                field,
                rest,
                ..
            } if whole.is_some()
                && (self.never_meets(&field, kind) || self.held_offender(pres, kind).is_some()) =>
            {
                if let Some(whole) = whole {
                    let offender = self
                        .held_offender(pres, kind)
                        .unwrap_or_else(|| (*field).clone());
                    self.note_forced(&label, &offender, kind, whole);
                }
                self.bind_var(pres, ABSENT);
                self.constrain_row(&rest, kind, bound, whole)
            }
            Row::Extend { field, rest, .. } => {
                self.constrain_field(&field, kind, bound)?;
                self.constrain_row(&rest, kind, bound, whole)
            }
            Row::Maybe { field, rest, .. } => {
                self.constrain_kind(&field, kind, bound)?;
                self.constrain_row(&rest, kind, bound, whole)
            }
        }
    }

    /// A field that is a `Literal` variable meets `Quot` at `Float`, as two variables do in
    /// `unify_node`. The plain unifier's `float_fields` makes the same binds.
    fn constrain_field(
        &mut self,
        field: &Ty,
        kind: Kind,
        bound: &mut Vec<TypeVar>,
    ) -> Result<(), Violation> {
        match self.resolve(field) {
            Ty::Var(w)
                if !bound.contains(&w)
                    && self.self_def(&Ty::Var(w)).is_none()
                    && self
                        .store
                        .kinds_of(&w)
                        .is_some_and(|k| k.meet_at_float(Some(Kinds::of(kind)))) =>
            {
                self.store.take_kinds(&w);
                self.bind_var(w, Ty::Float);
                self.bound.push(w);
                Ok(())
            }
            _ => self.constrain_kind(field, kind, bound),
        }
    }

    /// The type a spread wrote into an entry of presence `pres` that can never
    /// meet `kind`: the entry can only be absent.
    fn held_offender(&self, pres: TypeVar, kind: Kind) -> Option<Ty> {
        if self.held.is_empty() {
            return None;
        }
        let pres = self.resolve(&Ty::Var(pres));
        self.held
            .iter()
            .filter(|h| self.resolve(&Ty::Var(h.pres)) == pres)
            .find(|h| self.never_meets(&h.value, kind))
            .map(|h| h.value.clone())
    }

    /// Remember why `label` was taken as absent: the error the constraint would
    /// have raised on a record with that field.
    fn note_forced(&mut self, label: &str, field: &Ty, kind: Kind, whole: &Row) {
        let Some((span, op)) = self.sort_site else {
            return;
        };
        let violation = Violation {
            kind,
            offender: Offender::Type(field.clone()),
        };
        let whole = self.shown(&Ty::Record(whole.clone()));
        self.forced_absent.push(ForcedAbsent {
            label: label.to_string(),
            span,
            why: Forced::Violation {
                violation,
                whole,
                op,
            },
        });
    }

    /// Whether `ty` fails `kind` by its own shape, whatever its variables turn
    /// out to be and whichever of its open fields end up present.
    fn never_meets(&self, ty: &Ty, kind: Kind) -> bool {
        match (self.resolve(ty), kind) {
            (Ty::Var(_) | Ty::Variant(_), _) => false,
            (Ty::Int, Kind::Quot) => true,
            (
                Ty::Int | Ty::Float,
                Kind::Eq | Kind::Numeric | Kind::Ordered | Kind::Literal | Kind::Quot,
            ) => false,
            (Ty::Str, Kind::Eq | Kind::Appendable) => false,
            (Ty::Bool | Ty::Unit | Ty::Foreign(_), Kind::Eq) => false,
            (Ty::Record(row), Kind::Eq | Kind::Numeric | Kind::Quot) => {
                self.row_never_meets(&row, kind)
            }
            (Ty::Rec(_, body), Kind::Eq) => self.never_meets(&body, kind),
            _ => true,
        }
    }

    fn row_never_meets(&self, row: &Row, kind: Kind) -> bool {
        match self.resolve_row(row) {
            Row::Extend { field, rest, .. } => {
                self.never_meets(&field, kind) || self.row_never_meets(&rest, kind)
            }
            Row::Maybe { rest, .. } => self.row_never_meets(&rest, kind),
            Row::Empty | Row::Var(_) => false,
        }
    }

    /// A variant is a list when its tags are only `Empty` and `Link`. An open
    /// row may still grow, so its tail is held to the same tags.
    fn constrain_list(&mut self, row: &Row) -> Result<(), Violation> {
        let mut cursor = self.resolve_row(row);
        loop {
            match cursor {
                Row::Empty => return Ok(()),
                Row::Var(v) => return self.add_kind(KindMap::Row, v, Kind::Appendable),
                Row::Extend { label, rest, .. } | Row::Maybe { label, rest, .. } => {
                    if !is_list_tag(&label) {
                        return Err(Violation {
                            kind: Kind::Appendable,
                            offender: Offender::Type(Ty::Variant(row.clone())),
                        });
                    }
                    cursor = self.resolve_row(&rest);
                }
            }
        }
    }

    fn add_kind(&mut self, map: KindMap, var: TypeVar, kind: Kind) -> Result<(), Violation> {
        let table = match map {
            KindMap::Ty => &self.kinds,
            KindMap::Row => &self.row_kinds,
        };
        let kinds = table.get(&var).copied().unwrap_or_default().with(kind);
        if kinds.conflicts() {
            return Err(Violation {
                kind,
                offender: Offender::Both,
            });
        }
        match map {
            KindMap::Ty => self.store.set_kinds(var, kinds),
            KindMap::Row => self.store.set_row_kinds(var, kinds),
        }
        Ok(())
    }

    /// [`Self::within_unfold_budget`] for a type of the final substitution,
    /// sharing what earlier calls measured.
    pub fn within_finished_budget(&self, ty: &Ty) -> bool {
        let budget = Budget::for_unfolding();
        let sizes = std::mem::take(&mut *self.finished_sizes.borrow_mut());
        let mut extent = Extent::new(self, &budget, sizes);
        let within = extent.ty(ty, 0).is_some();
        *self.finished_sizes.borrow_mut() = extent.sizes;
        within
    }

    pub fn within_unfold_budget(&self, ty: &Ty) -> bool {
        self.spend_on_ty(ty, &Budget::for_unfolding()).is_some()
    }

    /// Whether `ty`, followed through the substitution, has at most
    /// [`crate::budget::MAX_TYPE_TERMS`] terms and nests at most [`crate::budget::MAX_TYPE_DEPTH`] deep.
    /// Counting stops once the budget is spent, so the cost is bounded however
    /// large the type is.
    pub fn within_term_budget(&self, ty: &Ty) -> bool {
        self.spend_on_ty(ty, &Budget::for_type()).is_some()
    }

    pub fn spend_on_ty(&self, ty: &Ty, budget: &Budget) -> Option<()> {
        Extent::new(self, budget, Sizes::default())
            .ty(ty, 0)
            .map(drop)
    }

    pub fn spend_on_row(&self, row: &Row, budget: &Budget) -> Option<()> {
        Extent::new(self, budget, Sizes::default())
            .row(row, 0)
            .map(drop)
    }
}

#[cfg(test)]
#[path = "unifier_tests.rs"]
pub(crate) mod tests;
