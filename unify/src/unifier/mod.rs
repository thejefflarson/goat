//! The unifier over the checker's types: the substitution, the constraint tables, and the
//! algorithms that bind variables, unify types and rows, tie recursive knots and settle absent
//! fields. A failure is data (a [`Raised`] with the [`Marks`] where it happened); the checker
//! writes the message after unifying has gone on.

use crate::budget::{Assumed, Budget, Extent, Knots, Sizes};
use crate::env::track;
use crate::span::Span;
use crate::stats::Stats;
pub use crate::subst::store::Marks;
use crate::subst::store::Store;
use crate::subst::table::{Table, Trail};
use crate::types::kinds::Violation;
pub use crate::types::ty::RowKind;
use crate::types::ty::{PRESENT, Row, Ty, TypeVar};
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};
use std::ops::Deref;
use std::rc::Rc;
use std::sync::Arc;
use vstd::prelude::Ghost;

mod classify;
mod constrain;
mod resolve;
pub(super) mod rows;
#[cfg(test)]
pub(crate) mod tests;
mod unify;

use classify::call_class;
pub(crate) use resolve::resolve;

pub use unify::{
    Guard, find_mention, find_mention_in, is_mention, occurs, occurs_row, plug, plug_row,
    replace_tail, row_shape, unfolded,
};

/// A hash map for keys that are small integers or addresses, where the default
/// hasher's resistance to crafted keys buys nothing and costs a lookup most of
/// its time.
pub type IdMap<K, V> = HashMap<K, V, BuildHasherDefault<IdHasher>>;
pub type IdSet<K> = HashSet<K, BuildHasherDefault<IdHasher>>;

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
    /// Each recursive body resolved, by its address and the binders it is under that shield a
    /// bound variable. A body mentioned at each method of a record is resolved once and stays
    /// shared.
    bodies: HashMap<(*const Ty, Vec<TypeVar>), ResolvedBody>,
}

#[derive(Clone)]
struct ResolvedBody {
    /// Kept so that no other body can take its address.
    _original: Arc<Ty>,
    /// `None` when resolving changes nothing.
    resolved: Option<Arc<Ty>>,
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

/// Which table of constraints a variable's lives in.
#[derive(Clone, Copy)]
pub enum KindMap {
    Ty,
    Row,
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

/// What a run reports: the failures raised and not yet written as errors, and the fields
/// decided absent that a later use can quote.
#[derive(Default)]
pub struct Report {
    pub raised: Vec<Raised>,
    /// How many of `raised` an enclosing list element has already seen.
    settled: usize,
    /// Whether the current top-level unify already reported a spent budget.
    too_complex: bool,
    /// The operator and place of the constraint being applied, so a field it
    /// decides is absent can say why when a later use needs it.
    pub sort_site: Option<(Span, Option<&'static str>)>,
    /// Fields decided absent for a reason a later use can quote.
    pub forced_absent: Vec<ForcedAbsent>,
}

/// What reading through the substitution remembers, valid until the substitution changes.
#[derive(Default)]
pub struct Caches {
    resolved: RefCell<Resolved>,
    /// The `Rec` binders [`resolve`] is inside, whose variables the substitution must not touch.
    shadowed: RefCell<Vec<TypeVar>>,
    /// Sizes measured while finishing, kept across types for the same reason:
    /// a large `μ` mentioned by many nodes is measured once.
    finished_sizes: RefCell<Sizes>,
}

/// The working state of one top-level [`Unifier::unify`], cleared when it ends.
#[derive(Default)]
struct Run {
    /// Pairs of types [`Unifier::unify_ty`] is already unifying or has unified.
    assumed: Assumed<Ty>,
    /// Knots tied; see [`crate::budget::MAX_KNOTS_PER_UNIFY`].
    knots: Knots,
}

/// The substitutions, constraint tables and bookkeeping of one inference run,
/// and the unifier that works on them. Each part is reached by name; a function that needs
/// one takes that part, not the unifier.
#[derive(Default)]
pub struct Unifier {
    pub store: Store,
    pub report: Report,
    caches: Caches,
    run: Run,
    pub stats: Stats,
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
    /// [`Unifier::bind_var`] binds one of them only the ways `track::owed` allows.
    quantified: BTreeMap<TypeVar, usize>,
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
    /// `track::decide_present` and `decide_absent`. A variable a scheme quantifies is bound
    /// only to such a constant, or to another quantified variable that is still unbound
    /// (`track::settle_present`); anything else is a bug in the checker, not in the program,
    /// as in `Store::bind_ty`'s acyclicity check.
    pub fn bind_var(&mut self, var: TypeVar, ty: Ty) {
        check_binding(&self.quantified, &self.store, var, &ty);
        match ty {
            Ty::Unit => track::decide_present(&mut self.store, var),
            Ty::Bool => track::decide_absent(&mut self.store, var),
            Ty::Var(r) if self.quantified.contains_key(&var) => track::settle_present(
                &mut self.store,
                var,
                r,
                Ghost::assume_new(),
                Ghost::assume_new(),
            ),
            ty => self.store.bind_ty(var, Rc::new(ty)),
        }
    }

    /// Unify `a` with `b`, raising each failure at `span`. The caller writes
    /// the failures it finds in [`Report::raised`].
    pub fn unify(&mut self, a: &Ty, b: &Ty, span: Span) {
        if self.stats.classing() {
            let class = call_class(&self.store, a, b);
            self.stats.call_classed(class);
        }
        self.unify_ty(a, b, span);
        self.run.assumed.clear();
        self.run.knots.reset();
        self.report.too_complex = false;
    }

    /// Hand over the failures raised so far, in the order raised.
    pub fn take_raised(&mut self) -> Vec<Raised> {
        self.report.settled = 0;
        std::mem::take(&mut self.report.raised)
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

    pub fn mark(&self) -> Marks {
        self.store.mark()
    }

    /// [`Self::within_unfold_budget`] for a type of the final substitution,
    /// sharing what earlier calls measured.
    pub fn within_finished_budget(&self, ty: &Ty) -> bool {
        let budget = Budget::for_unfolding();
        let sizes = std::mem::take(&mut *self.caches.finished_sizes.borrow_mut());
        let mut extent = Extent::new(&self.store, &self.caches, &budget, sizes);
        let within = extent.fits(ty);
        *self.caches.finished_sizes.borrow_mut() = extent.sizes;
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
        spend_on_ty(&self.store, &self.caches, ty, budget)
    }

    pub fn spend_on_row(&self, row: &Row, budget: &Budget) -> Option<()> {
        spend_on_row(&self.store, &self.caches, row, budget)
    }

    pub fn resolve(&self, ty: &Ty) -> Ty {
        resolve::resolve(&self.store, &self.caches, ty)
    }

    pub fn resolve_row(&self, row: &Row) -> Row {
        resolve::resolve_row(&self.store, &self.caches, row)
    }

    pub fn resolve_spine(&self, row: &Row) -> Row {
        resolve::resolve_spine(&self.store, &self.caches, row)
    }

    pub fn row_lacks(&self, row: &Row, label: &str) -> bool {
        rows::row_lacks(&self.store, &self.caches, row, label)
    }

    pub fn fields_clash(&self, a: &Ty, b: &Ty) -> bool {
        rows::fields_clash(&self.store, &self.caches, a, b)
    }

    pub fn head<'a>(&self, ty: &'a Ty) -> Head<'a> {
        resolve::head(&self.store, ty)
    }

    pub fn self_def(&self, ty: &Ty) -> Option<&Ty> {
        resolve::self_def(&self.store, ty)
    }

    pub fn open_selves(&self, ty: Ty) -> Ty {
        resolve::open_selves(&self.store, &self.caches, ty)
    }

    pub fn is_scalar(&self, var: TypeVar) -> bool {
        resolve::is_scalar(&self.store, var)
    }

    pub fn finish(&self, ty: &Ty) -> Ty {
        resolve::finish(&self.store, &self.caches, ty)
    }

    pub fn shown(&self, ty: &Ty) -> Ty {
        resolve::shown(&self.store, &self.caches, ty)
    }

    pub fn shown_where(&self, ty: &Ty, is_number: impl Fn(TypeVar) -> bool) -> Ty {
        resolve::shown_where(&self.store, &self.caches, ty, is_number)
    }

    pub fn occurs_deep(&self, var: TypeVar, ty: &Ty) -> bool {
        resolve::occurs_deep(&self.store, &self.caches, var, ty)
    }

    pub fn occurs_row_deep(&self, var: TypeVar, row: &Row) -> bool {
        resolve::occurs_row_deep(&self.store, &self.caches, var, row)
    }
}

/// Record a unification failure as data. Unifying goes on past it, so its message is written
/// later, from the substitutions as they stand at the `mark` taken here.
fn raise(report: &mut Report, mark: Marks, span: Span, failure: UnifyFailure) {
    report.raised.push(Raised {
        span,
        mark,
        failure,
        element: None,
    });
}

fn spend_on_ty(store: &Store, caches: &Caches, ty: &Ty, budget: &Budget) -> Option<()> {
    Extent::new(store, caches, budget, Sizes::default())
        .fits(ty)
        .then_some(())
}

fn spend_on_row(store: &Store, caches: &Caches, row: &Row, budget: &Budget) -> Option<()> {
    Extent::new(store, caches, budget, Sizes::default())
        .row_fits(row)
        .then_some(())
}

/// Reports a spent budget once per top-level unify.
fn report_too_complex(report: &mut Report, mark: Marks, span: Span) {
    if !report.too_complex {
        report.too_complex = true;
        raise(report, mark, span, UnifyFailure::TooComplex);
    }
}

/// Stops when `var` is quantified and `ty` is neither a presence constant nor another
/// quantified variable `store` leaves unbound. The verified plain unifier calls this for each
/// bind it makes, through [`Outside::binding`].
fn check_binding(quantified: &BTreeMap<TypeVar, usize>, store: &Store, var: TypeVar, ty: &Ty) {
    if !quantified.contains_key(&var) {
        return;
    }
    let allowed = match ty {
        Ty::Unit | Ty::Bool => true,
        Ty::Var(r) => quantified.contains_key(r) && store.bound_ty(r).is_none(),
        _ => false,
    };
    assert!(allowed, "a quantified variable is bound to `{ty:?}`");
}

/// Stops when `var` is quantified: no row variable a scheme quantifies is ever bound.
fn check_row_binding(quantified: &BTreeMap<TypeVar, usize>, var: TypeVar) {
    assert!(
        !quantified.contains_key(&var),
        "a quantified row variable is bound"
    );
}
