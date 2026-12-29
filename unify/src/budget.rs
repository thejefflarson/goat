//! The limits that keep one unification from running away, and the counters that spend them.
//!
//! Like [`crate::subst::table`], this sits outside `verus!` and follows the verified store's style:
//! plain structs, `Copy` values, no `Rc`, `RefCell` or `HashMap`.

use crate::stats::walked_one;
use crate::subst::store::Store;
use crate::types::ty::{ABSENT, PRESENT, Row, Ty, TypeVar};
use crate::unifier::{Caches, FoldHasher, IdMap, resolve};
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::rc::Rc;
use std::sync::Arc;

/// Most type terms (constructors, fields, variables) one expression's type may
/// hold. Composing generic functions with themselves doubles a type at every
/// level, and inference over a type that large is slower than quadratic, so a
/// crafted program would hang the checker; no hand-written type comes close.
/// A recursive type's body counts once, so a record literal of n methods, each of
/// which holds the whole receiver type, has a type of about n terms.
pub const MAX_TYPE_TERMS: usize = 8192;

/// How deep a type may nest, rows included: a row nests one level per field.
/// The checker recurses as deep as the type does, so this, not the number of
/// terms, keeps a type from overflowing the stack.
pub const MAX_TYPE_DEPTH: usize = 384;

/// Terms a type may have while unification unfolds it or binds a variable to
/// it. Unfolding copies the whole `μ` into its body, so mismatched recursive
/// types can double at every step.
pub const MAX_UNFOLDED_TERMS: usize = 4 * MAX_TYPE_TERMS;

/// The same for how deep the type nests.
pub const MAX_UNFOLDED_DEPTH: usize = 4 * MAX_TYPE_DEPTH;

/// Terms a type may have when every recursive body is written out at each mention. A body is
/// charged once against a [`Budget`], and most walks visit it once, but comparing two copies of a
/// type that share nothing walks the written-out type. The largest nest of objects this accepts
/// checks in about the time of one object with the most methods; at eight times this, in four
/// times that.
pub const MAX_WRITTEN_TERMS: usize = 1 << 23;

/// Knots one top-level unify may tie. Each knot mints fresh binders, so the
/// assumed-equal set cannot bound a unify that keeps tying new ones; this does.
pub const MAX_KNOTS_PER_UNIFY: usize = 16;

/// Distinct pairs of recursive types one top-level unify may compare. Growing
/// an open row while unfolding can mint a new pair at every step.
pub const MAX_UNFOLDINGS_PER_UNIFY: usize = 256;

/// How large a type may be: terms to count, and levels to descend.
pub struct Budget {
    pub terms: usize,
    pub levels: usize,
}

impl Budget {
    pub fn for_type() -> Budget {
        Budget {
            terms: MAX_TYPE_TERMS,
            levels: MAX_TYPE_DEPTH,
        }
    }

    pub fn for_unfolding() -> Budget {
        Budget {
            terms: MAX_UNFOLDED_TERMS,
            levels: MAX_UNFOLDED_DEPTH,
        }
    }
}

/// The knots the current top-level unify has tied.
#[derive(Clone, Copy, Default)]
pub struct Knots {
    tied: usize,
}

impl Knots {
    /// Count one more knot, or `None` once [`MAX_KNOTS_PER_UNIFY`] are spent.
    pub fn spend(&mut self) -> Option<()> {
        self.tied += 1;
        (self.tied <= MAX_KNOTS_PER_UNIFY).then_some(())
    }

    pub fn reset(&mut self) {
        self.tied = 0;
    }
}

/// The pairs of values a unify is already unifying or has unified, within one top-level unify.
/// The caller hashes a pair (the hash only spreads pairs out; a pair is found again by
/// equality). Entries stay sorted by hash, so a lookup is a binary search, and the count is
/// bounded by [`MAX_UNFOLDINGS_PER_UNIFY`] plus one, so an insert is a short shift.
pub struct Assumed<T> {
    pairs: Vec<(u64, T, T)>,
}

impl<T> Default for Assumed<T> {
    fn default() -> Self {
        Assumed { pairs: Vec::new() }
    }
}

impl<T: Clone + PartialEq> Assumed<T> {
    pub fn len(&self) -> usize {
        self.pairs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.pairs.is_empty()
    }

    /// Record the pair, and whether it was new.
    pub fn insert(&mut self, hash: u64, a: &T, b: &T) -> bool {
        let first = self.pairs.partition_point(|(at, _, _)| *at < hash);
        let mut at = first;
        while at < self.pairs.len() && self.pairs[at].0 == hash {
            if self.pairs[at].1 == *a && self.pairs[at].2 == *b {
                return false;
            }
            at += 1;
        }
        self.pairs.insert(at, (hash, a.clone(), b.clone()));
        true
    }

    pub fn clear(&mut self) {
        self.pairs.clear();
    }
}

/// What has been measured of the types of one substitution. It is valid only while the
/// substitution does not change.
#[derive(Default)]
pub struct Measured {
    tallied: Tallied,
    /// Made for the first type its [`Tally`] finds too large, which most programs have none of.
    sizes: Option<Box<Sizes>>,
}

impl Budget {
    /// Whether `ty`, its variables followed through the substitution, is within this budget and
    /// [`MAX_WRITTEN_TERMS`]. Each distinct recursive body it reaches is charged once.
    pub(crate) fn fits(
        &self,
        store: &Store,
        caches: &Caches,
        ty: &Ty,
        measured: &mut Measured,
    ) -> bool {
        let mut tally = self.tally(store, caches, std::mem::take(&mut measured.tallied));
        let fits = tally.ty(ty, 0).is_some();
        measured.tallied = tally.tallied;
        fits || Extent::new(store, caches, self, measured.sizes.get_or_insert_default()).fits(ty)
    }

    /// [`Self::fits`] for a row.
    pub(crate) fn row_fits(&self, store: &Store, caches: &Caches, row: &Row) -> bool {
        let mut tally = self.tally(store, caches, Tallied::default());
        tally.row(row, 0).is_some()
            || Extent::new(store, caches, self, &mut Sizes::default()).row_fits(row)
    }

    fn tally<'a>(&'a self, store: &'a Store, caches: &'a Caches, tallied: Tallied) -> Tally<'a> {
        Tally {
            store,
            caches,
            budget: self,
            tallied,
        }
    }
}

/// Measures a type as an [`Extent`] does, but charges a recursive body at each mention. The charge
/// is never less than the `Extent`'s, so a type within the budget by it needs no other measure.
struct Tally<'a> {
    store: &'a Store,
    caches: &'a Caches,
    budget: &'a Budget,
    tallied: Tallied,
}

/// What a [`Tally`] has measured: the large types variables and `Rec` bodies stand for.
#[derive(Default)]
struct Tallied {
    vars: IdMap<TypeVar, Counted>,
    row_vars: IdMap<TypeVar, Counted>,
    bodies: IdMap<*const Ty, Counted>,
}

/// A type's terms and the levels below its head.
#[derive(Clone, Copy)]
struct Counted {
    terms: usize,
    height: usize,
}

impl Counted {
    const LEAF: Counted = Counted {
        terms: 1,
        height: 0,
    };

    /// This type with `child` below it.
    fn over(&mut self, child: Counted) {
        self.terms += child.terms;
        self.height = self.height.max(child.height + 1);
    }
}

impl Tally<'_> {
    fn within(&self, size: Counted, depth: usize) -> Option<Counted> {
        (size.terms <= self.budget.terms && depth + size.height <= self.budget.levels)
            .then_some(size)
    }

    fn ty(&mut self, ty: &Ty, depth: usize) -> Option<Counted> {
        (depth <= self.budget.levels).then_some(())?;
        let mut size = Counted::LEAF;
        match ty {
            Ty::Var(v) => {
                if let Some(bound) = self.store.subst.get(v) {
                    let below = match self.tallied.vars.get(v) {
                        Some(&known) => known,
                        None => {
                            let below = self.ty(bound, depth + 1)?;
                            if below.terms >= WORTH_REMEMBERING {
                                self.tallied.vars.insert(*v, below);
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
                let below = match self.tallied.bodies.get(&key) {
                    Some(&known) => known,
                    None => {
                        let below = self.ty(body, depth + 1)?;
                        if below.terms >= WORTH_REMEMBERING {
                            self.tallied.bodies.insert(key, below);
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

    fn row(&mut self, row: &Row, depth: usize) -> Option<Counted> {
        (depth <= self.budget.levels).then_some(())?;
        let mut size = Counted::LEAF;
        match row {
            Row::Var(v) => {
                if let Some(bound) = self.store.row_subst.get(v) {
                    let below = match self.tallied.row_vars.get(v) {
                        Some(&known) => known,
                        None => {
                            let below = self.row(bound, depth + 1)?;
                            if below.terms >= WORTH_REMEMBERING {
                                self.tallied.row_vars.insert(*v, below);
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
                if resolve(self.store, self.caches, &Ty::Var(*pres)) != ABSENT {
                    size.over(self.ty(field, depth + 1)?);
                }
                size.over(self.row(rest, depth + 1)?);
            }
            Row::Empty => {}
        }
        self.within(size, depth)
    }
}

/// Measures a type with its variables followed through the substitution, as
/// the terms it has and the levels it nests, giving up past a [`Budget`]. Each
/// distinct recursive body is charged once however often it is mentioned: a record
/// whose receiver appears at every method costs its size as a graph, not as the
/// tree it unfolds to. Bodies are distinct when their content is, so the charge
/// depends neither on which mentions share memory nor on the order of fields.
///
/// Telling bodies apart costs a hash of every part, so a [`Tally`] goes first.
struct Extent<'a> {
    store: &'a Store,
    caches: &'a Caches,
    budget: &'a Budget,
    sizes: &'a mut Sizes,
    /// The bodies mentioned so far by the part being measured.
    mentions: Vec<BodyId>,
    /// Terms of the bodies measured for the first time in this walk.
    charged: usize,
}

/// What an [`Extent`] has measured: the large types variables and `Rec` bodies
/// stand for. It is valid only while the substitution does not change.
#[derive(Default)]
struct Sizes {
    vars: IdMap<TypeVar, Known>,
    row_vars: IdMap<TypeVar, Known>,
    copies: IdMap<*const Ty, Copied>,
    distinct: Vec<Body>,
    /// The bodies of `distinct` with each binder and [`Size::print`].
    printed: HashMap<(TypeVar, u64), Vec<BodyId>, BuildHasherDefault<FoldHasher>>,
}

/// The place of a body in [`Sizes::distinct`].
type BodyId = usize;

/// One body in memory.
struct Copied {
    size: Size,
    id: BodyId,
    /// Kept so that no other body can take its address.
    _body: Arc<Ty>,
}

struct Body {
    content: Arc<Ty>,
    /// Its terms without those of the bodies it mentions or the variables followed.
    terms: usize,
    mentions: Mentions,
}

/// The bodies a type mentions, `None` for none.
type Mentions = Option<Rc<[BodyId]>>;

/// A measured type and the bodies it mentions.
#[derive(Clone)]
struct Known {
    size: Size,
    mentions: Mentions,
}

/// A measured type: its terms without those of the bodies it mentions, the levels below its
/// head, and its terms with every body written out.
#[derive(Clone, Copy)]
struct Size {
    terms: usize,
    /// How many of `terms` are variables that were followed. Two copies of a body can differ in
    /// these, so a body is not charged for them.
    followed: usize,
    height: usize,
    written: usize,
    /// A hash of the type's content, the same for two copies of it.
    print: u64,
}

/// Types smaller than this are measured again at each mention: remembering
/// one costs more than walking it.
pub const WORTH_REMEMBERING: usize = 24;

fn print(key: impl Hash) -> u64 {
    let mut hasher = FoldHasher::default();
    key.hash(&mut hasher);
    hasher.finish()
}

impl Size {
    /// A type of one term, told from others by `key`.
    fn leaf(key: impl Hash) -> Size {
        Size {
            terms: 1,
            followed: 0,
            height: 0,
            written: 1,
            print: print(key),
        }
    }

    fn grow(&mut self, child: Size) {
        self.terms += child.terms;
        self.followed += child.followed;
        self.height = self.height.max(child.height + 1);
        self.written = self.written.saturating_add(child.written);
    }

    /// This type with `child` as its next part.
    fn over(&mut self, child: Size) {
        self.grow(child);
        self.print = print((self.print, child.print));
    }

    /// This row entry before the entries of `rest`, whose order does not change the print.
    fn before(&mut self, rest: Size) {
        self.grow(rest);
        let mixed = (self.print ^ (self.print >> 32)).wrapping_mul(0xd6e8_feb8_6659_fd93);
        self.print = rest.print.wrapping_add(mixed ^ (mixed >> 32));
    }

    /// A variable bound to this type. Its content is this type's.
    fn followed(self) -> Size {
        Size {
            terms: self.terms + 1,
            followed: self.followed + 1,
            height: self.height + 1,
            written: self.written.saturating_add(1),
            print: self.print,
        }
    }

    fn content(self) -> usize {
        self.terms - self.followed
    }
}

/// An entry's label, presence and type.
type Entry<'t> = (&'t str, Ty, &'t Ty);

/// A row read through the substitution: its entries, and the variable it ends in.
type Entries<'t> = (Vec<Entry<'t>>, Option<TypeVar>);

impl<'a> Extent<'a> {
    fn new(store: &'a Store, caches: &'a Caches, budget: &'a Budget, sizes: &'a mut Sizes) -> Self {
        Extent {
            store,
            caches,
            budget,
            sizes,
            mentions: Vec::new(),
            charged: 0,
        }
    }

    /// Whether `ty` fits the budget, each body it reaches charged once.
    fn fits(&mut self, ty: &Ty) -> bool {
        let size = self.ty(ty, 0);
        self.total_fits(size)
    }

    fn row_fits(&mut self, row: &Row) -> bool {
        let size = self.row(row, 0);
        self.total_fits(size)
    }

    fn total_fits(&mut self, size: Option<Size>) -> bool {
        let mut left = std::mem::take(&mut self.mentions);
        let Some(size) = size else {
            return false;
        };
        let mut terms = size.terms;
        let mut seen: HashSet<BodyId> = HashSet::new();
        while let Some(id) = left.pop() {
            if seen.insert(id) {
                let body = &self.sizes.distinct[id];
                terms += body.terms;
                if terms > self.budget.terms {
                    return false;
                }
                left.extend(body.mentions.iter().flat_map(|mentions| mentions.iter()));
            }
        }
        terms <= self.budget.terms
    }

    fn within(&self, size: Size, depth: usize) -> Option<Size> {
        (size.terms <= self.budget.terms
            && depth + size.height <= self.budget.levels
            && size.written <= MAX_WRITTEN_TERMS)
            .then_some(size)
    }

    /// The mentions noted since `from`, each once.
    fn mentions_since(&mut self, from: usize) -> Mentions {
        if self.mentions.len() == from {
            return None;
        }
        let mut mentions = self.mentions.split_off(from);
        mentions.sort_unstable();
        mentions.dedup();
        self.mentions.extend(&mentions);
        Some(mentions.into())
    }

    fn body(&mut self, binder: TypeVar, body: &Arc<Ty>, depth: usize) -> Option<Size> {
        if let Some(copy) = self.sizes.copies.get(&Arc::as_ptr(body)) {
            self.mentions.push(copy.id);
            return Some(copy.size);
        }
        let from = self.mentions.len();
        let mut size = self.ty(body, depth)?;
        if size.content() < WORTH_REMEMBERING && self.mentions.len() == from {
            return Some(size);
        }
        let mentions = self.mentions_since(from);
        self.mentions.truncate(from);
        let id = self.distinct(binder, body, size, mentions);
        self.mentions.push(id);
        (size.terms, size.followed) = (0, 0);
        let copy = Copied {
            size,
            id,
            _body: body.clone(),
        };
        self.sizes.copies.insert(Arc::as_ptr(body), copy);
        (self.charged <= self.budget.terms).then_some(size)
    }

    /// The place of the body with this content, charged for if it is new.
    fn distinct(
        &mut self,
        binder: TypeVar,
        body: &Arc<Ty>,
        size: Size,
        mentions: Mentions,
    ) -> BodyId {
        let key = (binder, size.print);
        let alike = self.sizes.printed.get(&key).into_iter().flatten();
        for &id in alike {
            if self.same(&self.sizes.distinct[id].content, body) {
                return id;
            }
        }
        let id = self.sizes.distinct.len();
        self.sizes.distinct.push(Body {
            content: body.clone(),
            terms: size.content(),
            mentions,
        });
        self.sizes.printed.entry(key).or_default().push(id);
        self.charged += size.content();
        id
    }

    /// Whether two measured types have the same content. The bodies they mention are already
    /// told apart, so this visits no more than the terms they are charged.
    fn same(&self, a: &Ty, b: &Ty) -> bool {
        match (self.bound(a), self.bound(b)) {
            (Ty::Func(a_args, a_ret), Ty::Func(b_args, b_ret)) => {
                a_args.len() == b_args.len()
                    && a_args.iter().zip(b_args).all(|(a, b)| self.same(a, b))
                    && self.same(a_ret, b_ret)
            }
            (Ty::Record(a), Ty::Record(b)) | (Ty::Variant(a), Ty::Variant(b)) => {
                self.same_row(a, b)
            }
            (Ty::Rec(a_binder, a), Ty::Rec(b_binder, b)) => {
                let copies = &self.sizes.copies;
                let id = |body| copies.get(&Arc::as_ptr(body)).map(|copy| copy.id);
                a_binder == b_binder
                    && match (id(a), id(b)) {
                        (None, None) => self.same(a, b),
                        (a, b) => a == b,
                    }
            }
            (a, b) => a == b,
        }
    }

    /// Two copies of a row nearly always list their entries in one order, so the rows are read
    /// side by side. From the first label that differs, what is left of each is sorted.
    fn same_row<'t>(&'t self, mut a: &'t Row, mut b: &'t Row) -> bool {
        loop {
            match (self.split(a), self.split(b)) {
                (Ok((x, a_rest)), Ok((y, b_rest))) if x.0 == y.0 => {
                    if !self.same_entry(x, y) {
                        return false;
                    }
                    (a, b) = (a_rest, b_rest);
                }
                (Ok(_), Ok(_)) => return self.same_reordered(a, b),
                (Err(a_tail), Err(b_tail)) => return a_tail == b_tail,
                _ => return false,
            }
        }
    }

    fn same_reordered<'t>(&'t self, a: &'t Row, b: &'t Row) -> bool {
        let ((a, a_tail), (b, b_tail)) = (self.entries(a), self.entries(b));
        a_tail == b_tail
            && a.len() == b.len()
            && a.into_iter()
                .zip(b)
                .all(|(x, y)| x.0 == y.0 && self.same_entry(x, y))
    }

    /// Whether two entries with one label hold the same.
    fn same_entry<'t>(&'t self, a: Entry<'t>, b: Entry<'t>) -> bool {
        a.1 == b.1 && (a.1 == ABSENT || self.same(a.2, b.2))
    }

    /// What `ty` is, once the variables it stands for are followed.
    fn bound<'t>(&'t self, mut ty: &'t Ty) -> &'t Ty {
        while let Ty::Var(v) = ty
            && let Some(bound) = self.store.subst.get(v)
        {
            ty = bound;
        }
        ty
    }

    /// The first entry of `row` read through the substitution and the row after it, or the
    /// variable the row ends in.
    fn split<'t>(&'t self, mut row: &'t Row) -> Result<(Entry<'t>, &'t Row), Option<TypeVar>> {
        loop {
            match row {
                Row::Empty => return Err(None),
                Row::Var(v) => match self.store.row_subst.get(v) {
                    Some(bound) => row = bound,
                    None => return Err(Some(*v)),
                },
                Row::Extend {
                    label, field, rest, ..
                } => return Ok(((label.as_str(), PRESENT, &**field), rest)),
                Row::Maybe {
                    label,
                    pres,
                    field,
                    rest,
                    ..
                } => return Ok(((label.as_str(), self.presence(*pres), &**field), rest)),
            }
        }
    }

    /// The entries of `row` by label, those with one label in the order they are in.
    fn entries<'t>(&'t self, mut row: &'t Row) -> Entries<'t> {
        let mut entries = Vec::new();
        let tail = loop {
            match self.split(row) {
                Ok((entry, rest)) => {
                    walked_one();
                    entries.push(entry);
                    row = rest;
                }
                Err(tail) => break tail,
            }
        };
        entries.sort_by_key(|(label, ..)| *label);
        (entries, tail)
    }

    fn mention(&mut self, known: &Known) {
        if let Some(mentions) = &known.mentions {
            self.mentions.extend(mentions.iter());
        }
    }

    fn presence(&self, pres: TypeVar) -> Ty {
        resolve(self.store, self.caches, &Ty::Var(pres))
    }

    fn ty(&mut self, ty: &Ty, depth: usize) -> Option<Size> {
        (depth <= self.budget.levels).then_some(())?;
        let mut size = match ty {
            Ty::Var(v) => {
                if let Some(known) = self.sizes.vars.get(v).cloned() {
                    self.mention(&known);
                    return self.within(known.size.followed(), depth);
                }
                let Some(bound) = self.store.subst.get(v) else {
                    return Some(Size::leaf(v));
                };
                let from = self.mentions.len();
                let size = self.ty(bound, depth + 1)?;
                if size.written >= WORTH_REMEMBERING {
                    let mentions = self.mentions_since(from);
                    self.sizes.vars.insert(*v, Known { size, mentions });
                }
                return self.within(size.followed(), depth);
            }
            Ty::Rec(binder, _) => Size::leaf((std::mem::discriminant(ty), binder)),
            Ty::Foreign(name) => Size::leaf(name),
            _ => Size::leaf(std::mem::discriminant(ty)),
        };
        match ty {
            Ty::Func(args, ret) => {
                for part in args.iter().chain(std::iter::once(&**ret)) {
                    size.over(self.ty(part, depth + 1)?);
                }
            }
            Ty::Record(row) | Ty::Variant(row) => size.over(self.row(row, depth + 1)?),
            Ty::Rec(binder, body) => size.over(self.body(*binder, body, depth + 1)?),
            _ => {}
        }
        self.within(size, depth)
    }

    fn row(&mut self, row: &Row, depth: usize) -> Option<Size> {
        (depth <= self.budget.levels).then_some(())?;
        let (label, presence, field, rest) = match row {
            Row::Empty => return Some(Size::leaf(())),
            Row::Var(v) => {
                if let Some(known) = self.sizes.row_vars.get(v).cloned() {
                    self.mention(&known);
                    return self.within(known.size.followed(), depth);
                }
                let Some(bound) = self.store.row_subst.get(v) else {
                    return Some(Size::leaf(v));
                };
                let from = self.mentions.len();
                let size = self.row(bound, depth + 1)?;
                if size.written >= WORTH_REMEMBERING {
                    let mentions = self.mentions_since(from);
                    self.sizes.row_vars.insert(*v, Known { size, mentions });
                }
                return self.within(size.followed(), depth);
            }
            Row::Extend {
                label, field, rest, ..
            } => (label, PRESENT, field, rest),
            Row::Maybe {
                label,
                pres,
                field,
                rest,
                ..
            } => (label, self.presence(*pres), field, rest),
        };
        let mut size = Size::leaf((label, &presence));
        // An absent entry is no part of the type, and the loop cut leaves its
        // field pointing back at the row it was cut from.
        if presence != ABSENT {
            size.over(self.ty(field, depth + 1)?);
        }
        size.before(self.row(rest, depth + 1)?);
        self.within(size, depth)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn knots_run_out_after_the_limit() {
        let mut knots = Knots::default();
        for _ in 0..MAX_KNOTS_PER_UNIFY {
            assert!(knots.spend().is_some());
        }
        assert!(knots.spend().is_none());
        knots.reset();
        assert!(knots.spend().is_some());
    }

    #[test]
    fn assumed_finds_a_pair_by_equality_not_by_hash() {
        let mut assumed = Assumed::default();
        assert!(assumed.insert(7, &1, &2));
        assert!(!assumed.insert(7, &1, &2));
        assert!(assumed.insert(7, &2, &1), "same hash, different pair");
        assert!(assumed.insert(3, &1, &2), "same pair, different hash");
        assert_eq!(assumed.len(), 3);
        assumed.clear();
        assert!(assumed.is_empty());
        assert!(assumed.insert(7, &1, &2));
    }

    /// A record of `fields` fields called `name0`, `name1`, ... that hold `field`.
    fn record(name: &str, fields: usize, field: &Ty) -> Row {
        (0..fields).fold(Row::Empty, |rest, i| Row::Extend {
            label: format!("{name}{i}"),
            field: Arc::new(field.clone()),
            method: Arc::new(crate::types::ty::PLAIN),
            at: Default::default(),
            rest: Arc::new(rest),
        })
    }

    fn fits(ty: &Ty) -> bool {
        let (store, caches) = (Store::default(), Caches::default());
        Budget::for_type().fits(&store, &caches, ty, &mut Measured::default())
    }

    #[test]
    fn copies_of_a_recursive_body_are_charged_once() {
        let copy = || Ty::Rec(1, Arc::new(Ty::Record(record("a", 300, &Ty::Var(1)))));
        assert!(fits(&Ty::func((0..40).map(|_| copy()).collect(), Ty::Int)));
    }

    #[test]
    fn different_bodies_under_one_binder_are_each_charged() {
        let body = |i: usize| {
            let name = format!("b{i}_");
            Ty::Rec(1, Arc::new(Ty::Record(record(&name, 300, &Ty::Var(1)))))
        };
        assert!(fits(&Ty::func((0..4).map(body).collect(), Ty::Int)));
        assert!(!fits(&Ty::func((0..40).map(body).collect(), Ty::Int)));
    }

    #[test]
    fn a_body_with_its_fields_in_another_order_or_behind_a_variable_is_the_same_body() {
        let filler = |count| record("a", count, &Ty::Var(1));
        let entry = |label: &str, field: Ty, rest: Row| Row::Extend {
            label: label.into(),
            field: Arc::new(field),
            method: Arc::new(crate::types::ty::PLAIN),
            at: Default::default(),
            rest: Arc::new(rest),
        };
        let rec = |row| Ty::Rec(1, Arc::new(Ty::Record(row)));
        let one = rec(entry("x", Ty::Int, entry("y", Ty::Str, filler(300))));
        let other = rec(entry("y", Ty::Str, entry("x", Ty::Int, filler(300))));
        let swapped = rec(entry("x", Ty::Str, entry("y", Ty::Int, filler(300))));
        let behind = rec(entry("x", Ty::Var(9), entry("y", Ty::Str, filler(300))));
        let mut store = Store::default();
        store.subst.insert(9, std::rc::Rc::new(Ty::Int));
        let (caches, budget) = (Caches::default(), Budget::for_type());
        let mut sizes = Sizes::default();
        let mut extent = Extent::new(&store, &caches, &budget, &mut sizes);
        let all = Ty::func(vec![one, other, behind], Ty::Int);
        assert!(extent.fits(&all));
        assert_eq!(extent.sizes.distinct.len(), 1);
        assert!(extent.fits(&swapped));
        assert_eq!(extent.sizes.distinct.len(), 2);
    }

    #[test]
    fn two_bodies_with_one_print_are_told_apart_by_their_content() {
        let body = |name| Arc::new(Ty::Record(record(name, 30, &Ty::Var(1))));
        let (store, caches) = (Store::default(), Caches::default());
        let budget = Budget::for_type();
        let mut sizes = Sizes::default();
        let mut extent = Extent::new(&store, &caches, &budget, &mut sizes);
        let size = Size::leaf(0);
        let mut place = |body| extent.distinct(1, &body, size, None);
        let first = place(body("a"));
        assert_ne!(place(body("b")), first);
        assert_eq!(place(body("a")), first);
    }

    /// A row of `entries`, the first outermost, ending in `tail`.
    fn row_of(entries: &[(&str, Option<TypeVar>, Ty)], tail: Row) -> Row {
        entries
            .iter()
            .rev()
            .fold(tail, |rest, (label, pres, field)| {
                let (label, field) = (label.to_string(), Arc::new(field.clone()));
                let method = Arc::new(crate::types::ty::PLAIN);
                let rest = Arc::new(rest);
                match *pres {
                    Some(pres) => Row::Maybe {
                        label,
                        pres,
                        field,
                        method,
                        rest,
                    },
                    None => Row::Extend {
                        label,
                        field,
                        method,
                        at: Default::default(),
                        rest,
                    },
                }
            })
    }

    #[test]
    fn rows_read_side_by_side_answer_as_sorted_rows_do() {
        let entry = |label, field| (label, None, field);
        let (x, y) = (entry("x", Ty::Int), entry("y", Ty::Str));
        let (x2, z) = (entry("x", Ty::Str), entry("z", Ty::Int));
        // Presence variable 7 ends absent, so its field is no part of the row.
        let (gone, gone_other) = (("g", Some(7), Ty::Int), ("g", Some(7), Ty::Str));
        let entries = [
            vec![],
            vec![x.clone()],
            vec![x.clone(), y.clone()],
            vec![y.clone(), x.clone()],
            vec![x.clone(), y.clone(), z.clone()],
            vec![x.clone(), z.clone(), y.clone()],
            vec![x.clone(), x2.clone(), y.clone()],
            vec![x.clone(), y.clone(), x2.clone()],
            vec![x2.clone(), x.clone(), y.clone()],
            vec![x.clone(), gone, y.clone()],
            vec![x.clone(), gone_other, y.clone()],
        ];
        let mut store = Store::default();
        store.subst.insert(7, std::rc::Rc::new(ABSENT));
        store
            .row_subst
            .insert(9, std::rc::Rc::new(row_of(&[z], Row::Empty)));
        let (caches, budget) = (Caches::default(), Budget::for_type());
        let mut sizes = Sizes::default();
        let extent = Extent::new(&store, &caches, &budget, &mut sizes);
        let rows: Vec<Row> = entries
            .iter()
            .flat_map(|entries| {
                [Row::Empty, Row::Var(8), Row::Var(9)].map(|tail| row_of(entries, tail))
            })
            .collect();
        let mut alike = 0;
        for a in &rows {
            for b in &rows {
                let sorted = extent.same_reordered(a, b);
                assert_eq!(extent.same_row(a, b), sorted, "{a:?} {b:?}");
                alike += usize::from(sorted);
            }
        }
        assert!(alike > rows.len() && alike < rows.len() * rows.len());
    }

    #[cfg(debug_assertions)]
    #[test]
    fn copies_in_one_order_are_compared_without_sorting_their_entries() {
        let (store, caches) = (Store::default(), Caches::default());
        let budget = Budget::for_type();
        let mut sizes = Sizes::default();
        let extent = Extent::new(&store, &caches, &budget, &mut sizes);
        let sorted_entries = |a: &Row, b: &Row| {
            let stats = crate::stats::Stats::default();
            stats.step_walked();
            let before = stats.steps();
            assert!(extent.same_row(a, b));
            stats.step_walked();
            stats.steps() - before
        };
        let shared = record("a", 30, &Ty::Int);
        let swapped = |first, second| {
            row_of(
                &[(first, None, Ty::Int), (second, None, Ty::Int)],
                shared.clone(),
            )
        };
        assert_eq!(sorted_entries(&shared, &record("a", 30, &Ty::Int)), 0);
        // From the first label that differs, both rows are sorted.
        assert_eq!(sorted_entries(&swapped("x", "y"), &swapped("y", "x")), 64);
    }

    #[test]
    fn a_type_small_as_a_graph_is_refused_once_it_is_too_large_written_out() {
        let nested = |levels| {
            (0..levels).fold(Ty::Int, |inner, binder| {
                Ty::Rec(binder, Arc::new(Ty::Record(record("a", 30, &inner))))
            })
        };
        assert!(fits(&nested(4)));
        assert!(!fits(&nested(6)));
    }

    #[test]
    fn the_unfolding_budget_is_wider_than_the_type_budget() {
        let (ty, unfolding) = (Budget::for_type(), Budget::for_unfolding());
        assert!(ty.terms < unfolding.terms && ty.levels < unfolding.levels);
    }
}
