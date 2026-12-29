//! Structural operations on types and rows: free variables, substitution, folding and unfolding
//! of recursive types, and walking a row's entries.

use super::shapes::Shapes;
use super::ty::{METHOD, Row, Ty, TypeVar};
use crate::budget::{MAX_TYPE_TERMS, WORTH_REMEMBERING};
use crate::stats::walked_one;
use crate::unifier::{FoldHasher, IdMap, IdSet, pair_hash};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::sync::Arc;

/// What a walk found at each recursive body, by the body's address: a type is a graph whose
/// bodies are shared, and a walk visits each once. The type being walked keeps the bodies alive.
type PerBody<T> = IdMap<*const Ty, T>;
type Visited = IdSet<*const Ty>;
/// Pairs of bodies a comparison has begun. It stops at the first difference, so a pair met again
/// has not differed.
type SamePairs = HashSet<(*const Ty, *const Ty), BuildHasherDefault<FoldHasher>>;

/// The pairs of types a walk over two recursive types has met. A pair is filed under a hash of
/// its top levels and found by equality, which for two mentions of a shared body is one
/// comparison of addresses, so noting a pair does not cost its size.
#[derive(Default)]
pub struct TypePairs(IdMap<u64, Vec<(Ty, Ty)>>);

impl TypePairs {
    /// Note the pair, and whether it was new.
    pub fn insert(&mut self, a: &Ty, b: &Ty) -> bool {
        let met = self.0.entry(pair_hash(a, b)).or_default();
        if met.iter().any(|(x, y)| x == a && y == b) {
            return false;
        }
        met.push((a.clone(), b.clone()));
        true
    }
}

/// How many recursive types [`Ty::into_folded`] may try against its parts, for each part it
/// scans, before it numbers the parts and the types by content instead. Searching costs less
/// where a part has few recursive types inside it. Where it has many, mostly copies of one
/// another, the searches grow with the square of the type.
const SEARCHES_PER_PART: usize = 4;
/// Searches a small type may make whatever its parts.
const SEARCHES_FREE: usize = 1024;

/// The recursive types met by a scan of a type, each distinct one once.
#[derive(Default)]
struct Recs<'a> {
    met: Vec<Met<'a>>,
    /// The place in `met` of each binder and body.
    places: HashMap<(TypeVar, *const Ty), usize, BuildHasherDefault<FoldHasher>>,
    /// The mentions the terms being scanned hold outside any `Rec` inside them.
    open: Vec<usize>,
    searches: usize,
    /// The mentions of each large part of a large type, by the part's address. A type's parts are
    /// shared, and a scan of the tree they write out would double with each level of sharing.
    scanned: PerBody<Vec<usize>>,
    visits: usize,
    /// The `Rec`s the searches have reached.
    searched: usize,
}

struct Met<'a> {
    rec: &'a Ty,
    /// The `Rec`s its body holds outside any other.
    inside: Vec<usize>,
    /// The last search that reached it.
    reached: usize,
}

impl<'a> Recs<'a> {
    /// Whether some sub-term of `ty` is the unfolding of a `Rec` inside that sub-term, in a part
    /// not scanned before.
    fn scan(&mut self, ty: &'a Ty) -> bool {
        if self.too_costly() {
            return false;
        }
        let part: *const Ty = ty;
        if matches!(ty, Ty::Func(..) | Ty::Record(_) | Ty::Variant(_))
            && let Some(mentions) = self.scanned.get(&part)
        {
            self.open.extend(mentions);
            return false;
        }
        let below = self.open.len();
        let visited = self.visits;
        self.visits += 1;
        let mut folds = false;
        if let Ty::Rec(binder, body) = ty {
            let key = (*binder, Arc::as_ptr(body));
            let place = match self.places.get(&key) {
                Some(&place) => place,
                None => {
                    folds = self.scan(body);
                    let mut inside = self.open.split_off(below);
                    inside.sort_unstable();
                    inside.dedup();
                    self.met.push(Met {
                        rec: ty,
                        inside,
                        reached: 0,
                    });
                    self.places.insert(key, self.met.len() - 1);
                    self.met.len() - 1
                }
            };
            self.open.push(place);
            return folds;
        }
        ty.for_each_child(|child| folds |= self.scan(child));
        folds = folds || self.any_unfolds_to(below, ty);
        if self.visits > MAX_TYPE_TERMS && self.visits - visited >= WORTH_REMEMBERING {
            let mut mentions = self.open.split_off(below);
            mentions.sort_unstable();
            mentions.dedup();
            self.open.extend(&mentions);
            self.scanned.insert(part, mentions);
        }
        folds
    }

    /// Whether the scan gave up on searching.
    fn too_costly(&self) -> bool {
        self.searched > SEARCHES_FREE + SEARCHES_PER_PART * self.visits
    }

    /// Whether `ty`, whose mentions are `open[below..]`, is the unfolding of a `Rec` inside it.
    fn any_unfolds_to(&mut self, below: usize, ty: &Ty) -> bool {
        if below == self.open.len() {
            return false;
        }
        self.searches += 1;
        (below..self.open.len()).any(|at| self.reaches_unfolding(self.open[at], ty))
    }

    /// Whether `ty` is the unfolding of the `Rec` at `place` or of one inside it that this search
    /// has not reached.
    fn reaches_unfolding(&mut self, place: usize, ty: &Ty) -> bool {
        let met = &mut self.met[place];
        if std::mem::replace(&mut met.reached, self.searches) == self.searches {
            return false;
        }
        walked_one();
        self.searched += 1;
        let rec = met.rec;
        if let Ty::Rec(_, body) = rec
            && body.has_head_of(ty)
            && rec.unfolds_to(ty)
        {
            return true;
        }
        (0..self.met[place].inside.len())
            .any(|at| self.reaches_unfolding(self.met[place].inside[at], ty))
    }

    /// The [`Ty::head_key`] of each body.
    fn heads(&self) -> IdSet<u64> {
        let bodies = self.met.iter().filter_map(|met| match met.rec {
            Ty::Rec(_, body) => Some(body.head_key()),
            _ => None,
        });
        bodies.collect()
    }
}

impl Row {
    fn find_plain_func(&self, seen: &mut Visited) -> Option<&Ty> {
        match self {
            Row::Empty | Row::Var(_) => None,
            Row::Extend {
                field,
                method,
                rest,
                ..
            }
            | Row::Maybe {
                field,
                method,
                rest,
                ..
            } => (**method != METHOD)
                .then(|| field.find_plain_func_in(seen))
                .flatten()
                .or_else(|| rest.find_plain_func(seen)),
        }
    }
}

impl Ty {
    pub fn func(args: Vec<Ty>, ret: Ty) -> Ty {
        Ty::Func(args, Arc::new(ret))
    }

    /// Feed `state` the top `depth` levels of this type: equal types feed the
    /// same bytes, and the cost does not grow with the size of the type, which
    /// hashing the whole of a large receiver type would.
    pub fn fingerprint<H: Hasher>(&self, state: &mut H, depth: usize) {
        std::mem::discriminant(self).hash(state);
        let Some(depth) = depth.checked_sub(1) else {
            return;
        };
        match self {
            Ty::Var(v) => v.hash(state),
            Ty::Func(args, ret) => {
                args.len().hash(state);
                args.iter().for_each(|a| a.fingerprint(state, depth));
                ret.fingerprint(state, depth);
            }
            Ty::Record(row) | Ty::Variant(row) => row.fingerprint(state, depth),
            Ty::Rec(binder, body) => {
                binder.hash(state);
                body.fingerprint(state, depth);
            }
            Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_) => {}
        }
    }

    /// The free variables of this type (type and row variables alike), in
    /// ascending order.
    pub fn free_vars(&self, out: &mut BTreeSet<TypeVar>) {
        self.free_vars_in(out, &mut PerBody::default());
    }

    fn free_vars_in(&self, out: &mut BTreeSet<TypeVar>, known: &mut PerBody<BTreeSet<TypeVar>>) {
        match self {
            Ty::Var(v) => {
                out.insert(*v);
            }
            Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_) => {}
            Ty::Func(args, ret) => {
                for a in args {
                    a.free_vars_in(out, known);
                }
                ret.free_vars_in(out, known);
            }
            Ty::Record(row) | Ty::Variant(row) => row.free_vars_in(out, known),
            Ty::Rec(binder, body) => {
                let key = Arc::as_ptr(body);
                if let Some(inner) = known.get(&key) {
                    out.extend(inner.iter().filter(|v| *v != binder));
                    return;
                }
                let mut inner = BTreeSet::new();
                body.free_vars_in(&mut inner, known);
                out.extend(inner.iter().filter(|v| *v != binder));
                known.insert(key, inner);
            }
        }
    }

    /// The binder of every `Rec` in this type, a shared one once.
    pub fn rec_binders(&self, out: &mut Vec<TypeVar>) {
        self.rec_binders_in(out, &mut Visited::default());
    }

    fn rec_binders_in(&self, out: &mut Vec<TypeVar>, seen: &mut Visited) {
        if let Ty::Rec(binder, body) = self {
            if !seen.insert(Arc::as_ptr(body)) {
                return;
            }
            out.push(*binder);
        }
        self.for_each_child(|child| child.rec_binders_in(out, seen));
    }

    /// Whether a `Rec` occurs anywhere in this type.
    pub fn is_recursive(&self) -> bool {
        matches!(self, Ty::Rec(..)) || self.children().into_iter().any(Ty::is_recursive)
    }

    /// The first function type in this type, looking inside records, variant
    /// payloads and recursive bodies, but not at a record field flagged
    /// [`METHOD`]: the model may hold those.
    pub fn find_plain_func(&self) -> Option<&Ty> {
        self.find_plain_func_in(&mut Visited::default())
    }

    fn find_plain_func_in(&self, seen: &mut Visited) -> Option<&Ty> {
        match self {
            Ty::Func(..) => Some(self),
            Ty::Record(row) | Ty::Variant(row) => row.find_plain_func(seen),
            Ty::Rec(_, body) => seen
                .insert(Arc::as_ptr(body))
                .then(|| body.find_plain_func_in(seen))
                .flatten(),
            Ty::Var(_) | Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_) => {
                None
            }
        }
    }

    /// The types directly inside this one.
    fn children(&self) -> Vec<&Ty> {
        match self {
            Ty::Func(args, ret) => args.iter().chain(std::iter::once(&**ret)).collect(),
            Ty::Record(row) | Ty::Variant(row) => row.fields().collect(),
            Ty::Rec(_, body) => vec![body],
            Ty::Var(_) | Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_) => {
                Vec::new()
            }
        }
    }

    /// [`Self::children`] without collecting them.
    fn for_each_child<'a>(&'a self, mut f: impl FnMut(&'a Ty)) {
        match self {
            Ty::Func(args, ret) => {
                args.iter().for_each(&mut f);
                f(ret);
            }
            Ty::Record(row) | Ty::Variant(row) => row.fields().for_each(f),
            Ty::Rec(_, body) => f(body),
            Ty::Var(_) | Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_) => {}
        }
    }

    pub fn map_children(&self, f: &impl Fn(&Ty) -> Ty) -> Ty {
        match self {
            Ty::Func(args, ret) => Ty::Func(args.iter().map(f).collect(), Arc::new(f(ret))),
            Ty::Record(row) => Ty::Record(row.map_fields(f)),
            Ty::Variant(row) => Ty::Variant(row.map_fields(f)),
            Ty::Rec(binder, body) => Ty::Rec(*binder, Arc::new(f(body))),
            Ty::Var(_) | Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_) => {
                self.clone()
            }
        }
    }

    /// This type with each outermost part `new` answers for replaced by the answer. A recursive
    /// body in which nothing is replaced stays shared with this type.
    pub fn replacing(&self, new: &impl Fn(&Ty) -> Option<Ty>) -> Ty {
        self.replacing_in(new, &RefCell::default())
    }

    fn replacing_in(
        &self,
        new: &impl Fn(&Ty) -> Option<Ty>,
        done: &RefCell<PerBody<Arc<Ty>>>,
    ) -> Ty {
        if let Some(answer) = new(self) {
            return answer;
        }
        let Ty::Rec(binder, body) = self else {
            return self.map_children(&|part| part.replacing_in(new, done));
        };
        let known = done.borrow().get(&Arc::as_ptr(body)).cloned();
        let body = known.unwrap_or_else(|| {
            let replaced = body.replacing_in(new, done);
            let kept = if replaced == **body {
                Arc::clone(body)
            } else {
                Arc::new(replaced)
            };
            done.borrow_mut()
                .insert(Arc::as_ptr(body), Arc::clone(&kept));
            kept
        });
        Ty::Rec(*binder, body)
    }

    /// Replace the free occurrences of `Var(var)` with `with`.
    pub fn substitute(&self, var: TypeVar, with: &Ty) -> Ty {
        self.substituted(var, with, &mut PerBody::default())
            .unwrap_or_else(|| self.clone())
    }

    /// [`Self::substitute`], or `None` when `var` does not occur free, so a
    /// part with no mention is shared with the original instead of rebuilt.
    fn substituted(
        &self,
        var: TypeVar,
        with: &Ty,
        done: &mut PerBody<Option<Arc<Ty>>>,
    ) -> Option<Ty> {
        match self {
            Ty::Var(v) if *v == var => Some(with.clone()),
            Ty::Rec(binder, _) if *binder == var => None,
            Ty::Func(args, ret) => {
                let new_args: Vec<Option<Ty>> = args
                    .iter()
                    .map(|a| a.substituted(var, with, done))
                    .collect();
                let new_ret = ret.substituted(var, with, done);
                if new_ret.is_none() && new_args.iter().all(Option::is_none) {
                    return None;
                }
                let args = args
                    .iter()
                    .zip(new_args)
                    .map(|(old, new)| new.unwrap_or_else(|| old.clone()))
                    .collect();
                Some(Ty::Func(
                    args,
                    new_ret.map_or_else(|| Arc::clone(ret), Arc::new),
                ))
            }
            Ty::Record(row) => row.substituted(var, with, done).map(Ty::Record),
            Ty::Variant(row) => row.substituted(var, with, done).map(Ty::Variant),
            Ty::Rec(binder, body) => {
                let key = Arc::as_ptr(body);
                let new = match done.get(&key) {
                    Some(known) => known.clone(),
                    None => {
                        let new = body.substituted(var, with, done).map(Arc::new);
                        done.insert(key, new.clone());
                        new
                    }
                };
                new.map(|body| Ty::Rec(*binder, body))
            }
            _ => None,
        }
    }

    /// One unfolding of a recursive type: `μv. B` becomes `B[v := μv. B]`.
    pub fn unfold(&self) -> Ty {
        match self {
            Ty::Rec(binder, body) => body.substitute(*binder, self),
            other => other.clone(),
        }
    }

    /// Whether `target` is one unfolding of this type, `self.unfold() == target`
    /// without building the unfolding.
    fn unfolds_to(&self, target: &Ty) -> bool {
        match self {
            Ty::Rec(binder, body) => {
                body.equals_with(*binder, self, target, &mut SamePairs::default())
            }
            _ => false,
        }
    }

    /// `self[var := with] == other`, without building the left side.
    fn equals_with(&self, var: TypeVar, with: &Ty, other: &Ty, same: &mut SamePairs) -> bool {
        match (self, other) {
            (Ty::Var(v), _) if *v == var => with == other,
            (Ty::Rec(binder, _), _) if *binder == var => self == other,
            (Ty::Func(a_args, a_ret), Ty::Func(b_args, b_ret)) => {
                a_args.len() == b_args.len()
                    && a_args
                        .iter()
                        .zip(b_args)
                        .all(|(a, b)| a.equals_with(var, with, b, same))
                    && a_ret.equals_with(var, with, b_ret, same)
            }
            (Ty::Record(a), Ty::Record(b)) | (Ty::Variant(a), Ty::Variant(b)) => {
                a.equals_with(var, with, b, same)
            }
            (Ty::Rec(a_binder, a_body), Ty::Rec(b_binder, b_body)) => {
                a_binder == b_binder
                    && (!same.insert((Arc::as_ptr(a_body), Arc::as_ptr(b_body)))
                        || a_body.equals_with(var, with, b_body, same))
            }
            _ => self == other,
        }
    }

    /// Unfold until the head is a constructor. A contractive type needs one
    /// unfolding per binder stacked at its head; a `Rec` still at the head after
    /// that is vacuous (`μv. v`) and stays folded.
    pub fn unfold_head(&self) -> Ty {
        let mut stacked = 0;
        let mut cursor = self;
        while let Ty::Rec(_, body) = cursor {
            stacked += 1;
            cursor = body;
        }
        let mut ty = self.clone();
        for _ in 0..=stacked {
            if !matches!(ty, Ty::Rec(..)) {
                break;
            }
            ty = ty.unfold();
        }
        ty
    }

    /// Re-fold every type that is the unfolding of a recursive type inside it,
    /// so a type reads `μl. [Empty, Link: {0: a, 1: l}]` rather than that
    /// unfolded once with the `μ` one level down.
    pub fn fold_rec(&self) -> Ty {
        self.clone().into_folded()
    }

    /// [`Self::fold_rec`], rebuilding the type only when something folds.
    pub fn into_folded(self) -> Ty {
        let mut recs = Recs::default();
        let mut below = false;
        self.for_each_child(|child| below |= recs.scan(child));
        if recs.too_costly() {
            return self.folded_by_numbers();
        }
        if below {
            return self.folded_throughout_by_head(&recs);
        }
        let folds = !matches!(self, Ty::Rec(..)) && recs.any_unfolds_to(0, &self);
        match folds {
            true => self.find_unfolding_to(&self).unwrap_or(self),
            false => self,
        }
    }

    /// [`Self::fold_rec_noting`], searching only for a part whose head is that of some `Rec`'s
    /// body: folding changes no head, so a part with another is no unfolding.
    fn folded_throughout_by_head(&self, recs: &Recs) -> Ty {
        let heads = recs.heads();
        let may_fold = |part: &Ty| heads.contains(&part.head_key());
        self.fold_rec_noting(&may_fold, &RefCell::default())
    }

    /// [`Self::into_folded`], knowing each part and each unfolding by number.
    fn folded_by_numbers(self) -> Ty {
        let mut shapes = Shapes::default();
        self.for_each_child(|child| {
            shapes.number(child);
        });
        if shapes.found {
            let shapes = RefCell::new(shapes);
            let may_fold = |part: &Ty| shapes.borrow_mut().is_unfolding(part);
            return self.fold_rec_noting(&may_fold, &RefCell::default());
        }
        let folds = !matches!(self, Ty::Rec(..)) && shapes.is_unfolding(&self);
        match folds {
            true => self.find_unfolding_to(&self).unwrap_or(self),
            false => self,
        }
    }

    /// Equal for any two types of which one [`Self::has_head_of`] the other.
    fn head_key(&self) -> u64 {
        let mut state = FoldHasher::default();
        std::mem::discriminant(self).hash(&mut state);
        match self {
            Ty::Func(args, _) => args.len().hash(&mut state),
            Ty::Record(row) | Ty::Variant(row) => {
                row.labels().for_each(|label| label.hash(&mut state));
                if let Row::Var(tail) = row.tail() {
                    tail.hash(&mut state);
                }
            }
            _ => {}
        }
        state.finish()
    }

    /// [`Self::fold_rec`], folding each body once. A part `may_fold` denies is no unfolding.
    fn fold_rec_noting(
        &self,
        may_fold: &dyn Fn(&Ty) -> bool,
        done: &RefCell<PerBody<Arc<Ty>>>,
    ) -> Ty {
        if let Ty::Rec(binder, body) = self {
            let known = done.borrow().get(&Arc::as_ptr(body)).cloned();
            let folded = known.unwrap_or_else(|| {
                let folded = Arc::new(body.fold_rec_noting(may_fold, done));
                done.borrow_mut()
                    .insert(Arc::as_ptr(body), Arc::clone(&folded));
                folded
            });
            return Ty::Rec(*binder, folded);
        }
        let folded = self.map_children(&|child| child.fold_rec_noting(may_fold, done));
        if may_fold(&folded)
            && let Some(rec) = folded.find_unfolding_to(&folded)
        {
            return rec;
        }
        folded
    }

    /// Whether this type and `other` start with the same constructor, over the
    /// same labels or arity: a cheap necessary condition for equality.
    fn has_head_of(&self, other: &Ty) -> bool {
        match (self, other) {
            (Ty::Record(a), Ty::Record(b)) | (Ty::Variant(a), Ty::Variant(b)) => {
                a.labels().eq(b.labels()) && a.tail() == b.tail()
            }
            (Ty::Func(a, _), Ty::Func(b, _)) => a.len() == b.len(),
            _ => std::mem::discriminant(self) == std::mem::discriminant(other),
        }
    }

    /// A `Rec` among this type's sub-terms whose unfolding is `target`.
    fn find_unfolding_to(&self, target: &Ty) -> Option<Ty> {
        self.find_unfolding_in(target, &mut Visited::default())
    }

    fn find_unfolding_in(&self, target: &Ty, seen: &mut Visited) -> Option<Ty> {
        for child in self.children() {
            if let Ty::Rec(_, body) = child {
                if !seen.insert(Arc::as_ptr(body)) {
                    continue;
                }
                if body.has_head_of(target) && child.unfolds_to(target) {
                    return Some(child.clone());
                }
            }
            if let Some(found) = child.find_unfolding_in(target, seen) {
                return Some(found);
            }
        }
        None
    }
}

impl Row {
    pub fn free_vars(&self, out: &mut BTreeSet<TypeVar>) {
        self.free_vars_in(out, &mut PerBody::default());
    }

    fn free_vars_in(&self, out: &mut BTreeSet<TypeVar>, known: &mut PerBody<BTreeSet<TypeVar>>) {
        match self {
            Row::Empty => {}
            Row::Var(v) => {
                out.insert(*v);
            }
            Row::Extend {
                field,
                method,
                rest,
                ..
            } => {
                field.free_vars_in(out, known);
                method.free_vars_in(out, known);
                rest.free_vars_in(out, known);
            }
            Row::Maybe {
                pres,
                field,
                method,
                rest,
                ..
            } => {
                out.insert(*pres);
                field.free_vars_in(out, known);
                method.free_vars_in(out, known);
                rest.free_vars_in(out, known);
            }
        }
    }

    /// [`Ty::fingerprint`] for a row: its first labels and what it ends in.
    fn fingerprint<H: Hasher>(&self, state: &mut H, depth: usize) {
        let mut cursor = self;
        for _ in 0..depth {
            std::mem::discriminant(cursor).hash(state);
            match cursor {
                Row::Extend { label, rest, .. } | Row::Maybe { label, rest, .. } => {
                    label.hash(state);
                    cursor = rest;
                }
                Row::Var(v) => return v.hash(state),
                Row::Empty => return,
            }
        }
    }

    /// What the row ends in: [`Row::Empty`] or a row variable.
    pub(super) fn tail(&self) -> &Row {
        match self {
            Row::Extend { rest, .. } | Row::Maybe { rest, .. } => rest.tail(),
            Row::Empty | Row::Var(_) => self,
        }
    }

    pub(super) fn labels(&self) -> impl Iterator<Item = &str> {
        let mut cursor = Some(self);
        std::iter::from_fn(move || match cursor? {
            Row::Extend { label, rest, .. } | Row::Maybe { label, rest, .. } => {
                cursor = Some(rest);
                Some(label.as_str())
            }
            Row::Empty | Row::Var(_) => None,
        })
    }

    /// The labelled fields of a closed row, in order; `None` when it is open
    /// or has a presence entry.
    pub fn closed_fields(&self) -> Option<Vec<(&str, &Ty)>> {
        let mut fields = Vec::new();
        let mut at = self;
        loop {
            match at {
                Row::Empty => return Some(fields),
                Row::Extend {
                    label, field, rest, ..
                } => {
                    fields.push((label.as_str(), &**field));
                    at = rest;
                }
                Row::Var(_) | Row::Maybe { .. } => return None,
            }
        }
    }

    pub fn fields(&self) -> impl Iterator<Item = &Ty> {
        let mut cursor = Some(self);
        std::iter::from_fn(move || match cursor? {
            Row::Extend { field, rest, .. } | Row::Maybe { field, rest, .. } => {
                cursor = Some(rest);
                Some(&**field)
            }
            Row::Empty | Row::Var(_) => None,
        })
    }

    /// `self[var := with] == other`, as [`Ty::equals_with`].
    fn equals_with(&self, var: TypeVar, with: &Ty, other: &Row, same: &mut SamePairs) -> bool {
        match (self, other) {
            (
                Row::Extend {
                    label: a_label,
                    field: a_field,
                    method: a_method,
                    rest: a_rest,
                    ..
                },
                Row::Extend {
                    label: b_label,
                    field: b_field,
                    method: b_method,
                    rest: b_rest,
                    ..
                },
            ) => {
                a_label == b_label
                    && a_field.equals_with(var, with, b_field, same)
                    && a_method.equals_with(var, with, b_method, same)
                    && a_rest.equals_with(var, with, b_rest, same)
            }
            (
                Row::Maybe {
                    label: a_label,
                    pres: a_pres,
                    field: a_field,
                    method: a_method,
                    rest: a_rest,
                },
                Row::Maybe {
                    label: b_label,
                    pres: b_pres,
                    field: b_field,
                    method: b_method,
                    rest: b_rest,
                },
            ) => {
                a_label == b_label
                    && a_pres == b_pres
                    && a_field.equals_with(var, with, b_field, same)
                    && a_method.equals_with(var, with, b_method, same)
                    && a_rest.equals_with(var, with, b_rest, same)
            }
            _ => self == other,
        }
    }

    /// [`Ty::substituted`] for the types in a row.
    fn substituted(
        &self,
        var: TypeVar,
        with: &Ty,
        done: &mut PerBody<Option<Arc<Ty>>>,
    ) -> Option<Row> {
        match self {
            Row::Extend {
                label,
                field,
                method,
                at,
                rest,
            } => {
                let (new_field, new_method, new_rest) = (
                    field.substituted(var, with, done),
                    method.substituted(var, with, done),
                    rest.substituted(var, with, done),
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
            } => {
                let (new_field, new_method, new_rest) = (
                    field.substituted(var, with, done),
                    method.substituted(var, with, done),
                    rest.substituted(var, with, done),
                );
                if new_field.is_none() && new_method.is_none() && new_rest.is_none() {
                    return None;
                }
                Some(Row::Maybe {
                    label: label.clone(),
                    pres: *pres,
                    field: new_field.map_or_else(|| Arc::clone(field), Arc::new),
                    method: new_method.map_or_else(|| Arc::clone(method), Arc::new),
                    rest: new_rest.map_or_else(|| Arc::clone(rest), Arc::new),
                })
            }
            Row::Empty | Row::Var(_) => None,
        }
    }

    fn map_fields(&self, f: &impl Fn(&Ty) -> Ty) -> Row {
        match self {
            Row::Extend {
                label,
                field,
                method,
                at,
                rest,
            } => Row::Extend {
                label: label.clone(),
                field: Arc::new(f(field)),
                method: Arc::new(f(method)),
                at: *at,
                rest: Arc::new(rest.map_fields(f)),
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
                field: Arc::new(f(field)),
                method: Arc::new(f(method)),
                rest: Arc::new(rest.map_fields(f)),
            },
            other => other.clone(),
        }
    }
}

pub fn field_of<'a>(row: &'a Row, label: &str) -> Option<&'a Ty> {
    match row {
        Row::Extend {
            label: l,
            field,
            rest,
            ..
        } => {
            if l == label {
                Some(field)
            } else {
                field_of(rest, label)
            }
        }
        Row::Maybe {
            label: l,
            field,
            rest,
            ..
        } => {
            if l == label {
                Some(field)
            } else {
                field_of(rest, label)
            }
        }
        Row::Var(_) | Row::Empty => None,
    }
}

pub fn subst_vars(ty: &Ty, mapping: &HashMap<TypeVar, TypeVar>) -> Ty {
    subst_vars_in(ty, mapping, &mut PerBody::default())
}

pub fn subst_row(row: &Row, mapping: &HashMap<TypeVar, TypeVar>) -> Row {
    subst_row_in(row, mapping, &mut PerBody::default())
}

fn subst_vars_in(ty: &Ty, mapping: &HashMap<TypeVar, TypeVar>, done: &mut PerBody<Arc<Ty>>) -> Ty {
    match ty {
        Ty::Var(v) => Ty::Var(mapping.get(v).copied().unwrap_or(*v)),
        Ty::Func(args, ret) => Ty::Func(
            args.iter()
                .map(|a| subst_vars_in(a, mapping, done))
                .collect(),
            Arc::new(subst_vars_in(ret, mapping, done)),
        ),
        Ty::Record(row) => Ty::Record(subst_row_in(row, mapping, done)),
        Ty::Variant(row) => Ty::Variant(subst_row_in(row, mapping, done)),
        Ty::Rec(binder, body) => {
            let key = Arc::as_ptr(body);
            let new = done.get(&key).cloned().unwrap_or_else(|| {
                let new = Arc::new(subst_vars_in(body, mapping, done));
                done.insert(key, Arc::clone(&new));
                new
            });
            Ty::Rec(mapping.get(binder).copied().unwrap_or(*binder), new)
        }
        other => other.clone(),
    }
}

fn subst_row_in(
    row: &Row,
    mapping: &HashMap<TypeVar, TypeVar>,
    done: &mut PerBody<Arc<Ty>>,
) -> Row {
    match row {
        Row::Empty => Row::Empty,
        Row::Var(v) => Row::Var(mapping.get(v).copied().unwrap_or(*v)),
        Row::Extend {
            label,
            field,
            method,
            at,
            rest,
        } => Row::Extend {
            label: label.clone(),
            field: Arc::new(subst_vars_in(field, mapping, done)),
            method: Arc::new(subst_vars_in(method, mapping, done)),
            at: *at,
            rest: Arc::new(subst_row_in(rest, mapping, done)),
        },
        Row::Maybe {
            label,
            pres,
            field,
            method,
            rest,
        } => Row::Maybe {
            label: label.clone(),
            pres: mapping.get(pres).copied().unwrap_or(*pres),
            field: Arc::new(subst_vars_in(field, mapping, done)),
            method: Arc::new(subst_vars_in(method, mapping, done)),
            rest: Arc::new(subst_row_in(rest, mapping, done)),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::ty::{Group, PLAIN};

    /// Folding without the shortcuts of [`Ty::into_folded`].
    fn folded_throughout(ty: &Ty) -> Ty {
        let mut recs = Recs::default();
        recs.scan(ty);
        ty.folded_throughout_by_head(&recs)
    }

    #[test]
    fn substituting_shares_the_parts_that_do_not_mention_the_variable() {
        let untouched = Ty::Record(Row::of([("n".to_string(), Ty::Int)]));
        let ty = Ty::Record(Row::of([
            ("a".to_string(), untouched.clone()),
            ("b".to_string(), Ty::Var(1)),
        ]));
        let replaced = ty.substitute(1, &Ty::Bool);
        let (
            Ty::Record(Row::Extend {
                field: kept, rest, ..
            }),
            Ty::Record(Row::Extend { field: old, .. }),
        ) = (&replaced, &ty)
        else {
            panic!("a record stays a record");
        };
        assert!(Arc::ptr_eq(kept, old));
        assert_eq!(
            replaced,
            Ty::Record(Row::of([
                ("a".to_string(), untouched),
                ("b".to_string(), Ty::Bool),
            ]))
        );
        assert_ne!(**rest, Row::Empty);
        assert_eq!(ty.substitute(2, &Ty::Bool), ty);
    }

    #[test]
    fn equal_types_have_equal_fingerprints() {
        let print = |ty: &Ty| {
            let mut hasher = std::hash::DefaultHasher::new();
            ty.fingerprint(&mut hasher, 8);
            hasher.finish()
        };
        let build = || {
            Ty::Rec(
                3,
                Arc::new(Ty::Record(Row::of([
                    ("x".to_string(), Ty::Int),
                    ("f".to_string(), Ty::func(vec![Ty::Var(3)], Ty::Var(3))),
                ]))),
            )
        };
        assert_eq!(print(&build()), print(&build()));
        assert_ne!(print(&build()), print(&Ty::Int));
    }

    #[test]
    fn a_group_parameter_is_replaced_at_each_instantiation() {
        let group = Group {
            name: "List".to_string(),
            tags: vec![
                ("Nil".to_string(), Ty::Unit),
                (
                    "Cons".to_string(),
                    Ty::Record(Row::of([
                        ("0".to_string(), Ty::Var(Group::param(0))),
                        ("1".to_string(), Ty::Var(Group::SELF)),
                    ])),
                ),
            ],
            recursive: true,
            params: 1,
        };
        let (first, second) = (
            group.instantiate_with(1, &[2]),
            group.instantiate_with(3, &[4]),
        );
        assert_eq!(first.to_string(), "μt1. [Nil, Cons: {0: t2, 1: t1}]");
        assert_ne!(first, second);
    }

    fn variant(tags: &[(&str, Ty)], tail: Row) -> Ty {
        let row = tags
            .iter()
            .rev()
            .fold(tail, |rest, (label, field)| Row::Extend {
                at: Default::default(),
                label: label.to_string(),
                field: Arc::new(field.clone()),
                method: Arc::new(PLAIN),
                rest: Arc::new(rest),
            });
        Ty::Variant(row)
    }

    fn list(binder: TypeVar) -> Ty {
        let link = Ty::Record(Row::Extend {
            at: Default::default(),
            label: "0".into(),
            field: Arc::new(Ty::Int),
            method: Arc::new(PLAIN),
            rest: Arc::new(Row::Extend {
                at: Default::default(),
                label: "1".into(),
                field: Arc::new(Ty::Var(binder)),
                method: Arc::new(PLAIN),
                rest: Arc::new(Row::Empty),
            }),
        });
        let body = variant(&[("Empty", Ty::Unit), ("Link", link)], Row::Empty);
        Ty::Rec(binder, Arc::new(body))
    }

    fn free(ty: &Ty) -> Vec<TypeVar> {
        let mut out = BTreeSet::new();
        ty.free_vars(&mut out);
        out.into_iter().collect()
    }

    #[test]
    fn a_recursive_type_prints_its_binder() {
        assert_eq!(
            list(7).to_string(),
            "μt7. [Empty, Link: {0: Number, 1: t7}]"
        );
        let func = Ty::func(vec![list(7)], list(8));
        assert_eq!(
            func.to_string(),
            "(μt7. [Empty, Link: {0: Number, 1: t7}]) -> μt8. [Empty, Link: {0: Number, 1: t8}]"
        );
    }

    #[test]
    fn degenerate_recursive_types_print_and_unfold_without_looping() {
        let vacuous = Ty::Rec(0, Arc::new(Ty::Int));
        assert_eq!(vacuous.to_string(), "μt0. Number");
        assert_eq!(vacuous.unfold_head(), Ty::Int);

        let empty = Ty::Rec(0, Arc::new(Ty::Variant(Row::Empty)));
        assert_eq!(empty.to_string(), "μt0. []");
        assert_eq!(empty.unfold_head(), Ty::Variant(Row::Empty));

        let bare = Ty::Rec(0, Arc::new(Ty::Var(0)));
        assert_eq!(bare.to_string(), "μt0. t0");
        assert_eq!(bare.unfold_head(), bare);

        let stacked = Ty::Rec(0, Arc::new(Ty::Rec(1, Arc::new(Ty::Var(0)))));
        assert!(matches!(stacked.unfold_head(), Ty::Rec(..)));
        assert_eq!(stacked.fold_rec().to_string(), stacked.to_string());
    }

    #[test]
    fn unfolding_exposes_the_constructor_and_keeps_the_back_edge() {
        let unfolded = list(3).unfold_head();
        assert_eq!(
            unfolded.to_string(),
            "[Empty, Link: {0: Number, 1: μt3. [Empty, Link: {0: Number, 1: t3}]}]"
        );
        assert_eq!(unfolded.fold_rec(), list(3));
    }

    #[test]
    fn folding_leaves_a_type_with_nothing_to_fold_alone() {
        let plain = Ty::func(vec![Ty::Int], variant(&[("A", Ty::Unit)], Row::Var(1)));
        assert_eq!(plain.fold_rec(), plain);
        assert_eq!(list(3).fold_rec(), list(3));
    }

    #[test]
    fn the_binder_is_not_a_free_variable() {
        assert_eq!(free(&list(5)), Vec::<TypeVar>::new());
        let open = Ty::Rec(5, Arc::new(variant(&[("Link", Ty::Var(5))], Row::Var(9))));
        assert_eq!(free(&open), vec![9]);
        let outside = Ty::func(vec![Ty::Var(5)], list(5));
        assert_eq!(free(&outside), vec![5]);
    }

    #[test]
    fn substitution_stops_at_a_rebinding() {
        let inner = list(5);
        assert_eq!(inner.substitute(5, &Ty::Bool), inner);
        let outside = Ty::func(vec![Ty::Var(5)], list(5));
        assert_eq!(
            outside.substitute(5, &Ty::Bool),
            Ty::func(vec![Ty::Bool], list(5))
        );
    }

    /// `μs. {x: Int | ρ9, m0: s -> s, m1: s -> s}`, a receiver's type.
    fn receiver(binder: TypeVar) -> Ty {
        let method = Ty::func(vec![Ty::Var(binder)], Ty::Var(binder));
        let row = ["m1", "m0"].into_iter().fold(
            Row::Extend {
                label: "x".into(),
                field: Arc::new(Ty::Int),
                method: Arc::new(PLAIN),
                at: Default::default(),
                rest: Arc::new(Row::Var(9)),
            },
            |rest, label| Row::Extend {
                label: label.into(),
                field: Arc::new(method.clone()),
                method: Arc::new(METHOD),
                at: Default::default(),
                rest: Arc::new(rest),
            },
        );
        Ty::Rec(binder, Arc::new(Ty::Record(row)))
    }

    #[test]
    fn unfolds_to_agrees_with_building_the_unfolding() {
        for rec in [list(3), receiver(7), Ty::Rec(1, Arc::new(Ty::Var(1)))] {
            assert!(rec.unfolds_to(&rec.unfold()), "{rec}");
            assert!(!rec.unfolds_to(&Ty::Int), "{rec}");
        }
        assert!(!list(3).unfolds_to(&list(4).unfold()));
        assert!(!receiver(7).unfolds_to(&receiver(7)));
        let stacked = Ty::Rec(0, Arc::new(Ty::Rec(1, Arc::new(Ty::Var(0)))));
        assert!(stacked.unfolds_to(&stacked.unfold()));
    }

    #[test]
    fn a_record_that_is_its_own_unfolding_folds_to_the_recursive_type() {
        let rec = receiver(7);
        let unfolded = rec.unfold();
        assert_ne!(unfolded, rec);
        assert_eq!(unfolded.clone().into_folded(), rec);
        assert_eq!(folded_throughout(&unfolded), rec);
    }

    #[test]
    fn folding_inside_a_type_agrees_with_folding_everywhere() {
        let rec = receiver(7);
        for ty in [
            Ty::func(vec![rec.unfold()], rec.unfold()),
            Ty::func(vec![Ty::Int], rec.unfold()),
            Ty::func(vec![list(3).unfold_head()], Ty::Int),
            list(3).unfold_head(),
        ] {
            assert_eq!(ty.clone().into_folded(), folded_throughout(&ty), "{ty}");
        }
    }

    /// Folding by its definition: every sub-term, innermost first, becomes the first `Rec` inside
    /// it that unfolds to it.
    fn folded_by_definition(ty: &Ty) -> Ty {
        fn first_unfolding_to(within: &Ty, target: &Ty) -> Option<Ty> {
            within.children().into_iter().find_map(|child| {
                let unfolds = matches!(child, Ty::Rec(..)) && child.unfold() == *target;
                match unfolds {
                    true => Some(child.clone()),
                    false => first_unfolding_to(child, target),
                }
            })
        }
        let folded = ty.map_children(&folded_by_definition);
        match folded {
            Ty::Rec(..) => folded,
            _ => first_unfolding_to(&folded, &folded).unwrap_or(folded),
        }
    }

    fn terms(ty: &Ty) -> usize {
        1 + ty.children().into_iter().map(terms).sum::<usize>()
    }

    /// Types built from one another, so that they share bodies, hold `Rec`s beside and inside
    /// others, and hold unfoldings of their own parts.
    fn types_built_from_one_another(seed: u64) -> Vec<Ty> {
        let mut state = seed;
        let mut below = |bound: usize| {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (state >> 33) as usize % bound
        };
        let mut built = vec![Ty::Int, Ty::Var(1), Ty::Var(2), list(1), receiver(2)];
        for _ in 0..24 {
            let [a, b] = [(); 2].map(|()| built[below(built.len())].clone());
            let binder = 1 + below(2) as TypeVar;
            let next = match below(8) {
                0 => Ty::func(vec![a], b),
                1 => Ty::Record(Row::of([("a".to_string(), a), ("b".to_string(), b)])),
                2 => Ty::Rec(binder, Arc::new(Ty::func(vec![a], b))),
                3 => match a {
                    Ty::Rec(_, body) => Ty::Rec(binder, body),
                    _ => a.unfold(),
                },
                4 => a.unfold(),
                5 => Ty::Variant(Row::Maybe {
                    label: "m".to_string(),
                    pres: 3,
                    field: Arc::new(a),
                    method: Arc::new(PLAIN),
                    rest: Arc::new(Row::Var(4)),
                }),
                6 => Ty::Rec(
                    binder,
                    Arc::new(Ty::Record(Row::of([("a".to_string(), a)]))),
                ),
                _ => a.unfold_head(),
            };
            if terms(&next) <= 200 {
                built.push(next);
            }
        }
        built
    }

    #[test]
    fn folding_agrees_with_its_definition_by_search_and_by_number() {
        let mut folded = 0;
        for ty in (0..400).flat_map(types_built_from_one_another) {
            let expected = folded_by_definition(&ty);
            folded += usize::from(expected != ty);
            assert_eq!(ty.clone().into_folded(), expected, "{ty}");
            assert_eq!(ty.clone().folded_by_numbers(), expected, "{ty}");
        }
        assert!(folded > 100, "only {folded} of the types fold");
    }

    #[test]
    fn a_type_is_recursive_when_a_rec_occurs_anywhere_in_it() {
        assert!(list(1).is_recursive());
        assert!(Ty::func(vec![Ty::Int], list(1)).is_recursive());
        assert!(!Ty::func(vec![Ty::Int], Ty::Var(1)).is_recursive());
        assert!(!Ty::Int.is_recursive());
    }

    #[test]
    fn binders_are_collected_through_nesting() {
        let nested = Ty::func(vec![list(1)], list(2));
        let mut binders = Vec::new();
        nested.rec_binders(&mut binders);
        assert_eq!(binders, vec![1, 2]);
    }
}
