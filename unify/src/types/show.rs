//! How types print: `Display` for diagnostics, and the variable naming that makes them read well.

use super::ops::field_of;
use super::ty::{Group, Row, Ty, TypeVar};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Arc;

/// A type as written for a reader. `Display` calls both numeric types
/// `Number`, the kid-facing name; [`Ty::exact`] says `Int` or `Float`.
struct Shown<'a> {
    ty: &'a Ty,
    exact: bool,
    /// The variables that occur once in the whole type being shown. A tag
    /// whose payload is one of them prints as the bare tag: nothing else in
    /// the type constrains it, as for the tags of a group never given one.
    lone: &'a BTreeSet<TypeVar>,
}

/// The variables that occur exactly once in `ty`.
fn lone_vars(ty: &Ty) -> BTreeSet<TypeVar> {
    fn count(ty: &Ty, seen: &mut BTreeMap<TypeVar, usize>) {
        match ty {
            Ty::Var(v) => *seen.entry(*v).or_default() += 1,
            Ty::Func(args, ret) => {
                args.iter().for_each(|a| count(a, seen));
                count(ret, seen);
            }
            Ty::Record(row) | Ty::Variant(row) => row.fields().for_each(|t| count(t, seen)),
            Ty::Rec(binder, body) => {
                *seen.entry(*binder).or_default() += 1;
                count(body, seen);
            }
            _ => {}
        }
    }
    let mut seen = BTreeMap::new();
    count(ty, &mut seen);
    seen.into_iter()
        .filter(|(_, n)| *n == 1)
        .map(|(v, _)| v)
        .collect()
}

impl Ty {
    pub fn exact(&self) -> impl fmt::Display + '_ {
        ExactTy(self)
    }
}

struct ExactTy<'a>(&'a Ty);

impl fmt::Display for ExactTy<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Shown {
            ty: self.0,
            exact: true,
            lone: &lone_vars(self.0),
        }
        .fmt(f)
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Shown {
            ty: self,
            exact: false,
            lone: &lone_vars(self),
        }
        .fmt(f)
    }
}

/// The name a program writes for the foreign type `module.name`.
pub fn foreign_short(qualified: &str) -> &str {
    qualified
        .rsplit_once('.')
        .map_or(qualified, |(_, name)| name)
}

impl fmt::Display for Shown<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let show = |ty| Shown {
            ty,
            exact: self.exact,
            lone: self.lone,
        };
        if let Some((group, args)) = named_group(self.ty) {
            write!(f, "{}", group.name)?;
            for (i, arg) in args.iter().enumerate() {
                write!(f, "{}{}", if i == 0 { "(" } else { ", " }, show(arg))?;
            }
            return write!(f, "{}", if args.is_empty() { "" } else { ")" });
        }
        match self.ty {
            Ty::Var(v) => write!(f, "{}", name_of(*v)),
            Ty::Int if self.exact => write!(f, "Int"),
            Ty::Float if self.exact => write!(f, "Float"),
            Ty::Int | Ty::Float => write!(f, "Number"),
            Ty::Str => write!(f, "String"),
            Ty::Bool => write!(f, "Bool"),
            Ty::Unit => write!(f, "Unit"),
            Ty::Foreign(name) => write!(f, "{}", foreign_short(name)),
            Ty::Func(args, ret) => {
                write!(f, "(")?;
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}", show(a))?;
                }
                write!(f, ") -> {}", show(ret))
            }
            Ty::Record(row) if row.fields().any(has_structural_rec) => {
                write!(f, "{{")?;
                row.fmt_labels(f)?;
                write!(f, "}}")
            }
            Ty::Record(row) => {
                write!(f, "{{")?;
                row.fmt_fields(f, true, false, self)?;
                write!(f, "}}")
            }
            Ty::Variant(row) => {
                write!(f, "[")?;
                row.fmt_fields(f, true, true, self)?;
                write!(f, "]")
            }
            Ty::Rec(binder, body)
                if matches!(**body, Ty::Record(_) | Ty::Func(..))
                    && loops_without_variant(*binder, body) =>
            {
                match &**body {
                    Ty::Record(row) => {
                        write!(f, "{{")?;
                        row.fmt_labels(f)?;
                        write!(f, "}}")
                    }
                    _ => write!(f, "(…) -> …"),
                }
            }
            Ty::Rec(binder, body) => write!(f, "μ{}. {}", name_of(*binder), show(body)),
        }
    }
}

/// Whether `ty` holds a recursive record or function, which prints as its
/// labels alone.
fn has_structural_rec(ty: &Ty) -> bool {
    match ty {
        Ty::Rec(binder, body) => loops_without_variant(*binder, body) || has_structural_rec(body),
        Ty::Func(args, ret) => args.iter().any(has_structural_rec) || has_structural_rec(ret),
        Ty::Record(row) | Ty::Variant(row) => row.fields().any(has_structural_rec),
        _ => false,
    }
}

/// Whether `binder` is reachable in `ty` without crossing a variant: the cycle
/// of a recursive record or function, which has no finite way to print.
fn loops_without_variant(binder: TypeVar, ty: &Ty) -> bool {
    match ty {
        Ty::Var(v) => *v == binder,
        Ty::Func(args, ret) => {
            args.iter().any(|a| loops_without_variant(binder, a))
                || loops_without_variant(binder, ret)
        }
        Ty::Record(row) => row.fields().any(|t| loops_without_variant(binder, t)),
        Ty::Rec(_, body) => loops_without_variant(binder, body),
        _ => false,
    }
}

impl Row {
    /// The labels of a row with each value elided: `a: …, b: …`.
    fn fmt_labels(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut row = self;
        let mut first = true;
        while let Row::Extend { label, rest, .. } | Row::Maybe { label, rest, .. } = row {
            if !first {
                write!(f, ", ")?;
            }
            write!(f, "{label}: …")?;
            first = false;
            row = rest;
        }
        Ok(())
    }

    /// Format the fields of a row inside its enclosing brackets. `first` tracks
    /// whether a separator is needed before the next field; `bare_unit` prints
    /// a `Unit` payload as just the tag name.
    fn fmt_fields(
        &self,
        f: &mut fmt::Formatter<'_>,
        first: bool,
        bare_unit: bool,
        shown: &Shown<'_>,
    ) -> fmt::Result {
        let exact = shown.exact;
        let show = |ty| Shown {
            ty,
            exact,
            lone: shown.lone,
        };
        match self {
            Row::Empty => Ok(()),
            Row::Var(_) if MESSAGE_NAMES.get() => {
                write!(f, "{}…", if first { "" } else { ", " })
            }
            Row::Var(v) => {
                if first {
                    write!(f, "{}", name_of(*v))
                } else {
                    write!(f, " | {}", name_of(*v))
                }
            }
            Row::Extend {
                label, field, rest, ..
            } => {
                if !first {
                    write!(f, ", ")?;
                }
                let unused = matches!(**field, Ty::Var(v) if shown.lone.contains(&v));
                if bare_unit && (**field == Ty::Unit || unused) {
                    write!(f, "{label}")?;
                } else {
                    write!(f, "{label}: {}", show(field))?;
                }
                rest.fmt_fields(f, false, bare_unit, shown)
            }
            Row::Maybe {
                label, field, rest, ..
            } => {
                if !first {
                    write!(f, ", ")?;
                }
                let mark = if exact { "?" } else { "" };
                write!(f, "{label}{mark}: {}", show(field))?;
                rest.fmt_fields(f, false, bare_unit, shown)
            }
        }
    }
}

/// Render a type variable as a short name (`t0`, `t1`, ...) so error messages
/// and inferred-type output stay readable.
fn name_of(v: TypeVar) -> String {
    if MESSAGE_NAMES.get() {
        format!("{MARK_OPEN}{v}{MARK_CLOSE}")
    } else {
        format!("t{v}")
    }
}

const MARK_OPEN: char = '\u{e000}';
const MARK_CLOSE: char = '\u{e001}';

thread_local! {
    static MESSAGE_NAMES: Cell<bool> = const { Cell::new(false) };
}

/// While alive, `Display` writes a type variable as a marker that
/// [`name_variables`] later turns into a letter, and an open row's tail as `…`,
/// so a diagnostic never shows a raw `t36`.
pub struct MessageNames(bool);

impl MessageNames {
    pub fn enter() -> MessageNames {
        MessageNames(MESSAGE_NAMES.replace(true))
    }
}

impl Drop for MessageNames {
    fn drop(&mut self) {
        MESSAGE_NAMES.set(self.0);
    }
}

thread_local! {
    static GROUPS: RefCell<Vec<Arc<Group>>> = const { RefCell::new(Vec::new()) };
}

/// While alive, `Display` writes a closed variant that is a declared group's
/// type by the group's name and its inferred parameters, `List(Number)`, in
/// place of its tags and its `μ` binder.
pub struct GroupNames(Vec<Arc<Group>>);

impl GroupNames {
    pub fn enter(groups: &[Arc<Group>]) -> GroupNames {
        GroupNames(GROUPS.replace(groups.to_vec()))
    }
}

impl Drop for GroupNames {
    fn drop(&mut self) {
        GROUPS.set(std::mem::take(&mut self.0));
    }
}

/// The declared group `ty` is the closed type of, with the types in its
/// parameter slots. A tag belongs to one group, so the tags identify it.
fn named_group(ty: &Ty) -> Option<(Arc<Group>, Vec<Ty>)> {
    let body = match ty {
        Ty::Rec(_, body) => &**body,
        other => other,
    };
    let Ty::Variant(row) = body else { return None };
    if !matches!(row.tail(), Row::Empty) {
        return None;
    }
    let group = GROUPS.with_borrow(|groups| {
        groups
            .iter()
            .find(|g| {
                g.tags.len() == row.labels().count()
                    && g.tags.iter().all(|(tag, _)| field_of(row, tag).is_some())
            })
            .cloned()
    })?;
    let mut slots = vec![None; group.params];
    for (tag, payload) in &group.tags {
        if let Some(actual) = field_of(row, tag) {
            read_slots(payload, actual, &mut slots);
        }
    }
    let args = slots
        .into_iter()
        .map(|slot| slot.cloned())
        .collect::<Option<Vec<_>>>()?;
    Some((group, args))
}

/// The parts of `actual` that stand where `pattern` holds a group parameter.
fn read_slots<'a>(pattern: &Ty, actual: &'a Ty, slots: &mut [Option<&'a Ty>]) {
    match (pattern, actual) {
        (&Ty::Var(v), _) if v < Group::SELF && Group::SELF - 1 - v < slots.len() as TypeVar => {
            slots[(Group::SELF - 1 - v) as usize].get_or_insert(actual);
        }
        (Ty::Record(wanted), Ty::Record(given)) => {
            for label in wanted.labels() {
                if let (Some(field), Some(part)) = (field_of(wanted, label), field_of(given, label))
                {
                    read_slots(field, part, slots);
                }
            }
        }
        _ => {}
    }
}

/// Replace each variable marker in `texts` with a letter (`a`, `b`, ... `z`,
/// `a1`, ...), the same letter for the same variable across all of them.
pub fn name_variables<'a>(texts: impl IntoIterator<Item = &'a mut String>) {
    let mut letters: BTreeMap<String, String> = BTreeMap::new();
    for text in texts {
        if !text.contains(MARK_OPEN) {
            continue;
        }
        let mut out = String::with_capacity(text.len());
        let mut rest = text.as_str();
        while let Some(start) = rest.find(MARK_OPEN) {
            out.push_str(&rest[..start]);
            let after = &rest[start + MARK_OPEN.len_utf8()..];
            let Some(end) = after.find(MARK_CLOSE) else {
                rest = after;
                continue;
            };
            let next = letters.len();
            let letter = letters
                .entry(after[..end].to_string())
                .or_insert_with(|| letter_name(next));
            out.push_str(letter);
            rest = &after[end + MARK_CLOSE.len_utf8()..];
        }
        out.push_str(rest);
        *text = out;
    }
}

fn letter_name(index: usize) -> String {
    let letter = (b'a' + (index % 26) as u8) as char;
    match index / 26 {
        0 => letter.to_string(),
        round => format!("{letter}{round}"),
    }
}
