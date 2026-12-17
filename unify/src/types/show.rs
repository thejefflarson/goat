//! How types print: `Display` for diagnostics, and the variable naming that makes them read well.

use super::ops::field_of;
use super::ty::{Group, Row, Ty, TypeVar};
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
    names: &'a Names,
}

/// How a type names its variables and its declared groups: the state a printed
/// type depends on besides the type itself.
#[derive(Clone, Default)]
pub struct Names {
    /// Write a type variable as a marker that [`name_variables`] later turns
    /// into a letter, and an open row's tail as `…`, so a diagnostic never
    /// shows a raw `t36`.
    message: bool,
    /// A closed variant that is a declared group's type prints as the group's
    /// name and its inferred parameters, `List(Number)`, in place of its tags
    /// and its `μ` binder.
    groups: Vec<Arc<Group>>,
}

impl Names {
    pub fn for_messages(groups: &[Arc<Group>]) -> Names {
        Names {
            message: true,
            groups: groups.to_vec(),
        }
    }
}

/// `ty` as a reader sees it under `names`; both numeric types read `Number`.
pub fn show(ty: &Ty, names: &Names) -> String {
    render(ty, false, names)
}

/// [`show`] with `Int` and `Float` kept apart.
pub fn show_exact(ty: &Ty, names: &Names) -> String {
    render(ty, true, names)
}

fn render(ty: &Ty, exact: bool, names: &Names) -> String {
    Shown {
        ty,
        exact,
        lone: &lone_vars(ty),
        names,
    }
    .to_string()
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
        f.write_str(&show_exact(self.0, &Names::default()))
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&show(self, &Names::default()))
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
            names: self.names,
        };
        if let Some((group, args)) = named_group(self.ty, self.names) {
            write!(f, "{}", group.name)?;
            for (i, arg) in args.iter().enumerate() {
                write!(f, "{}{}", if i == 0 { "(" } else { ", " }, show(arg))?;
            }
            return write!(f, "{}", if args.is_empty() { "" } else { ")" });
        }
        match self.ty {
            Ty::Var(v) => write!(f, "{}", name_of(*v, self.names)),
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
            Ty::Rec(binder, body) => write!(f, "μ{}. {}", name_of(*binder, self.names), show(body)),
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
            names: shown.names,
        };
        match self {
            Row::Empty => Ok(()),
            Row::Var(_) if shown.names.message => {
                write!(f, "{}…", if first { "" } else { ", " })
            }
            Row::Var(v) => {
                if first {
                    write!(f, "{}", name_of(*v, shown.names))
                } else {
                    write!(f, " | {}", name_of(*v, shown.names))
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
fn name_of(v: TypeVar, names: &Names) -> String {
    if names.message {
        format!("{MARK_OPEN}{v}{MARK_CLOSE}")
    } else {
        format!("t{v}")
    }
}

const MARK_OPEN: char = '\u{e000}';
const MARK_CLOSE: char = '\u{e001}';

/// The declared group `ty` is the closed type of, with the types in its
/// parameter slots. A tag belongs to one group, so the tags identify it.
fn named_group(ty: &Ty, names: &Names) -> Option<(Arc<Group>, Vec<Ty>)> {
    let body = match ty {
        Ty::Rec(_, body) => &**body,
        other => other,
    };
    let Ty::Variant(row) = body else { return None };
    if !matches!(row.tail(), Row::Empty) {
        return None;
    }
    let group = names
        .groups
        .iter()
        .find(|g| {
            g.tags.len() == row.labels().count()
                && g.tags.iter().all(|(tag, _)| field_of(row, tag).is_some())
        })?
        .clone();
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

#[cfg(test)]
mod tests {
    use super::*;

    fn pair() -> Ty {
        Ty::func(vec![Ty::Var(36)], Ty::Var(7))
    }

    #[test]
    fn plain_names_write_the_raw_variable_and_message_names_write_markers() {
        assert_eq!(show(&pair(), &Names::default()), "(t36) -> t7");
        let mut text = show(&pair(), &Names::for_messages(&[]));
        assert!(text.contains(MARK_OPEN));
        name_variables([&mut text]);
        assert_eq!(text, "(a) -> b");
    }

    #[test]
    fn message_names_elide_an_open_row_tail() {
        let open = Ty::Record(Row::Var(3));
        assert_eq!(show(&open, &Names::default()), "{t3}");
        let mut text = show(&open, &Names::for_messages(&[]));
        name_variables([&mut text]);
        assert_eq!(text, "{…}");
    }

    #[test]
    fn a_group_prints_by_name_only_under_names_that_hold_it() {
        let group = Arc::new(Group {
            name: "Flag".into(),
            tags: vec![("On".into(), Ty::Unit), ("Off".into(), Ty::Unit)],
            recursive: false,
            params: 0,
        });
        let ty = Ty::Variant(Row::of([
            ("On".to_string(), Ty::Unit),
            ("Off".to_string(), Ty::Unit),
        ]));
        assert_eq!(show(&ty, &Names::default()), "[On, Off]");
        assert_eq!(show(&ty, &Names::for_messages(&[group])), "Flag");
    }
}
