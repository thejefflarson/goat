use crate::known::{EXPECT_ACCEPT, R1_DIFFERS, R1_FALLBACK_LOOPS};
use goat_checker::check_with_stats;
use goat_checker::export::{Reader, closed_fields, read_params};
use goat_checker::hir::walk::for_each_node;
use goat_checker::hir::{BinOp, Expr, ExprKind};
use goat_checker::lower::Lowered;
use goat_checker::ty::{Group, Row, Ty, TypeVar};
use goat_checker::{Checked, ErrorKind};
use goat_testkit::turtle::{self, lower_with_prelude};
use goat_unify::stats::{CallClass, Stats};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt::Write;
use std::sync::Arc;

/// What a program outside the calculus uses that the calculus lacks. A program
/// that uses several is counted under the first in this order, which is the
/// order of the proof phases that will bring each in: a count falls to 0 when
/// its phase lands, and its programs then show up under the next feature they
/// use, or are compared.
#[derive(Clone, Debug, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Feature {
    TagsAndMatch,
    Builtin,
    OperatorOperand,
    EmptyRest,
    UnwritableType,
    LargeNumeral,
    Other,
}

impl Feature {
    fn describe(self) -> &'static str {
        match self {
            Feature::TagsAndMatch => "outside the calculus: tags and match",
            Feature::Builtin => "outside the calculus: describe, a write builtin or trap",
            Feature::OperatorOperand => {
                "outside the calculus: arithmetic on non-primitive operands"
            }
            Feature::EmptyRest => {
                "outside the calculus: a rest pattern with no fields, which only says its source is a record"
            }
            Feature::UnwritableType => {
                "outside the calculus: an inferred type the corpus cannot write"
            }
            Feature::LargeNumeral => "outside the calculus: a numeral of 2^30 or more",
            Feature::Other => "outside the calculus: none of the above",
        }
    }
}

/// The first feature, in `Feature` order, that `lowered` uses.
fn feature_of(lowered: &Lowered, checked: Option<&Checked>, gap: Feature) -> Feature {
    let mut first = gap;
    let mut note = |feature: Feature| first = first.min(feature);
    let types = checked.map(|c| &c.typed.node_types);
    let non_primitive = |e: &Expr| {
        types
            .and_then(|t| t.get(&e.id))
            .is_some_and(|t| !matches!(t, Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Var(_)))
    };
    for_each_node(&lowered.root, &mut |e| match &e.kind {
        ExprKind::Int(n) if n.unsigned_abs() >= 1 << 30 => note(Feature::LargeNumeral),
        ExprKind::Tag { .. } | ExprKind::Match { .. } => note(Feature::TagsAndMatch),
        ExprKind::Builtin(_) | ExprKind::Trap(_) => note(Feature::Builtin),
        ExprKind::Bin {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::FloorDiv | BinOp::Mod,
            lhs,
            rhs,
        } if non_primitive(lhs) || non_primitive(rhs) => note(Feature::OperatorOperand),
        _ => {}
    });
    first
}

/// Why a program is left out of the differential test.
#[derive(Clone, Debug, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Skip {
    Rejected,
    OutsideFragment(Feature),
    MethodFlag,
    ResourceLimit,
}

impl Skip {
    pub fn describe(self) -> &'static str {
        match self {
            Skip::Rejected => "does not lower",
            Skip::OutsideFragment(feature) => feature.describe(),
            Skip::MethodFlag => {
                "the checker rejects a method used as a plain function or the reverse"
            }
            Skip::ResourceLimit => "the checker gives up on a program too complex",
        }
    }
}
/// The type in the driver's canonical form: functions curried, record fields in
/// label order, variables numbered by first occurrence. `None` outside the
/// fragment's types.
struct Canon<'a> {
    labels: &'a [String],
    groups: &'a [Arc<Group>],
    vars: Vec<u32>,
    binders: Vec<u32>,
    open_in_rec: bool,
}

impl Canon<'_> {
    fn var(&mut self, v: u32) -> usize {
        match self.vars.iter().position(|w| *w == v) {
            Some(at) => at,
            None => {
                self.vars.push(v);
                self.vars.len() - 1
            }
        }
    }

    fn ty(&mut self, ty: &Ty, out: &mut String) -> Option<()> {
        match ty {
            Ty::Int => out.push_str("Number"),
            Ty::Float => out.push_str("Float"),
            Ty::Str => out.push_str("String"),
            Ty::Unit => out.push_str("Unit"),
            Ty::Bool => out.push_str("Bool"),
            Ty::Foreign(_) => return None,
            Ty::Var(v) => match self.binders.iter().rposition(|b| b == v) {
                Some(depth) => write!(out, "m{depth}").unwrap(),
                None => write!(out, "v{}", self.var(*v)).unwrap(),
            },
            Ty::Variant(_) => self.group(ty, None, out)?,
            Ty::Rec(binder, body) if matches!(&**body, Ty::Variant(_)) => {
                self.group(body, Some(*binder), out)?
            }
            Ty::Rec(binder, body) => {
                write!(out, "(mu m{}. ", self.binders.len()).unwrap();
                self.binders.push(*binder);
                let written = self.ty(body, out);
                self.binders.pop();
                written?;
                out.push(')');
            }
            Ty::Func(params, ret) if params.is_empty() => {
                out.push_str("(Unit -> ");
                self.ty(ret, out)?;
                out.push(')');
            }
            Ty::Func(params, ret) => {
                for param in params {
                    out.push('(');
                    self.ty(param, out)?;
                    out.push_str(" -> ");
                }
                self.ty(ret, out)?;
                out.extend(std::iter::repeat_n(')', params.len()));
            }
            Ty::Record(row) => {
                let mut fields = Vec::new();
                let mut at = row;
                let tail = loop {
                    match at {
                        Row::Empty => break None,
                        Row::Var(v) => break Some(*v),
                        Row::Extend {
                            label, field, rest, ..
                        } => {
                            let id = self.labels.iter().position(|l| l == label)?;
                            fields.push((id, None, &**field));
                            at = rest;
                        }
                        Row::Maybe {
                            label,
                            pres,
                            field,
                            rest,
                            ..
                        } => {
                            let id = self.labels.iter().position(|l| l == label)?;
                            fields.push((id, Some(*pres), &**field));
                            at = rest;
                        }
                    }
                };
                fields.sort_by_key(|(id, ..)| *id);
                self.open_in_rec |= tail.is_some() && !self.binders.is_empty();
                out.push('{');
                for (i, (id, pres, field)) in fields.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    write!(out, "l{id}").unwrap();
                    if let Some(pres) = pres {
                        write!(out, "^v{}", self.var(*pres)).unwrap();
                    }
                    out.push_str(": ");
                    self.ty(field, out)?;
                }
                if let Some(v) = tail {
                    out.push_str(if fields.is_empty() { "| " } else { " | " });
                    write!(out, "v{}", self.var(v)).unwrap();
                }
                out.push('}');
            }
        }
        Some(())
    }

    /// A declared group's closed type as `(grp N T0 T1 ...)`: the group's
    /// number and the types in its parameter slots. The group's own recursion
    /// is not written, as the calculus's group type has no binder for it; a
    /// `binder` a parameter mentions (`f = program(x) do Wrap(f(x)) done`) is
    /// written as the `mu` around the group.
    fn group(&mut self, ty: &Ty, binder: Option<TypeVar>, out: &mut String) -> Option<()> {
        let Ty::Variant(row) = ty else { return None };
        let tags = closed_fields(row)?;
        let (name, group) = self.groups.iter().enumerate().find(|(_, g)| {
            g.tags.len() == tags.len()
                && g.tags.iter().all(|(t, _)| tags.iter().any(|(l, _)| l == t))
        })?;
        let mut params = vec![None; group.params];
        for (tag, pattern) in &group.tags {
            let actual = tags.iter().find(|(l, _)| l == tag)?.1;
            read_params(pattern, actual, &mut params);
        }
        let params = params.into_iter().collect::<Option<Vec<_>>>()?;
        let knot = binder.filter(|b| {
            params.iter().any(|p| {
                let mut free = BTreeSet::new();
                p.free_vars(&mut free);
                free.contains(b)
            })
        });
        if let Some(binder) = knot {
            write!(out, "(mu m{}. ", self.binders.len()).unwrap();
            self.binders.push(binder);
        }
        write!(out, "(grp {name}").unwrap();
        let mut written = Some(());
        for param in params {
            out.push(' ');
            written = written.and_then(|()| self.ty(param, out));
        }
        out.push(')');
        if knot.is_some() {
            self.binders.pop();
            out.push(')');
        }
        written
    }
}

/// What the real prelude declares of lists, for a program that writes `[a, ...r]`
/// or `[x, y]` without declaring the tags itself.
const LIST_PRELUDE: &str = "tag List = Empty | Link(_, List)\n";

/// The line for `source`, or why it is not a program of the fragment, and
/// how many entries the checker cut because a record would have to contain
/// itself (`E` when it rejects the program).
fn cycle_line(source: &str, stats: &mut Stats) -> Result<(String, String), Skip> {
    let (lowered, prelude) = match lower_with_prelude("", source) {
        Ok(lowered) if lowered.errors.is_empty() => (lowered, ""),
        _ => (
            lower_with_prelude(LIST_PRELUDE, source).map_err(|_| Skip::Rejected)?,
            LIST_PRELUDE,
        ),
    };
    if !lowered.errors.is_empty() {
        return Err(Skip::Rejected);
    }
    let checked = check_with_stats(prelude, &turtle::vocab(), source, stats);
    let errors = checked.as_ref().err();
    let flagged = |kind| errors.is_some_and(|es| es.iter().any(|e| e.kind == kind));
    let (method_flag, resource_limit) = (
        flagged(ErrorKind::MethodFlag),
        flagged(ErrorKind::ResourceLimit),
    );
    let checked = checked.ok();
    let mut reader = Reader::new(checked.as_ref().map(|c| &c.typed.node_types), false);
    let mut core = reader.read(&lowered.root).ok_or_else(|| {
        let gap = if reader.empty_rest {
            Feature::EmptyRest
        } else {
            Feature::Other
        };
        Skip::OutsideFragment(feature_of(&lowered, checked.as_ref(), gap))
    })?;
    reader.number_labels_by_name(&mut core);
    if resource_limit {
        return Err(Skip::ResourceLimit);
    }
    if method_flag {
        return Err(Skip::MethodFlag);
    }
    let recursive = checked
        .as_ref()
        .is_some_and(|checked| checked.typed.node_types.values().any(Ty::is_recursive));
    let row_knot = recursive
        && checked.as_ref().is_some_and(|checked| {
            checked.typed.node_types.values().any(|ty| {
                let mut canon = Canon {
                    labels: &reader.labels,
                    groups: &reader.groups,
                    vars: Vec::new(),
                    binders: Vec::new(),
                    open_in_rec: false,
                };
                canon.ty(ty, &mut String::new());
                canon.open_in_rec
            })
        });
    let verdict = match &checked {
        Some(checked) => {
            let mut canon = Canon {
                labels: &reader.labels,
                groups: &reader.groups,
                vars: Vec::new(),
                binders: Vec::new(),
                open_in_rec: false,
            };
            let mut text = String::from("OK ");
            canon
                .ty(&checked.typed.root_ty, &mut text)
                .ok_or(Skip::OutsideFragment(Feature::UnwritableType))?;
            text
        }
        None => "ERR".to_string(),
    };
    let mut sexp = String::new();
    if !reader.hosts.is_empty() {
        write!(sexp, "(host ({}) ", reader.hosts.join(" ")).unwrap();
    }
    core.sexp(&mut sexp);
    if !reader.hosts.is_empty() {
        sexp.push(')');
    }
    let mode = if row_knot {
        'K'
    } else if recursive {
        'R'
    } else if reader.unary {
        'U'
    } else {
        'N'
    };
    let guard = if EXPECT_ACCEPT.contains(&source) {
        "!"
    } else if R1_DIFFERS.contains(&source) {
        "~"
    } else if R1_FALLBACK_LOOPS.contains(&source) {
        "^"
    } else {
        ""
    };
    let text = source
        .replace('\\', "\\\\")
        .replace('\n', "\\n")
        .replace('\t', "\\t");
    let cuts = checked
        .as_ref()
        .map_or("E".to_string(), |c| c.typed.cycle_cuts.to_string());
    Ok((format!("{mode}{guard}\t{sexp}\t{verdict}\t{text}"), cuts))
}

/// Writes one line per distinct program of the fragment to stdout, and counts on
/// stderr what it wrote and what it skipped.
pub fn write(sources: &[String], cycles: bool, maybe_calls: bool) {
    let mut seen = HashSet::new();
    let mut skipped: BTreeMap<Skip, usize> = BTreeMap::new();
    let mut kept = 0;
    let mut stats = if maybe_calls {
        Stats::classing_calls()
    } else {
        Stats::default()
    };
    let (mut reaching, mut kept_reaching, mut kept_rec, mut accepted_reaching) = (0, 0, 0, 0);
    for source in sources {
        let before = (stats.calls(CallClass::Maybe), stats.calls(CallClass::Rec));
        let line = cycle_line(source, &mut stats);
        let reached = stats.calls(CallClass::Maybe) > before.0;
        let rec_only = !reached && stats.calls(CallClass::Rec) > before.1;
        reaching += usize::from(reached);
        match line {
            Ok((line, cuts)) => {
                if seen.insert(
                    line.rsplit_once('\t')
                        .expect("a source column")
                        .0
                        .to_string(),
                ) {
                    kept += 1;
                    kept_reaching += usize::from(reached);
                    accepted_reaching += usize::from(reached && line.contains("\tOK "));
                    kept_rec += usize::from(rec_only);
                    if cycles {
                        println!("{cuts}\t{line}");
                    } else {
                        println!("{line}");
                    }
                }
            }
            Err(skip) => *skipped.entry(skip).or_default() += 1,
        }
    }
    eprintln!("corpus: {kept} programs written");
    if maybe_calls {
        eprintln!(
            "corpus: {} sources, {reaching} of them make a unify call outside mg_arm with an entry \
             of uncertain presence; of the {kept} written, {kept_reaching} ({accepted_reaching} \
             accepted), and {kept_rec} more make one with a recursive type and none with such an \
             entry",
            sources.len()
        );
        eprintln!(
            "corpus: unify calls: {} in mg_arm; outside it, {} with an entry of uncertain \
             presence, {} with a recursive type, {} too large to read",
            stats.calls(CallClass::Covered),
            stats.calls(CallClass::Maybe),
            stats.calls(CallClass::Rec),
            stats.calls(CallClass::Large)
        );
    }
    for (skip, n) in skipped {
        eprintln!("corpus: skipped {n:>6}  {}", skip.describe());
    }
}
