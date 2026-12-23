//! Tags: declaring them, their payload types, and lowering a tag expression.

use super::*;
use crate::invariant::required;

/// Every declaration closes its tags into a group, `tag Foo` included: a
/// group of one. A tag written without parentheses has no payload. Each `_`
/// in a payload is a parameter of the group, a fresh type at each
/// construction, so the group is generic; the group's own name marks where
/// it holds itself, with the same parameters. A source declares a tag once,
/// a program's tag replaces the prelude's of the same name, and a tag the
/// host provides can't be declared again.
pub(super) fn declare_tags(registry: &mut Tags, diag: &mut Diagnostics, file: FileId, decl: Node) {
    let mut group_name = None;
    let mut cases = Vec::new();
    for part in decl.children() {
        match part.rule() {
            Some(Rule::GroupName) => group_name = Some(part.text().to_string()),
            Some(Rule::TagCase) => cases.push(part),
            _ => {}
        }
    }
    let mut recursive = false;
    let mut params = 0;
    let mut tags = Vec::new();
    let mut declared: Vec<String> = Vec::new();
    let mut labels: Vec<String> = Vec::new();
    for case in cases {
        let mut parts = case.children();
        let name = required(parts.next(), "a tag case names its tag");
        let span = span_in(file, &name);
        let payload: Vec<Ty> = parts
            .map(|ty| {
                payload_ty(
                    diag,
                    file,
                    &ty,
                    group_name.as_deref(),
                    &mut recursive,
                    &mut params,
                )
            })
            .collect();
        let payload = match payload.len() {
            0 => Ty::Unit,
            1 => required(payload.into_iter().next(), "one payload"),
            _ => Ty::Record(Row::of(payload::positional(payload))),
        };
        let name = name.text().to_string();
        let mut label = name.clone();
        if registry.host.contains(&name) {
            diag.errors.push(GoatError::new(
                span,
                format!(
                    "`{name}` is a tag the host already provides; use it as it is, or pick another name for yours"
                ),
            ));
        } else {
            let replaces =
                registry.prelude.contains_key(&name) && !registry.replaced.contains(&name);
            if declared.contains(&name) || (!replaces && registry.by_name.contains_key(&name)) {
                diag.errors.push(GoatError::new(
                    span,
                    format!("duplicate tag `{name}`; a tag belongs to exactly one declaration"),
                ));
            }
            if registry.prelude.contains_key(&name) {
                label.push(SHADOW_MARK);
            }
        }
        declared.push(name);
        labels.push(label.clone());
        tags.push((label, payload));
    }
    let group = Arc::new(Group {
        name: group_name.unwrap_or_default(),
        tags,
        recursive,
        params,
    });
    registry.declared.push(group.clone());
    registry.groups.push(labels.clone());
    for (name, label) in declared.into_iter().zip(labels) {
        registry.rank(&label);
        if label != name && registry.replaced.insert(name.clone()) {
            registry.by_name.insert(name, Some(group.clone()));
        } else {
            registry
                .by_name
                .entry(name)
                .or_insert_with(|| Some(group.clone()));
        }
    }
}

/// A tag payload's type: `group` stands for the group being declared.
pub(super) fn payload_ty(
    diag: &mut Diagnostics,
    file: FileId,
    ty: &Node,
    group: Option<&str>,
    recursive: &mut bool,
    params: &mut usize,
) -> Ty {
    let (shape, hint) = match ty.rule() {
        Some(Rule::InferType) if *params >= MAX_GROUP_SLOTS => {
            diag.errors.push(GoatError::new(
                span_in(file, ty),
                format!("a tag group can have at most {MAX_GROUP_SLOTS} `_` slots"),
            ));
            return Ty::Unit;
        }
        Some(Rule::InferType) => {
            *params += 1;
            return Ty::Var(Group::param(*params - 1));
        }
        Some(Rule::TypeName) if group == Some(ty.text()) => {
            *recursive = true;
            return Ty::Var(Group::SELF);
        }
        Some(Rule::TypeName) => match Boundary::named(ty.text()) {
            Some(boundary) => return crate::ty::ty_of(boundary),
            None => (
                format!("`{}`", ty.text()),
                "; a payload is Number, Int, Bool, Unit, String, `_`, a record or list of those, or the group itself",
            ),
        },
        Some(Rule::RecordType) => {
            let fields: Vec<(String, Ty)> = ty
                .clone()
                .children()
                .map(|field| {
                    let mut parts = field.children();
                    let label = required(parts.next(), "a field type has a label");
                    let ty = required(parts.next(), "a field type has a type");
                    let ty = payload_ty(diag, file, &ty, group, recursive, params);
                    (label.text().to_string(), ty)
                })
                .collect();
            return Ty::Record(Row::of(fields));
        }
        Some(Rule::ListType) => {
            let item = required(ty.first_child(), "a list type has an item");
            let item = payload_ty(diag, file, &item, group, recursive, params);
            return vocab::list(LIST_SLOT_BINDER, item);
        }
        Some(Rule::FnType) => ("a function".to_string(), ""),
        other => unreachable!("unexpected type rule {other:?}"),
    };
    diag.errors.push(GoatError::new(
        span_in(file, ty),
        format!("a tag payload can't be {shape} yet{hint}"),
    ));
    Ty::Unit
}

/// The payload the tag the source writes as `name` was declared with.
fn declared_payload<'t>(tags: &'t Tags, name: &str) -> Option<&'t Ty> {
    let group = tags.by_name.get(name)?.as_ref()?;
    let label = tags.label(name);
    let (_, payload) = group.tags.iter().find(|(tag, _)| *tag == label)?;
    Some(payload)
}

/// A tag declared bare is written bare.
pub(super) fn check_no_payload(tags: &Tags, diag: &mut Diagnostics, tag: &str, span: Span) {
    if declared_payload(tags, tag) == Some(&Ty::Unit) {
        diag.errors.push(GoatError::new(
            span,
            format!("`{tag}` has no value: write `{tag}`, or declare it `{tag}(_)`"),
        ));
    }
}

/// A tag declared with a payload is written with one.
pub(super) fn check_not_bare(tags: &Tags, diag: &mut Diagnostics, tag: &str, span: Span) {
    let Some(payload) = declared_payload(tags, tag) else {
        return;
    };
    let message = match payload::payload_slots(payload).len() {
        0 => return,
        1 => format!("`{tag}` takes a value: write `{tag}(…)`"),
        n => {
            let dots = vec!["…"; n].join(", ");
            format!("`{tag}` takes {n} values: write `{tag}({dots})`")
        }
    };
    diag.errors.push(GoatError::new(span, message));
}

impl Lower {
    /// A name is a tag when one is declared and no binding shadows it.
    pub(super) fn is_tag(&self, name: &str) -> bool {
        self.resolve(name).is_none() && self.tags.by_name.contains_key(name)
    }

    /// `Circle(5)`: the declared tag `name` and, if a call follows, its payload.
    /// `Empty()` is the same as `Empty`.
    pub(super) fn lower_tag(&mut self, name: Node, inner: &mut Peekable<Children>) -> Expr {
        let mut span = self.span_of(&name);
        let args = match inner.next_if(|p| p.is_rule(Rule::Call)) {
            Some(call) => {
                span = span.to(self.span_of(&call));
                call.children()
                    .flat_map(|arguments| arguments.children())
                    .map(|a| self.lower_expr(a))
                    .collect()
            }
            None => Vec::new(),
        };
        let name = name.text().to_string();
        if args.is_empty() {
            check_not_bare(&self.tags, &mut self.diag, &name, span);
        } else {
            check_no_payload(&self.tags, &mut self.diag, &name, span);
        }
        self.tag_node(span, name, args)
    }

    /// The tag the source writes as `name`, with `args` as its payload.
    pub(super) fn tag_node(&mut self, span: Span, name: String, args: Vec<Expr>) -> Expr {
        let group = self.tags.by_name.get(&name).cloned().flatten();
        let label = self.tags.label(&name);
        self.build_tag(span, label, group, args)
    }

    /// `Empty` or `Link` as list syntax builds them.
    pub(super) fn list_node(&mut self, span: Span, name: &str, args: Vec<Expr>) -> Expr {
        let group = self.tags.list_group(name);
        self.build_tag(span, name.to_string(), group, args)
    }

    /// One argument is the payload as is; several become a record labelled
    /// `"0"`, `"1"`, ... in argument order.
    fn build_tag(
        &mut self,
        span: Span,
        name: String,
        group: Option<Arc<Group>>,
        mut args: Vec<Expr>,
    ) -> Expr {
        let payload = match args.len() {
            0 => None,
            1 => args.pop(),
            _ => {
                let fields = payload::positional(args);
                Some(self.node(span, ExprKind::Record { fields }))
            }
        };
        self.node(
            span,
            ExprKind::Tag {
                name,
                payload: payload.map(Box::new),
                group,
            },
        )
    }
}
