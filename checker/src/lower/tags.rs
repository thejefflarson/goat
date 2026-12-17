//! Tags: declaring them, their payload types, and lowering a tag expression.

use super::*;

impl Lower {
    pub(super) fn rank(&mut self, tag: &str) {
        let next = self.tag_ranks.len() as u32;
        self.tag_ranks.entry(tag.to_string()).or_insert(next);
    }

    /// Every declaration closes its tags into a group, `tag Foo` included: a
    /// group of one. A tag written without parentheses has no payload. Each `_`
    /// in a payload is a parameter of the group, a fresh type at each
    /// construction, so the group is generic; the group's own name marks where
    /// it holds itself, with the same parameters. Each tag belongs to one
    /// group only, and a tag the host provides can't be declared again.
    pub(super) fn declare_tags(&mut self, decl: Node) {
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
        for case in cases {
            let mut parts = case.children();
            let name = parts.next().expect("a tag case names its tag");
            let span = self.span_of(&name);
            let payload: Vec<Ty> = parts
                .map(|ty| self.payload_ty(&ty, group_name.as_deref(), &mut recursive, &mut params))
                .collect();
            let payload = match payload.len() {
                0 => Ty::Unit,
                1 => payload.into_iter().next().expect("one payload"),
                _ => Ty::Record(Row::of(
                    payload
                        .into_iter()
                        .enumerate()
                        .map(|(i, field)| (i.to_string(), field)),
                )),
            };
            let name = name.text().to_string();
            if self.host_tags.contains(&name) {
                self.errors.push(GoatError::new(
                    span,
                    format!(
                        "`{name}` is a tag the host already provides; use it as it is, or pick another name for yours"
                    ),
                ));
            } else if declared.contains(&name) || self.tags.contains_key(&name) {
                self.errors.push(GoatError::new(
                    span,
                    format!("duplicate tag `{name}`; a tag belongs to exactly one declaration"),
                ));
            }
            declared.push(name.clone());
            tags.push((name, payload));
        }
        let group = Arc::new(Group {
            name: group_name.unwrap_or_default(),
            tags,
            recursive,
            params,
        });
        self.tag_groups.push(declared.clone());
        for name in declared {
            self.rank(&name);
            self.tags.entry(name).or_insert_with(|| Some(group.clone()));
        }
    }

    /// A tag payload's type: `group` stands for the group being declared.
    pub(super) fn payload_ty(
        &mut self,
        ty: &Node,
        group: Option<&str>,
        recursive: &mut bool,
        params: &mut usize,
    ) -> Ty {
        let (shape, hint) = match ty.rule() {
            Some(Rule::InferType) if *params >= MAX_GROUP_SLOTS => {
                self.errors.push(GoatError::new(
                    self.span_of(ty),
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
                Some(boundary) => return boundary.into(),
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
                        let label = parts.next().expect("a field type has a label");
                        let ty = parts.next().expect("a field type has a type");
                        let ty = self.payload_ty(&ty, group, recursive, params);
                        (label.text().to_string(), ty)
                    })
                    .collect();
                return Ty::Record(Row::of(fields));
            }
            Some(Rule::ListType) => {
                let item = ty
                    .clone()
                    .children()
                    .next()
                    .expect("a list type has an item");
                let item = self.payload_ty(&item, group, recursive, params);
                return vocab::list(LIST_SLOT_BINDER, item);
            }
            Some(Rule::FnType) => ("a function".to_string(), ""),
            other => unreachable!("unexpected type rule {other:?}"),
        };
        self.errors.push(GoatError::new(
            self.span_of(ty),
            format!("a tag payload can't be {shape} yet{hint}"),
        ));
        Ty::Unit
    }

    /// A name is a tag when one is declared and no binding shadows it.
    pub(super) fn is_tag(&self, name: &str) -> bool {
        self.resolve(name).is_none() && self.tags.contains_key(name)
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
            self.check_not_bare(&name, span);
        } else {
            self.check_no_payload(&name, span);
        }
        self.tag_node(span, name, args)
    }

    /// A tag declared bare is written bare.
    pub(super) fn check_no_payload(&mut self, tag: &str, span: Span) {
        let Some(Some(group)) = self.tags.get(tag) else {
            return;
        };
        if group
            .tags
            .iter()
            .any(|(name, payload)| name == tag && *payload == Ty::Unit)
        {
            self.errors.push(GoatError::new(
                span,
                format!("`{tag}` has no value: write `{tag}`, or declare it `{tag}(_)`"),
            ));
        }
    }

    /// A tag declared with a payload is written with one.
    pub(super) fn check_not_bare(&mut self, tag: &str, span: Span) {
        let Some(Some(group)) = self.tags.get(tag) else {
            return;
        };
        let Some((_, payload)) = group.tags.iter().find(|(name, _)| name == tag) else {
            return;
        };
        let message = match payload {
            Ty::Unit => return,
            Ty::Record(row)
                if row.fields().count() > 1 && crate::ty::field_of(row, "0").is_some() =>
            {
                let n = row.fields().count();
                let dots = vec!["…"; n].join(", ");
                format!("`{tag}` takes {n} values: write `{tag}({dots})`")
            }
            _ => format!("`{tag}` takes a value: write `{tag}(…)`"),
        };
        self.errors.push(GoatError::new(span, message));
    }

    /// One argument is the payload as is; several become a record labelled
    /// `"0"`, `"1"`, ... in argument order.
    pub(super) fn tag_node(&mut self, span: Span, name: String, mut args: Vec<Expr>) -> Expr {
        let payload = match args.len() {
            0 => None,
            1 => args.pop(),
            _ => {
                let fields = args
                    .into_iter()
                    .enumerate()
                    .map(|(i, arg)| (i.to_string(), arg))
                    .collect();
                Some(self.node(span, ExprKind::Record { fields }))
            }
        };
        let group = self.tags.get(&name).cloned().flatten();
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
