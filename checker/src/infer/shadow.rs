//! A `match` that names a program's own tag where goat's tag of that name was meant.

use super::Inferer;
use super::diagnose::tag_list;
use crate::error::GoatError;
use crate::hir::{Expr, MatchArm, Span};
use crate::ty::{Group, Ty, surface_name};
use goat_unify::unifier::row_shape;

impl Inferer {
    /// The error for an arm whose tag replaced a goat tag, when the value
    /// matched is goat's, or when other arms name goat's tags and nothing else
    /// says whose the value is.
    pub(super) fn shadow_clash(
        &self,
        scrutinee: &Expr,
        scrutinee_ty: &Ty,
        arms: &[MatchArm],
    ) -> Option<GoatError> {
        let known = match self.solver.resolve_head(scrutinee_ty) {
            Ty::Variant(row) => match row_shape(&row) {
                (tags, None) => Some(tags),
                _ => None,
            },
            _ => None,
        };
        let (yours, goats) = arms.iter().find_map(|arm| {
            let name = surface_name(&arm.pattern.tag);
            if name == arm.pattern.tag {
                return None;
            }
            let goats = match &known {
                Some(tags) => tags.clone(),
                None => arms
                    .iter()
                    .filter_map(|other| other.pattern.group.as_deref())
                    .find(|group| has_tag(group, name))
                    .map(|group| group.tags.iter().map(|(tag, _)| tag.clone()).collect())?,
            };
            goats.iter().any(|tag| tag == name).then_some((arm, goats))
        })?;
        let name = surface_name(&yours.pattern.tag);
        let replacements: Vec<_> = goats
            .iter()
            .map(|tag| self.dots.replaced.get(tag))
            .collect();
        let message = match replacements.into_iter().collect::<Option<Vec<_>>>() {
            Some(groups) => {
                let mut declarations: Vec<String> = Vec::new();
                for group in groups {
                    let declaration = format!("`{}`", declaration(group));
                    if !declarations.contains(&declaration) {
                        declarations.push(declaration);
                    }
                }
                let verb = match declarations.len() {
                    1 => "replaces",
                    _ => "replace",
                };
                format!(
                    "Your {} {verb} goat's {}, so an arm here can't name goat's. \
                     Give your tags other names.",
                    declarations.join(" and "),
                    tag_list(&goats, "and")
                )
            }
            None => {
                let group = yours.pattern.group.as_deref()?;
                let written = self
                    .dots
                    .source
                    .get(scrutinee.span.start..scrutinee.span.end)
                    .filter(|text| !scrutinee.span.in_prelude() && !text.contains('\n'))
                    .map_or_else(|| "This value".to_string(), |text| format!("`{text}`"));
                format!(
                    "`{name}` here is your own tag, from `{}`. {written} answers goat's `{name}`, \
                     so write `else` for that arm.",
                    declaration(group)
                )
            }
        };
        let start = yours.pattern.span.start;
        let span = Span::in_file(start, start + name.len(), yours.pattern.span.file);
        Some(GoatError::new(span, message))
    }
}

fn has_tag(group: &Group, name: &str) -> bool {
    group.tags.iter().any(|(tag, _)| tag == name)
}

/// How a message names the declaration of `group`.
fn declaration(group: &Group) -> String {
    if !group.name.is_empty() {
        return format!("tag {}", group.name);
    }
    let tags: Vec<&str> = group
        .tags
        .iter()
        .map(|(tag, _)| surface_name(tag))
        .collect();
    format!("tag {}", tags.join(" | "))
}
