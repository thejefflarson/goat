//! Reads a host's WIT and writes the `foreign` declarations that name what the
//! host imports. A function whose types the foreign boundary cannot carry yet
//! is left out and reported, never approximated.

use std::collections::HashMap;
use wit_parser::{
    Function, FunctionKind, Handle, Resolve, Type, TypeDefKind, TypeId, WorldItem, WorldKey,
};

#[derive(Debug, PartialEq, Eq)]
pub struct Generated {
    /// One `name = foreign "module" "function" (types) -> type` per mapped import,
    /// and one `name = foreign type "module" "resource"` per `resource`, ahead of
    /// the functions. `name` is the WIT name with `-` written as `_` (a method is
    /// `resource_method`, a constructor `resource_new`); `module` and `function`
    /// are the host's import names, exactly as WIT spells them.
    pub source: String,
    pub unmapped: Vec<Unmapped>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Unmapped {
    /// The WIT path: `interface.function`, or `function` for a world-level import.
    pub path: String,
    pub reason: String,
}

/// The imports of `world` (the only world when `None`) in the WIT package `source`.
pub fn foreign_declarations(source: &str, world: Option<&str>) -> Result<Generated, String> {
    let mut resolve = Resolve::default();
    let package = resolve
        .push_source("host.wit", source)
        .map_err(|e| e.to_string())?;
    let world = resolve
        .select_world(&[package], world)
        .map_err(|e| e.to_string())?;
    let world = &resolve.worlds[world];

    let mut out = Generator::default();
    let mut interfaces = Vec::new();
    for (key, item) in &world.imports {
        if let WorldItem::Interface { id, .. } = item {
            let interface = &resolve.interfaces[*id];
            let module = match key {
                WorldKey::Name(name) => name.as_str(),
                WorldKey::Interface(_) => interface.name.as_deref().unwrap_or_default(),
            };
            interfaces.push((module, interface));
        }
    }
    for (module, interface) in &interfaces {
        for (name, id) in &interface.types {
            if matches!(resolve.types[*id].kind, TypeDefKind::Resource) {
                out.resource(module, name, *id);
            }
        }
    }
    for item in world.imports.values() {
        if let WorldItem::Function(function) = item {
            out.function(&resolve, &world.name, None, function);
        }
    }
    for (module, interface) in &interfaces {
        for function in interface.functions.values() {
            out.function(&resolve, module, Some(module), function);
        }
    }
    Ok(Generated {
        source: out.source,
        unmapped: out.unmapped,
    })
}

#[derive(Default)]
struct Generator {
    source: String,
    unmapped: Vec<Unmapped>,
    names: Vec<String>,
    /// The goat name of each resource declared as a foreign type.
    resources: HashMap<TypeId, String>,
}

impl Generator {
    fn resource(&mut self, module: &str, wit_name: &str, id: TypeId) {
        let name = snake(wit_name);
        if let Err(reason) = self.claim(&name) {
            self.unmapped.push(Unmapped {
                path: format!("{module}.{wit_name}"),
                reason,
            });
            return;
        }
        self.source.push_str(&format!(
            "{name} = foreign type \"{module}\" \"{wit_name}\"\n\n"
        ));
        self.resources.insert(id, name);
    }

    fn claim(&mut self, name: &str) -> Result<(), String> {
        if name == "return" || goat_parser::lexer::keywords().contains(&name) {
            return Err(format!("`{name}` is a goat keyword"));
        }
        if self.names.iter().any(|taken| taken == name) {
            return Err(format!("`{name}` is already declared by another import"));
        }
        self.names.push(name.to_string());
        Ok(())
    }

    fn function(
        &mut self,
        resolve: &Resolve,
        module: &str,
        interface: Option<&str>,
        function: &Function,
    ) {
        match self.declaration(resolve, module, function) {
            Ok(line) => self.source.push_str(&line),
            Err(reason) => {
                let path = match interface {
                    Some(interface) => format!("{interface}.{}", function.name),
                    None => function.name.clone(),
                };
                self.unmapped.push(Unmapped { path, reason });
            }
        }
    }

    fn declaration(
        &mut self,
        resolve: &Resolve,
        module: &str,
        function: &Function,
    ) -> Result<String, String> {
        let name = match function.kind {
            FunctionKind::Freestanding => snake(&function.name),
            FunctionKind::Method(_) | FunctionKind::Static(_) => {
                snake(&without_marker(&function.name).replace('.', "_"))
            }
            FunctionKind::Constructor(_) => {
                format!("{}_new", snake(without_marker(&function.name)))
            }
            _ => return Err("only plain functions and resource methods cross the boundary".into()),
        };
        let mut params = Vec::new();
        for p in &function.params {
            params.push(
                self.boundary(resolve, p.ty, Direction::Parameter)
                    .map_err(|why| format!("parameter `{}`: {why}", p.name))?,
            );
        }
        let ret = match function.result {
            Some(ty) => self
                .boundary(resolve, ty, Direction::Result)
                .map_err(|why| format!("result: {why}"))?,
            None => "Unit".to_string(),
        };
        self.claim(&name)?;
        Ok(format!(
            "{name} = foreign \"{module}\" \"{}\" ({}) -> {ret}\n\n",
            function.name,
            params.join(", ")
        ))
    }

    fn resource_name(&self, id: TypeId) -> Result<String, String> {
        self.resources
            .get(&id)
            .cloned()
            .ok_or_else(|| "its resource has no foreign type".to_string())
    }

    /// The goat boundary type for `ty`, or why it has none.
    fn boundary(
        &self,
        resolve: &Resolve,
        ty: Type,
        direction: Direction,
    ) -> Result<String, String> {
        match ty {
            Type::Bool => Ok("Bool".into()),
            Type::F64 => Ok("Number".into()),
            Type::String => Ok("String".into()),
            Type::S64 => Ok("Int".into()),
            Type::F32 => Err("`f32` is narrower than Number (an f64); use `f64`".into()),
            Type::U8 | Type::U16 | Type::U32 | Type::U64 | Type::S8 | Type::S16 | Type::S32 => {
                Err("only `s64` has the width of Int (an i64)".into())
            }
            Type::Char => Err("`char` does not cross the boundary yet".into()),
            Type::ErrorContext => Err("`error-context` does not cross the boundary".into()),
            Type::Id(id) => match &resolve.types[id].kind {
                TypeDefKind::Type(inner) => self.boundary(resolve, *inner, direction),
                TypeDefKind::Resource => self.resource_name(id),
                TypeDefKind::Handle(Handle::Borrow(resource))
                    if direction == Direction::Parameter =>
                {
                    self.resource_name(*resource)
                }
                TypeDefKind::Handle(Handle::Own(resource)) if direction == Direction::Result => {
                    self.resource_name(*resource)
                }
                TypeDefKind::Handle(Handle::Own(_)) => Err(
                    "`own` hands the host a handle goat still holds; take `borrow` instead".into(),
                ),
                TypeDefKind::Handle(Handle::Borrow(_)) => {
                    Err("`borrow` is for parameters; return `own`".into())
                }
                kind => Err(format!("{} does not cross the boundary yet", kind.as_str())),
            },
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Direction {
    Parameter,
    Result,
}

/// A resource function's WIT name without its `[method]`, `[static]` or
/// `[constructor]` marker.
fn without_marker(name: &str) -> &str {
    name.split_once(']').map_or(name, |(_, rest)| rest)
}

fn snake(kebab: &str) -> String {
    kebab.replace('-', "_")
}

#[cfg(test)]
mod tests {
    use super::*;
    use goat_testkit::turtle::check_with_prelude;

    const TURTLE: &str = r#"
package goat:turtle;

interface turtle {
    forward: func(distance: f64);
    pen-up: func();
    color: func(name: string);
    heading: func() -> f64;
    visible: func() -> bool;
    steps: func() -> s64;
    stamp: func(sizes: list<f64>);
    pos: func() -> tuple<f64, f64>;
    narrow: func(count: u32);
}

world host {
    import turtle;
    import now: func() -> f64;
    import log: func(line: string);
    import do: func();
}
"#;

    #[test]
    fn mapped_imports_become_foreign_declarations() {
        let generated = foreign_declarations(TURTLE, None).unwrap();
        for line in [
            "forward = foreign \"turtle\" \"forward\" (Number) -> Unit",
            "pen_up = foreign \"turtle\" \"pen-up\" () -> Unit",
            "color = foreign \"turtle\" \"color\" (String) -> Unit",
            "heading = foreign \"turtle\" \"heading\" () -> Number",
            "visible = foreign \"turtle\" \"visible\" () -> Bool",
            "steps = foreign \"turtle\" \"steps\" () -> Int",
            "now = foreign \"host\" \"now\" () -> Number",
            "log = foreign \"host\" \"log\" (String) -> Unit",
        ] {
            assert!(
                generated.source.contains(line),
                "{line}\n{}",
                generated.source
            );
        }
    }

    #[test]
    fn host_names_keep_their_dashes() {
        let source = "package a:b;\ninterface fine-art { paint-it: func(); }\n\
                      world big-top { import fine-art; import ring-bell: func(); }";
        let generated = foreign_declarations(source, None).unwrap();
        assert!(
            generated
                .source
                .contains("paint_it = foreign \"fine-art\" \"paint-it\" () -> Unit")
        );
        assert!(
            generated
                .source
                .contains("ring_bell = foreign \"big-top\" \"ring-bell\" () -> Unit")
        );
        check_with_prelude(&generated.source, "paint_it(); ring_bell()").unwrap();
    }

    #[test]
    fn names_that_mangle_to_one_goat_name_are_reported() {
        let source = "package a:b;\n\
                      interface one { pen-up: func(); }\n\
                      interface two { pen-up: func(); }\n\
                      world w { import one; import two; }";
        let generated = foreign_declarations(source, None).unwrap();
        assert_eq!(generated.source.matches("= foreign").count(), 1);
        assert_eq!(generated.unmapped.len(), 1);
        assert_eq!(
            generated.unmapped[0].reason,
            "`pen_up` is already declared by another import"
        );
    }

    #[test]
    fn what_cannot_cross_is_reported_with_a_reason() {
        let generated = foreign_declarations(TURTLE, None).unwrap();
        let reasons: Vec<_> = generated
            .unmapped
            .iter()
            .map(|u| (u.path.as_str(), u.reason.as_str()))
            .collect();
        assert!(reasons.contains(&(
            "turtle.stamp",
            "parameter `sizes`: list does not cross the boundary yet"
        )));
        assert!(reasons.contains(&(
            "turtle.pos",
            "result: tuple does not cross the boundary yet"
        )));
        assert!(reasons.contains(&(
            "turtle.narrow",
            "parameter `count`: only `s64` has the width of Int (an i64)"
        )));
        assert!(reasons.contains(&("do", "`do` is a goat keyword")));
        assert!(!generated.source.contains("stamp"));
    }

    #[test]
    fn the_declarations_type_check_as_a_prelude() {
        let generated = foreign_declarations(TURTLE, None).unwrap();
        let program = "forward(heading());\ncolor(\"red\");\nvisible()";
        let checked = check_with_prelude(&generated.source, program).unwrap();
        assert_eq!(checked.typed.root_ty.to_string(), "Bool");
    }

    const CANVAS: &str = r#"
package goat:canvas;

interface canvas {
    resource image {
        constructor(path: string);
        draw: func(x: f64, y: f64);
        width: func() -> s64;
        load: static func(path: string) -> image;
    }
    load-image: func(path: string) -> image;
    draw-image: func(picture: borrow<image>, x: f64, y: f64);
    consume: func(picture: image);
}

world host {
    import canvas;
}
"#;

    #[test]
    fn a_resource_becomes_a_foreign_type() {
        let generated = foreign_declarations(CANVAS, None).unwrap();
        for line in [
            "image = foreign type \"canvas\" \"image\"",
            "image_new = foreign \"canvas\" \"[constructor]image\" (String) -> image",
            "image_draw = foreign \"canvas\" \"[method]image.draw\" (image, Number, Number) -> Unit",
            "image_width = foreign \"canvas\" \"[method]image.width\" (image) -> Int",
            "image_load = foreign \"canvas\" \"[static]image.load\" (String) -> image",
            "load_image = foreign \"canvas\" \"load-image\" (String) -> image",
            "draw_image = foreign \"canvas\" \"draw-image\" (image, Number, Number) -> Unit",
        ] {
            assert!(
                generated.source.contains(line),
                "{line}\n{}",
                generated.source
            );
        }
        assert!(
            generated.source.find("= foreign type").unwrap()
                < generated.source.find("image_new").unwrap()
        );
    }

    #[test]
    fn the_resource_declarations_type_check_as_a_prelude() {
        let generated = foreign_declarations(CANVAS, None).unwrap();
        let checked = check_with_prelude(
            &generated.source,
            "i = image_new(\"cat.png\");\nimage_draw(i, 1, 2);\ndraw_image(load_image(\"x\"), 0, 0);\nimage_width(i)",
        )
        .unwrap();
        assert_eq!(checked.typed.root_ty.to_string(), "Number");
    }

    #[test]
    fn ownership_a_goat_handle_cannot_honor_is_reported() {
        let generated = foreign_declarations(CANVAS, None).unwrap();
        let reasons: Vec<_> = generated
            .unmapped
            .iter()
            .map(|u| (u.path.as_str(), u.reason.as_str()))
            .collect();
        assert!(reasons.contains(&(
            "canvas.consume",
            "parameter `picture`: `own` hands the host a handle goat still holds; take `borrow` instead"
        )));
    }

    #[test]
    fn a_world_is_named_when_there_are_several() {
        let source =
            "package a:b;\nworld one { import f: func(); }\nworld two { import g: func(); }";
        assert!(foreign_declarations(source, None).is_err());
        let two = foreign_declarations(source, Some("two")).unwrap();
        assert!(two.source.contains("g = foreign \"two\" \"g\" () -> Unit"));
        assert!(!two.source.contains("f ="));
    }

    #[test]
    fn a_syntax_error_is_reported() {
        assert!(foreign_declarations("package a:b; interface", None).is_err());
    }
}

#[cfg(test)]
mod example {
    #[test]
    fn the_example_host_maps_in_full() {
        let generated =
            super::foreign_declarations(include_str!("../../../examples/turtle.wit"), None)
                .unwrap();
        assert!(generated.unmapped.is_empty());
        assert_eq!(generated.source.matches("= foreign").count(), 7);
    }
}
