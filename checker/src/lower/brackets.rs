//! `forward 50`: asking for brackets, when the name before the argument is one
//! the program could call there. Only a parse that failed is looked at, so this
//! reads the recovered tree, which holds the program's own names.

use super::*;
use crate::query::{declared_tags, visible_names};
use goat_parser::cst::Cst;
use goat_parser::interp::BareCall;

impl Lower {
    /// Rewrites each complaint about skipped text that is an argument to a name
    /// that can take one.
    pub(super) fn ask_for_brackets(&self, cst: &Cst, diagnostics: &mut [Diagnostic]) {
        for diagnostic in diagnostics {
            let Some(call) = &diagnostic.bare_call else {
                continue;
            };
            if !self.can_be_called(cst, call) {
                continue;
            }
            let source = cst.source();
            let callee = &source[call.callee.clone()];
            let argument = call.argument.clone().map_or("…", |at| &source[at]);
            diagnostic.message = format!("calls need brackets: write `{callee}({argument})`");
        }
    }

    /// Whether the callee is usable where it is written, and may be a function.
    /// What a field holds isn't known, so a path asks only that it starts at a
    /// name that can have fields.
    fn can_be_called(&self, cst: &Cst, call: &BareCall) -> bool {
        let callee = &cst.source()[call.callee.clone()];
        let root = callee.split(['.', ':']).next().unwrap_or(callee).trim_end();
        let is_path = root.len() < callee.len();
        let own = visible_names(cst, call.callee.start)
            .into_iter()
            .rev()
            .find(|(name, _)| name == root);
        if let Some((_, at)) = own {
            return match binding(cst.root(), at) {
                Binding::Function | Binding::Parameter => true,
                Binding::Scalar => false,
                Binding::Other => is_path,
            };
        }
        if let Some(symbol) = self.names.prelude_scope.get(root) {
            let hidden =
                self.names.hidden.contains(symbol) || self.names.foreign_types.contains_key(symbol);
            return !hidden;
        }
        !is_path && (Builtin::named(root).is_some() || self.takes_payload(cst, root))
    }

    fn takes_payload(&self, cst: &Cst, tag: &str) -> bool {
        let declared = declared_tags(cst, &mut 0);
        if let Some(own) = declared.iter().find(|t| t.name == tag) {
            return !own.payload.is_empty();
        }
        self.tags.by_name.get(tag).is_some_and(|group| {
            let payload = group
                .iter()
                .flat_map(|g| &g.tags)
                .find(|(name, _)| name == tag);
            payload.is_some_and(|(_, ty)| *ty != Ty::Unit)
        })
    }
}

/// What the program binds a name to, as far as its text shows.
enum Binding {
    Function,
    Parameter,
    /// A number, text, `true` or `false`, which has no fields either.
    Scalar,
    Other,
}

/// How the name that starts at `at` is bound.
fn binding(root: Node, at: usize) -> Binding {
    let mut node = root;
    loop {
        let names_it = node
            .child(Rule::Name)
            .is_some_and(|name| name.span().start == at);
        if node.is_rule(Rule::Declaration) && names_it {
            return declared(node);
        }
        let Some(child) = node
            .children()
            .find(|child| child.span().start <= at && at < child.span().end)
        else {
            return Binding::Other;
        };
        if child.is_rule(Rule::Params) {
            return Binding::Parameter;
        }
        node = child;
    }
}

fn declared(declaration: Node) -> Binding {
    if let Some(foreign) = declaration.child(Rule::ForeignDecl) {
        return match foreign.child(Rule::FnType) {
            Some(_) => Binding::Function,
            None => Binding::Other,
        };
    }
    let Some(value) = declaration.child(Rule::Value) else {
        return Binding::Other;
    };
    let mut terms = value.children();
    let (first, more) = (terms.next(), terms.next());
    match (first.and_then(|term| term.rule()), more) {
        (Some(Rule::Function), None) => Binding::Function,
        (Some(Rule::Number | Rule::String | Rule::Boolean), _) => Binding::Scalar,
        _ => Binding::Other,
    }
}
