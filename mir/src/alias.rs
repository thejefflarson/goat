//! A local bound to another pointer local is that local under a second name. Giving it one name
//! lets the reference-count pass see that the value outlives a call the second name was passed to,
//! as an argument bound to a temporary is.

use std::collections::BTreeMap;

use crate::hoist::mentioned_mut;
use crate::mir::*;

pub(crate) fn merge_aliases(func: &mut Func) {
    let pointers: Vec<Local> = func
        .locals
        .iter()
        .filter_map(|(&x, ty)| ty.is_ptr().then_some(x))
        .collect();
    let mut names: BTreeMap<Local, Local> = BTreeMap::new();
    func.body.for_each_node_mut(&mut |e| {
        while let Expr::Let(to, value, body) = e
            && let Expr::Local(from) = **value
            && pointers.binary_search(to).is_ok()
        {
            names.insert(*to, names.get(&from).copied().unwrap_or(from));
            *e = std::mem::replace(&mut **body, Expr::Const(Const::Unit));
        }
        mentioned_mut(e, &mut |x| {
            if let Some(&to) = names.get(x) {
                *x = to;
            }
        });
    });
    func.locals.retain(|x, _| !names.contains_key(x));
}
