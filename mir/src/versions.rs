//! The reference-count pass over a whole program, which compiles a function once for each set of
//! parameters some call lends it (`borrow.rs`). A function no call reaches in its owned form is
//! compiled only in the borrowing one, in its own place.

use std::collections::{BTreeMap, BTreeSet};

use crate::alias::merge_aliases;
use crate::borrow::Borrowable;
use crate::hoist::hoist_fields;
use crate::mir::*;
use crate::rc::rewrite;
use crate::refill::refill_dead_records;
use crate::reuse::reuse_dead_records;
use crate::unpack::unpack_dead_variants;

pub(crate) struct Versions {
    borrowable: Borrowable,
    /// The body of each function that can borrow, as it was before the passes.
    originals: BTreeMap<FuncId, Func>,
    /// The borrowing versions, numbered from the count of functions in the order they were asked
    /// for, each with the function it is a version of.
    made: Vec<(FuncId, Func)>,
    ids: BTreeMap<(FuncId, Vec<bool>), FuncId>,
    functions: usize,
}

impl Versions {
    /// Which arguments of a call to `f` are locals the caller can lend.
    pub(crate) fn lendable(
        &self,
        f: FuncId,
        args: &[Expr],
        holds: impl Fn(Local) -> bool,
    ) -> Vec<bool> {
        args.iter()
            .enumerate()
            .map(|(i, arg)| {
                matches!(arg, Expr::Local(x) if self.borrowable.param(f, i) && holds(*x))
            })
            .collect()
    }

    /// The version of `f` that borrows the parameters `lent` marks.
    pub(crate) fn of(&mut self, f: FuncId, lent: &[bool]) -> FuncId {
        if !lent.contains(&true) {
            return f;
        }
        if let Some(&id) = self.ids.get(&(f, lent.to_vec())) {
            return id;
        }
        let id = FuncId((self.functions + self.made.len()) as u32);
        let mut func = copy(&self.originals[&f]);
        self.borrowable.lend(&mut func, lent);
        self.ids.insert((f, lent.to_vec()), id);
        self.made.push((f, func));
        id
    }

    fn has_version(&self, f: FuncId) -> bool {
        let first = self.ids.range((f, Vec::new())..).next();
        first.is_some_and(|((of, _), _)| *of == f)
    }
}

fn copy(func: &Func) -> Func {
    Func {
        params: func.params.clone(),
        env: func.env.clone(),
        ret: func.ret,
        body: func.body.clone_block(),
        locals: func.locals.clone(),
        borrowed: func.borrowed.clone(),
    }
}

/// Hands records and variants over where they die, which a borrowing function's borrowed values
/// never do.
fn reuse(func: &mut Func, layouts: &[Layout]) {
    reuse_dead_records(func, layouts);
    hoist_fields(func, layouts);
    refill_dead_records(func, layouts);
    unpack_dead_variants(func, layouts);
}

fn counted(func: &mut Func, versions: &mut Versions) {
    let body = rewrite(func, versions);
    assert_eq!(
        effects(&func.body),
        effects(&body),
        "reference counting changed a function's effects"
    );
    std::mem::replace(&mut func.body, body).drop_in_loop();
}

fn callees(body: &Expr, f: &mut impl FnMut(FuncId)) {
    body.for_each_node(&mut |e| match e {
        Expr::CallDirect(g, _) | Expr::TailCall(Callee::Direct(g), _) | Expr::MakeClosure(g, _) => {
            f(*g);
        }
        _ => {}
    });
}

/// Rewrites every function reached from those a host calls, and each borrowing version they ask
/// for, then lays the versions out after the functions.
pub(crate) fn count_versions(program: &mut Program) {
    let functions = program.funcs.len();
    program.funcs.iter_mut().for_each(merge_aliases);
    let borrowable = Borrowable::of(&program.funcs);
    let originals = (0..functions)
        .map(|i| FuncId(i as u32))
        .filter(|&f| borrowable.any(f))
        .map(|f| (f, copy(&program.funcs[f.0 as usize])))
        .collect();
    let mut versions = Versions {
        borrowable,
        originals,
        made: Vec::new(),
        ids: BTreeMap::new(),
        functions,
    };
    for func in &mut program.funcs {
        reuse(func, &program.layouts);
    }

    let mut reached = vec![false; functions];
    let mut pending: Vec<FuncId> = program.host_called().into_iter().collect();
    let mut compiled = 0;
    let mut unreached = (0..functions).map(|i| FuncId(i as u32));
    loop {
        if let Some(f) = pending.pop() {
            let i = f.0 as usize;
            if i < functions && !std::mem::replace(&mut reached[i], true) {
                counted(&mut program.funcs[i], &mut versions);
                callees(&program.funcs[i].body, &mut |g| pending.push(g));
            }
        } else if compiled < versions.made.len() {
            let (of, mut func) = (versions.made[compiled].0, copy(&versions.made[compiled].1));
            reuse(&mut func, &program.layouts);
            counted(&mut func, &mut versions);
            callees(&func.body, &mut |g| pending.push(g));
            std::mem::replace(&mut versions.made[compiled], (of, func))
                .1
                .body
                .drop_in_loop();
            compiled += 1;
        } else if let Some(f) =
            unreached.find(|&f| !reached[f.0 as usize] && !versions.has_version(f))
        {
            pending.push(f);
        } else {
            break;
        }
    }
    lay_out(program, versions, &reached);
}

/// Puts the first version of each function that was never reached in its place, the others after
/// the functions, and renames the calls to match.
fn lay_out(program: &mut Program, versions: Versions, reached: &[bool]) {
    let functions = program.funcs.len();
    let mut placed = BTreeSet::new();
    let mut ids = Vec::new();
    for (of, func) in versions.made {
        let slot = of.0 as usize;
        if !reached[slot] && placed.insert(slot) {
            ids.push(of);
            std::mem::replace(&mut program.funcs[slot], func)
                .body
                .drop_in_loop();
        } else {
            ids.push(FuncId(program.funcs.len() as u32));
            program.funcs.push(func);
        }
    }
    for func in versions.originals.into_values() {
        func.body.drop_in_loop();
    }
    for func in &mut program.funcs {
        func.body.for_each_node_mut(&mut |e| {
            if let Expr::CallDirect(f, _) | Expr::TailCall(Callee::Direct(f), _) = e
                && let Some(version) = (f.0 as usize).checked_sub(functions)
            {
                *f = ids[version];
            }
        });
    }
}
