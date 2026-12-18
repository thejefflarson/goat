use super::*;
use crate::invariant::required;

#[allow(clippy::too_many_arguments)]
pub(super) fn hold(
    u: &mut Unifier,
    label: &str,
    pres: TypeVar,
    field: &Ty,
    value: &Ty,
    rest: &Row,
    span: Span,
    copied: &Copied,
) {
    u.held.push(Held {
        label: label.to_string(),
        pres,
        field: field.clone(),
        value: value.clone(),
        rest: rest.clone(),
        span,
        copied: copied.clone(),
    });
}

impl Inferer {
    /// Apply the held equations whose presence has settled present, drop the
    /// ones that settled absent, and decide absent each presence whose
    /// equations can never hold together. Repeats while that settles more.
    pub(super) fn sweep_held(&mut self) {
        while !self.u.held.is_empty() {
            let mut open = Vec::new();
            let mut progressed = false;
            for mut h in std::mem::take(&mut self.u.held) {
                match self.u.resolve(&Ty::Var(h.pres)) {
                    present if present == PRESENT => {
                        progressed = true;
                        keep_field_type(
                            &mut self.u,
                            &mut self.diag,
                            &h.label,
                            &h.field,
                            &h.value,
                            h.span,
                            &h.copied,
                        );
                    }
                    absent if absent == ABSENT => progressed = true,
                    Ty::Var(q) => {
                        h.pres = q;
                        open.push(h);
                    }
                    _ => {}
                }
            }
            // Applying an equation can settle a presence already set aside in `open`; deciding
            // it absent then would bind it twice, so the next pass sorts it again first.
            if open
                .iter()
                .any(|h| self.u.resolve(&Ty::Var(h.pres)) != Ty::Var(h.pres))
            {
                self.u.held = open;
                continue;
            }
            progressed |= self.decide_clashing(&mut open);
            self.u.held = open;
            if !progressed {
                break;
            }
        }
    }

    /// Decide absent each presence in `open` whose equations clash: two of the
    /// types they equate can never be the same, so the entries can only be
    /// absent, which needs each rest to lack the label. The decided
    /// equations leave `open`.
    pub(super) fn decide_clashing(&mut self, open: &mut Vec<Held>) -> bool {
        let mut groups: BTreeMap<TypeVar, Vec<usize>> = BTreeMap::new();
        for (at, h) in open.iter().enumerate() {
            groups.entry(h.pres).or_default().push(at);
        }
        let mut decided = Vec::new();
        for (pres, members) in groups {
            let items: Vec<&Ty> = members
                .iter()
                .flat_map(|&at| [&open[at].field, &open[at].value])
                .collect();
            let Some((a, b)) = self.clashing_pair(&items) else {
                continue;
            };
            let label = open[members[0]].label.clone();
            if !members
                .iter()
                .all(|&at| self.u.row_lacks(&open[at].rest, &open[at].label))
            {
                continue;
            }
            let (a, b) = (self.u.shown(&a), self.u.shown(&b));
            self.u.report.forced_absent.push(ForcedAbsent {
                label: label.clone(),
                span: open[members[0]].span,
                why: Forced::Clash { a, b },
            });
            self.u.bind_var(pres, ABSENT);
            decided.extend(members);
        }
        if decided.is_empty() {
            return false;
        }
        let mut at = 0;
        open.retain(|_| {
            let keep = !decided.contains(&at);
            at += 1;
            keep
        });
        true
    }

    /// Two of `items` that no substitution makes equal.
    pub(super) fn clashing_pair(&self, items: &[&Ty]) -> Option<(Ty, Ty)> {
        for (i, a) in items.iter().enumerate() {
            for b in &items[i + 1..] {
                if self.u.fields_clash(a, b) {
                    return Some(((*a).clone(), (*b).clone()));
                }
            }
        }
        None
    }

    /// Decide what the held equations of presences still open mean at a
    /// binding that generalizes (ADR 0033, 2026-12-11 amendment). A presence
    /// the environment does not mention is first treated as possibly present:
    /// its equations are unified together, and the run fails if one cannot
    /// hold or applying them decides a presence absent, which would depend on
    /// the order they were applied in. When it fails, none of it is kept and
    /// every such presence is decided absent instead. The
    /// environment's own presences keep their equations for a later statement.
    pub(super) fn decide_held(&mut self) {
        self.sweep_held();
        if self.u.held.is_empty() {
            return;
        }
        sync_env_vars(&mut self.scope, &mut self.u);
        let held = std::mem::take(&mut self.u.held);
        let (kept, free): (Vec<Held>, Vec<Held>) = held
            .into_iter()
            .partition(|h| env_mentions(&self.scope, &self.u, h.pres));
        self.u.held = kept;
        if !free.is_empty() {
            self.decide_free(&free);
        }
        self.sweep_held();
    }

    /// Decide the held equations of presences this `let` frees: all present
    /// when the run that unifies them holds, else all absent. A failed run
    /// would leave its bindings behind, so the run is tried first on a copy of
    /// the part of the state it can reach ([`Self::reachable_unifier`]) and
    /// made for real only once it is known to hold. When the presences cannot
    /// all be absent the run is made for real at once, and its errors stand.
    pub(super) fn decide_free(&mut self, free: &[Held]) {
        if self.cannot_fail(free) || !self.all_may_be_absent(free) || self.run_holds(free) {
            self.present_run(free);
        } else {
            self.decide_all_absent(free);
        }
    }

    /// Whether the present run of `free` cannot fail: each equation's field is
    /// an unconstrained variable that no value mentions and no other equation
    /// shares, so applying it only binds that variable. Checking more than a
    /// few equations costs more than trying the run, so a larger `let` is
    /// always tried.
    pub(super) fn cannot_fail(&self, free: &[Held]) -> bool {
        const MOST: usize = 32;
        if free.len() > MOST {
            return false;
        }
        let mut fields = BTreeSet::new();
        let mut values = Vec::new();
        for h in free {
            let Ty::Var(field) = self.u.resolve(&h.field) else {
                return false;
            };
            let plain = self.u.store.kinds_of(&field).is_none()
                && !self.u.store.self_defs.contains_key(&field);
            if !plain || !fields.insert(field) {
                return false;
            }
            values.push(self.u.resolve(&h.value));
        }
        !values
            .iter()
            .any(|value| fields.iter().any(|&field| self.u.occurs_deep(field, value)))
    }

    /// The presences of `free` by the variable each still resolves to.
    pub(super) fn open_groups<'a>(&self, free: &'a [Held]) -> BTreeMap<TypeVar, Vec<&'a Held>> {
        let mut groups: BTreeMap<TypeVar, Vec<&Held>> = BTreeMap::new();
        for h in free {
            if let Some(pres) = self.root_pres(h.pres) {
                groups.entry(pres).or_default().push(h);
            }
        }
        groups
    }

    /// Whether every presence of `free` may be decided absent: its sort allows
    /// `Bool` and each rest lacks the label.
    pub(super) fn all_may_be_absent(&self, free: &[Held]) -> bool {
        self.open_groups(free).iter().all(|(&pres, members)| {
            self.u
                .store
                .kinds_of(&pres)
                .is_none_or(|kinds| kinds.allows(Leaf::Bool))
                && members.iter().all(|h| self.u.row_lacks(&h.rest, &h.label))
        })
    }

    /// Whether the present run of `free` holds, found on a copy of the state
    /// the run reaches: the real state is left as it was.
    pub(super) fn run_holds(&mut self, free: &[Held]) -> bool {
        let before = self.diag.errors.len();
        let mut trial = self.reachable_unifier(free);
        std::mem::swap(&mut self.u, &mut trial);
        let holds = self.present_run(free);
        std::mem::swap(&mut self.u, &mut trial);
        self.diag.errors.truncate(before);
        holds
    }

    /// A unifier holding what the equations of `free` can read or change: the
    /// bindings, kinds, banned labels and receiver definitions of each variable
    /// they reach, through the bindings, and the equations still held for the
    /// presences they reach. Unification only visits such variables, so a run
    /// on it ends as it would on the whole state.
    pub(super) fn reachable_unifier(&self, free: &[Held]) -> Unifier {
        let real = &self.u;
        let mut reached: BTreeSet<TypeVar> = BTreeSet::new();
        let mut todo: BTreeSet<TypeVar> = BTreeSet::new();
        let hold_vars = |h: &Held, out: &mut BTreeSet<TypeVar>| {
            out.insert(h.pres);
            h.field.free_vars(out);
            h.value.free_vars(out);
            h.rest.free_vars(out);
        };
        for h in free {
            hold_vars(h, &mut todo);
        }
        let mut kept: Vec<&Held> = Vec::new();
        let mut waiting: Vec<&Held> = real.held.iter().collect();
        loop {
            while let Some(var) = todo.pop_first() {
                if !reached.insert(var) {
                    continue;
                }
                if let Some(ty) = real
                    .store
                    .subst
                    .get(&var)
                    .or_else(|| real.store.self_defs.get(&var))
                {
                    ty.free_vars(&mut todo);
                }
                if let Some(row) = real.store.row_subst.get(&var) {
                    row.free_vars(&mut todo);
                }
            }
            let (now, later): (Vec<&Held>, Vec<&Held>) = waiting
                .into_iter()
                .partition(|h| matches!(real.resolve(&Ty::Var(h.pres)), Ty::Var(root) if reached.contains(&root)));
            waiting = later;
            if now.is_empty() {
                break;
            }
            for h in &now {
                hold_vars(h, &mut todo);
            }
            kept.extend(now);
        }
        let mut copy = Unifier::default();
        copy.store.skip_ids_to(real.store.next);
        copy.report.sort_site = real.report.sort_site;
        copy.held = kept.into_iter().cloned().collect();
        for &var in &reached {
            if let Some(ty) = real.store.subst.get(&var) {
                copy.store.bind_ty(var, ty.clone());
            }
            if let Some(row) = real.store.row_subst.get(&var) {
                copy.store.bind_row(var, row.clone());
            }
            if let Some(kinds) = real.store.kinds.get(&var) {
                copy.store.set_kinds(var, *kinds);
            }
            if let Some(kinds) = real.store.row_kinds.get(&var) {
                copy.store.set_row_kinds(var, *kinds);
            }
            if let Some(labels) = real.store.lacks.get(&var) {
                copy.store.ban_labels(var, labels.clone());
            }
            if let Some(ty) = real.store.self_defs.get(&var) {
                copy.store.define_self(var, ty.clone());
            }
        }
        copy
    }

    /// Unify the equations of the `free` presences together. It holds when no
    /// unification fails and no presence still open after the loop cuts
    /// (decided before any equation is applied) ends absent.
    pub(super) fn present_run(&mut self, free: &[Held]) -> bool {
        let before = self.diag.errors.len();
        self.cut_self_holding(free);
        self.cut_cycles(free);
        let open: BTreeSet<TypeVar> = free.iter().filter_map(|h| self.root_pres(h.pres)).collect();
        for h in free {
            if self.u.resolve(&Ty::Var(h.pres)) != ABSENT {
                keep_field_type(
                    &mut self.u,
                    &mut self.diag,
                    &h.label,
                    &h.field,
                    &h.value,
                    h.span,
                    &h.copied,
                );
            }
        }
        self.diag.errors.len() == before
            && open
                .iter()
                .all(|&pres| self.u.resolve(&Ty::Var(pres)) != ABSENT)
    }

    /// Decide every presence of `free` absent, naming two values of its
    /// equations that disagree for the message a later use of the field gets.
    pub(super) fn decide_all_absent(&mut self, free: &[Held]) {
        for (pres, members) in self.open_groups(free) {
            let values: Vec<Ty> = members.iter().map(|h| self.u.resolve(&h.value)).collect();
            let why = match values.iter().find_map(|a| {
                values
                    .iter()
                    .find(|&b| b != a)
                    .map(|b| (self.u.shown(a), self.u.shown(b)))
            }) {
                Some((a, b)) => Forced::Clash { a, b },
                None => Forced::Cycle,
            };
            self.decide_absent(members[0], pres, why);
        }
    }

    /// Decide absent every entry that is an optional step on a loop the `free`
    /// equations close together, before any is applied, so the cut does not
    /// depend on the order they were held. The loop is read over the classes
    /// the equations and the substitution join: an entry's field is one with
    /// each value, a variable is one with what it is bound to, and a type
    /// steps into each variable it holds. A step through an entry still
    /// undecided is optional; cutting the optional steps of every loop lets
    /// the rest of the loop hold.
    pub(super) fn cut_cycles(&mut self, free: &[Held]) {
        let open: Vec<&Held> = free
            .iter()
            .filter(|h| self.root_pres(h.pres).is_some())
            .collect();
        if open.is_empty() {
            return;
        }
        let mut graph = LoopGraph::default();
        let mut by_pres: BTreeMap<TypeVar, usize> = BTreeMap::new();
        for h in &open {
            let pres = required(self.root_pres(h.pres), "open entries are undecided");
            let field = self.loop_node(&mut graph, &h.field);
            let entry = *by_pres.entry(pres).or_insert(field);
            graph.join(entry, field);
            let value = self.loop_node(&mut graph, &h.value);
            graph.join(field, value);
        }
        while let Some(var) = graph.unexpanded.pop() {
            let at = graph.var(var);
            let Some(bound) = self.u.store.subst.get(&var).cloned() else {
                continue;
            };
            match &*bound {
                Ty::Var(next) => {
                    let next = graph.var(*next);
                    graph.join(at, next);
                }
                bound => self.loop_steps(&mut graph, at, bound, &mut Vec::new()),
            }
        }
        let cut = graph.optional_on_loops();
        for h in open {
            if let Some(pres) = self.root_pres(h.pres)
                && cut.contains(&pres)
                && self.u.row_lacks(&h.rest, &h.label)
            {
                self.decide_absent(h, pres, Forced::Cycle);
            }
        }
    }

    /// The node of `ty` in `graph`: its own when it is a variable (or a record that is only
    /// an open row variable), else a new
    /// one that steps into the variables it holds.
    pub(super) fn loop_node(&self, graph: &mut LoopGraph, ty: &Ty) -> usize {
        match ty {
            Ty::Var(var) => return graph.var(*var),
            Ty::Record(Row::Var(var)) if !self.u.store.row_subst.contains_key(var) => {
                return graph.var(*var);
            }
            _ => {}
        }
        let at = graph.fresh();
        self.loop_steps(graph, at, ty, &mut Vec::new());
        at
    }

    /// Add a step from `from` to each variable `ty` holds, through the
    /// undecided entries on the way (`via`), outside the entries settled
    /// absent.
    pub(super) fn loop_steps(
        &self,
        graph: &mut LoopGraph,
        from: usize,
        ty: &Ty,
        via: &mut Vec<TypeVar>,
    ) {
        match ty {
            Ty::Var(var) => graph.step(from, *var, via),
            Ty::Func(args, ret) => {
                for t in args.iter().chain([&**ret]) {
                    self.loop_steps(graph, from, t, via);
                }
            }
            Ty::Record(row) | Ty::Variant(row) => self.loop_row_steps(graph, from, row, via),
            Ty::Rec(_, body) => self.loop_steps(graph, from, body, via),
            _ => {}
        }
    }

    pub(super) fn loop_row_steps(
        &self,
        graph: &mut LoopGraph,
        from: usize,
        row: &Row,
        via: &mut Vec<TypeVar>,
    ) {
        match row {
            Row::Empty => {}
            Row::Var(var) => match self.u.store.row_subst.get(var).cloned() {
                Some(bound) => self.loop_row_steps(graph, from, &bound, via),
                None => graph.step(from, *var, via),
            },
            Row::Extend { field, rest, .. } => {
                self.loop_steps(graph, from, field, via);
                self.loop_row_steps(graph, from, rest, via);
            }
            Row::Maybe {
                pres, field, rest, ..
            } => {
                match self.u.resolve(&Ty::Var(*pres)) {
                    Ty::Var(open) => {
                        via.push(open);
                        self.loop_steps(graph, from, field, via);
                        via.pop();
                    }
                    absent if absent == ABSENT => {}
                    _ => self.loop_steps(graph, from, field, via),
                }
                self.loop_row_steps(graph, from, rest, via);
            }
        }
    }

    /// The variable `pres` stands for, if it is still undecided.
    pub(super) fn root_pres(&self, pres: TypeVar) -> Option<TypeVar> {
        match self.u.resolve(&Ty::Var(pres)) {
            Ty::Var(root) => Some(root),
            _ => None,
        }
    }

    /// Decide absent each entry of `free` whose types, its field and the
    /// values its equations give it, include a bare variable that another of
    /// them holds: present, the field would have to hold itself. Testing the
    /// types in pairs before any is applied keeps the decision the same in
    /// every statement order. The entry may be absent only when its rest
    /// lacks the label.
    pub(super) fn cut_self_holding(&mut self, free: &[Held]) {
        let mut groups: BTreeMap<TypeVar, Vec<&Held>> = BTreeMap::new();
        for h in free {
            if let Some(pres) = self.root_pres(h.pres) {
                groups.entry(pres).or_default().push(h);
            }
        }
        for (pres, members) in groups {
            let mut items: Vec<Ty> = vec![self.u.resolve(&members[0].field)];
            items.extend(members.iter().map(|h| self.u.resolve(&h.value)));
            let holds_itself = items.iter().any(|a| {
                matches!(a, Ty::Var(var) if items
                    .iter()
                    .any(|b| b != a && self.u.occurs_deep(*var, b)))
            });
            if holds_itself && members.iter().all(|h| self.u.row_lacks(&h.rest, &h.label)) {
                self.decide_absent(members[0], pres, Forced::Cycle);
            }
        }
    }

    /// Decide `h`'s entry absent through `pres`, the undecided variable its presence resolves to.
    pub(super) fn decide_absent(&mut self, h: &Held, pres: TypeVar, why: Forced) {
        self.u.report.forced_absent.push(ForcedAbsent {
            label: h.label.clone(),
            span: h.span,
            why,
        });
        track::decide_absent(&mut self.u.store, pres);
    }
}

/// The classes a binding's held equations and the substitution join, and the
/// steps from each class into the variables its types hold.
#[derive(Default)]
pub(super) struct LoopGraph {
    vars: BTreeMap<TypeVar, usize>,
    groups: Partition,
    steps: Vec<(usize, usize, Vec<TypeVar>)>,
    unexpanded: Vec<TypeVar>,
}

impl LoopGraph {
    pub(super) fn fresh(&mut self) -> usize {
        self.groups.push()
    }

    pub(super) fn var(&mut self, var: TypeVar) -> usize {
        if let Some(&at) = self.vars.get(&var) {
            return at;
        }
        let at = self.fresh();
        self.vars.insert(var, at);
        self.unexpanded.push(var);
        at
    }

    pub(super) fn join(&mut self, a: usize, b: usize) {
        self.groups.join(a, b);
    }

    pub(super) fn step(&mut self, from: usize, to: TypeVar, via: &[TypeVar]) {
        let to = self.var(to);
        self.steps.push((from, to, via.to_vec()));
    }

    /// The undecided entries crossed by a step that lies on a loop.
    pub(super) fn optional_on_loops(mut self) -> BTreeSet<TypeVar> {
        assert!(self.groups.len() < u32::MAX as usize);
        let steps = std::mem::take(&mut self.steps);
        let steps: Vec<(u32, u32, Vec<TypeVar>)> = steps
            .into_iter()
            .map(|(from, to, via)| {
                let from = self.groups.find(from) as u32;
                let to = self.groups.find(to) as u32;
                (from, to, via)
            })
            .collect();
        let mut graph: Vec<Vec<u32>> = vec![Vec::new(); self.groups.len()];
        for (from, to, _) in &steps {
            graph[*from as usize].push(*to);
        }
        let mut crossed: BTreeMap<(u32, u32), BTreeSet<TypeVar>> = BTreeMap::new();
        for (from, to, via) in steps.into_iter().filter(|(_, _, via)| !via.is_empty()) {
            crossed.entry((from, to)).or_default().extend(via);
        }
        crossed
            .into_iter()
            .filter(|&((from, to), _)| from == to || cut::reaches(&graph, to, from))
            .flat_map(|(_, via)| via)
            .collect()
    }
}
