//! A unifier over an arena of type nodes, written to be read by both Aeneas
//! and Verus: plain structs and enums, index loops, `Copy` ids, no borrows
//! returned from the store, and recursion bounded by an explicit fuel count.
//! Labels arrive already interned as `u32`.
#![forbid(unsafe_code)]
// Errors propagate with explicit matches rather than `?`, which Verus does not
// accept in verified code.
#![allow(clippy::question_mark)]

#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct NodeId(pub u32);

#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct VarId(pub u32);

#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, PartialOrd, Ord))]
pub struct Label(pub u32);

/// A position in the trail: the number of entries recorded so far.
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct Mark(pub u32);

#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum Base {
    Int,
    Float,
    Bool,
    Str,
}

fn same_base(x: Base, y: Base) -> bool {
    matches!(
        (x, y),
        (Base::Int, Base::Int)
            | (Base::Float, Base::Float)
            | (Base::Bool, Base::Bool)
            | (Base::Str, Base::Str)
    )
}

/// `Eq` variables may only be bound to types without function arrows.
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum Sort {
    Any,
    Eq,
}

#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum Node {
    Base(Base),
    Fun(NodeId, NodeId),
    Var(VarId),
    Record(NodeId),
    RowEmpty,
    /// Label, field type, presence, rest of the row. A field is certain when
    /// its presence resolves to `PresYes` and uncertain while it is a variable.
    RowCons(Label, NodeId, NodeId, NodeId),
    PresYes,
    PresNo,
}

#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum UnifyError {
    Mismatch { left: NodeId, right: NodeId },
    Occurs { var: VarId, ty: NodeId },
    MissingField { label: Label, row: NodeId },
    NotEq { ty: NodeId },
    OutOfFuel,
}

/// An error plus the trail mark from before the failing call, so a caller can
/// resolve types as they stood then, or roll back the partial bindings.
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct Failure {
    pub error: UnifyError,
    pub mark: Mark,
}

#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
enum TrailEntry {
    Bound(VarId),
    MadeEq(VarId),
}

pub const DEFAULT_FUEL: u32 = 10_000;

pub struct Store {
    nodes: Vec<Node>,
    binding: Vec<Option<NodeId>>,
    bound_at: Vec<u32>,
    sorts: Vec<Sort>,
    trail: Vec<TrailEntry>,
    yes: NodeId,
    no: NodeId,
}

impl Default for Store {
    fn default() -> Self {
        Self::new()
    }
}

impl Store {
    pub fn new() -> Store {
        Store {
            nodes: vec![Node::PresYes, Node::PresNo],
            binding: Vec::new(),
            bound_at: Vec::new(),
            sorts: Vec::new(),
            trail: Vec::new(),
            yes: NodeId(0),
            no: NodeId(1),
        }
    }

    fn push(&mut self, node: Node) -> NodeId {
        let id = NodeId(self.nodes.len() as u32);
        self.nodes.push(node);
        id
    }

    pub fn node(&self, id: NodeId) -> Node {
        self.nodes[id.0 as usize]
    }

    pub fn sort(&self, var: VarId) -> Sort {
        self.sorts[var.0 as usize]
    }

    pub fn fresh_var(&mut self, sort: Sort) -> NodeId {
        let var = VarId(self.binding.len() as u32);
        self.binding.push(None);
        self.bound_at.push(0);
        self.sorts.push(sort);
        self.push(Node::Var(var))
    }

    pub fn base(&mut self, base: Base) -> NodeId {
        self.push(Node::Base(base))
    }

    pub fn fun(&mut self, arg: NodeId, ret: NodeId) -> NodeId {
        self.push(Node::Fun(arg, ret))
    }

    pub fn record(&mut self, row: NodeId) -> NodeId {
        self.push(Node::Record(row))
    }

    pub fn row_empty(&mut self) -> NodeId {
        self.push(Node::RowEmpty)
    }

    pub fn pres_yes(&self) -> NodeId {
        self.yes
    }

    pub fn pres_no(&self) -> NodeId {
        self.no
    }

    pub fn row_cons(&mut self, label: Label, ty: NodeId, pres: NodeId, rest: NodeId) -> NodeId {
        self.push(Node::RowCons(label, ty, pres, rest))
    }

    /// A field that is certainly present.
    pub fn row_field(&mut self, label: Label, ty: NodeId, rest: NodeId) -> NodeId {
        let yes = self.yes;
        self.row_cons(label, ty, yes, rest)
    }

    /// A field whose presence is a fresh variable.
    pub fn row_maybe(&mut self, label: Label, ty: NodeId, rest: NodeId) -> NodeId {
        let pres = self.fresh_var(Sort::Any);
        self.row_cons(label, ty, pres, rest)
    }

    pub fn mark(&self) -> Mark {
        Mark(self.trail.len() as u32)
    }

    /// Undoes every binding and sort change made since `mark`.
    pub fn rollback(&mut self, mark: Mark) {
        while self.trail.len() > mark.0 as usize {
            match self.trail.pop() {
                Some(TrailEntry::Bound(var)) => self.binding[var.0 as usize] = None,
                Some(TrailEntry::MadeEq(var)) => self.sorts[var.0 as usize] = Sort::Any,
                None => {}
            }
        }
    }

    /// Follows variable bindings made before `mark` to the first unbound
    /// variable or non-variable node.
    pub fn resolve_at(&self, id: NodeId, mark: Mark) -> NodeId {
        let mut cur = id;
        let mut steps = 0;
        while steps <= self.binding.len() {
            match self.nodes[cur.0 as usize] {
                Node::Var(var) => match self.binding[var.0 as usize] {
                    Some(next) if self.bound_at[var.0 as usize] < mark.0 => cur = next,
                    _ => return cur,
                },
                _ => return cur,
            }
            steps += 1;
        }
        cur
    }

    pub fn resolve(&self, id: NodeId) -> NodeId {
        self.resolve_at(id, self.mark())
    }

    pub fn unify(&mut self, a: NodeId, b: NodeId) -> Result<(), Failure> {
        self.unify_with_fuel(a, b, DEFAULT_FUEL)
    }

    pub fn unify_with_fuel(&mut self, a: NodeId, b: NodeId, fuel: u32) -> Result<(), Failure> {
        let mark = self.mark();
        match self.unify_ty(a, b, fuel) {
            Ok(()) => Ok(()),
            Err(error) => Err(Failure { error, mark }),
        }
    }

    fn unify_ty(&mut self, a: NodeId, b: NodeId, fuel: u32) -> Result<(), UnifyError> {
        if fuel == 0 {
            return Err(UnifyError::OutOfFuel);
        }
        let a = self.resolve(a);
        let b = self.resolve(b);
        if a.0 == b.0 {
            return Ok(());
        }
        match (self.node(a), self.node(b)) {
            (Node::Var(v), Node::Var(w)) => {
                if matches!(self.sort(v), Sort::Eq) && matches!(self.sort(w), Sort::Any) {
                    self.bind(w, a, fuel - 1)
                } else {
                    self.bind(v, b, fuel - 1)
                }
            }
            (Node::Var(v), _) => self.bind(v, b, fuel - 1),
            (_, Node::Var(w)) => self.bind(w, a, fuel - 1),
            (Node::Base(x), Node::Base(y)) if same_base(x, y) => Ok(()),
            (Node::Fun(a1, r1), Node::Fun(a2, r2)) => {
                if let Err(e) = self.unify_ty(a1, a2, fuel - 1) {
                    return Err(e);
                }
                self.unify_ty(r1, r2, fuel - 1)
            }
            (Node::Record(r1), Node::Record(r2)) => self.unify_row(r1, r2, fuel - 1),
            _ => Err(UnifyError::Mismatch { left: a, right: b }),
        }
    }

    fn unify_row(&mut self, a: NodeId, b: NodeId, fuel: u32) -> Result<(), UnifyError> {
        if fuel == 0 {
            return Err(UnifyError::OutOfFuel);
        }
        let a = self.resolve(a);
        let b = self.resolve(b);
        if a.0 == b.0 {
            return Ok(());
        }
        match (self.node(a), self.node(b)) {
            (Node::Var(_), _) | (_, Node::Var(_)) => self.unify_ty(a, b, fuel - 1),
            (Node::RowEmpty, Node::RowEmpty) => Ok(()),
            (Node::RowEmpty, Node::RowCons(label, _, pres, rest)) => {
                self.unify_absent(label, pres, rest, b, fuel - 1)
            }
            (Node::RowCons(label, _, pres, rest), Node::RowEmpty) => {
                self.unify_absent(label, pres, rest, a, fuel - 1)
            }
            (Node::RowCons(l1, t1, p1, r1), Node::RowCons(l2, t2, p2, r2)) => {
                if l1.0 == l2.0 {
                    if let Err(e) = self.unify_ty(t1, t2, fuel - 1) {
                        return Err(e);
                    }
                    if let Err(e) = self.unify_ty(p1, p2, fuel - 1) {
                        return Err(e);
                    }
                    return self.unify_row(r1, r2, fuel - 1);
                }
                // Each row continues past the label the other lacks. Rows that
                // share an open tail would each have to extend themselves.
                let tail1 = match self.row_tail(r1, fuel - 1) {
                    Ok(t) => t,
                    Err(e) => return Err(e),
                };
                let tail2 = match self.row_tail(r2, fuel - 1) {
                    Ok(t) => t,
                    Err(e) => return Err(e),
                };
                if tail1.0 == tail2.0 && matches!(self.node(tail1), Node::Var(_)) {
                    return Err(UnifyError::Mismatch { left: a, right: b });
                }
                let tail = self.fresh_var(Sort::Any);
                let ext2 = self.row_cons(l2, t2, p2, tail);
                let ext1 = self.row_cons(l1, t1, p1, tail);
                if let Err(e) = self.unify_row(r1, ext2, fuel - 1) {
                    return Err(e);
                }
                self.unify_row(r2, ext1, fuel - 1)
            }
            _ => Err(UnifyError::Mismatch { left: a, right: b }),
        }
    }

    /// A closed row has no room for a field, so the field must be absent.
    fn unify_absent(
        &mut self,
        label: Label,
        pres: NodeId,
        rest: NodeId,
        row: NodeId,
        fuel: u32,
    ) -> Result<(), UnifyError> {
        if fuel == 0 {
            return Err(UnifyError::OutOfFuel);
        }
        let no = self.no;
        match self.unify_ty(pres, no, fuel - 1) {
            Ok(()) => {}
            Err(UnifyError::OutOfFuel) => return Err(UnifyError::OutOfFuel),
            Err(_) => return Err(UnifyError::MissingField { label, row }),
        }
        let empty = self.row_empty();
        self.unify_row(rest, empty, fuel - 1)
    }

    /// The unbound variable or `RowEmpty` that ends a row.
    fn row_tail(&self, row: NodeId, fuel: u32) -> Result<NodeId, UnifyError> {
        if fuel == 0 {
            return Err(UnifyError::OutOfFuel);
        }
        let row = self.resolve(row);
        match self.node(row) {
            Node::RowCons(_, _, _, rest) => self.row_tail(rest, fuel - 1),
            _ => Ok(row),
        }
    }

    fn bind(&mut self, var: VarId, ty: NodeId, fuel: u32) -> Result<(), UnifyError> {
        if fuel == 0 {
            return Err(UnifyError::OutOfFuel);
        }
        match self.occurs(var, ty, fuel - 1) {
            Ok(false) => {}
            Ok(true) => return Err(UnifyError::Occurs { var, ty }),
            Err(e) => return Err(e),
        }
        if matches!(self.sort(var), Sort::Eq) {
            match self.require_eq(ty, fuel - 1) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        self.bound_at[var.0 as usize] = self.trail.len() as u32;
        self.binding[var.0 as usize] = Some(ty);
        self.trail.push(TrailEntry::Bound(var));
        Ok(())
    }

    fn occurs(&self, var: VarId, ty: NodeId, fuel: u32) -> Result<bool, UnifyError> {
        if fuel == 0 {
            return Err(UnifyError::OutOfFuel);
        }
        let ty = self.resolve(ty);
        match self.node(ty) {
            Node::Var(w) => Ok(w.0 == var.0),
            Node::Fun(a, r) => self.occurs_either(var, a, r, fuel - 1),
            Node::Record(row) => self.occurs(var, row, fuel - 1),
            Node::RowCons(_, t, p, rest) => {
                match self.occurs_either(var, t, p, fuel - 1) {
                    Ok(false) => {}
                    other => return other,
                }
                self.occurs(var, rest, fuel - 1)
            }
            _ => Ok(false),
        }
    }

    fn occurs_either(
        &self,
        var: VarId,
        a: NodeId,
        b: NodeId,
        fuel: u32,
    ) -> Result<bool, UnifyError> {
        match self.occurs(var, a, fuel) {
            Ok(false) => self.occurs(var, b, fuel),
            other => other,
        }
    }

    /// Checks that `ty` holds no function and marks its variables `Eq`.
    fn require_eq(&mut self, ty: NodeId, fuel: u32) -> Result<(), UnifyError> {
        if fuel == 0 {
            return Err(UnifyError::OutOfFuel);
        }
        let ty = self.resolve(ty);
        match self.node(ty) {
            Node::Var(w) => {
                if matches!(self.sort(w), Sort::Any) {
                    self.sorts[w.0 as usize] = Sort::Eq;
                    self.trail.push(TrailEntry::MadeEq(w));
                }
                Ok(())
            }
            Node::Fun(_, _) => Err(UnifyError::NotEq { ty }),
            Node::Record(row) => self.require_eq(row, fuel - 1),
            Node::RowCons(_, t, _, rest) => {
                if let Err(e) = self.require_eq(t, fuel - 1) {
                    return Err(e);
                }
                self.require_eq(rest, fuel - 1)
            }
            _ => Ok(()),
        }
    }
}

#[cfg(test)]
mod tests;
