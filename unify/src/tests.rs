use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tree {
    Base(Base),
    Fun(Box<Tree>, Box<Tree>),
    Var(u32),
    Record(Box<Tree>),
    Row {
        fields: Vec<(u32, Tree, Tree)>,
        tail: Option<u32>,
    },
    Yes,
    No,
}

const MAX_DEPTH: u32 = 500;

fn tree(s: &Store, id: NodeId, depth: u32) -> Tree {
    assert!(depth < MAX_DEPTH, "resolution does not terminate: cycle");
    let id = s.resolve(id);
    match s.node(id) {
        Node::Base(b) => Tree::Base(b),
        Node::Fun(a, r) => Tree::Fun(
            Box::new(tree(s, a, depth + 1)),
            Box::new(tree(s, r, depth + 1)),
        ),
        Node::Var(v) => Tree::Var(v.0),
        Node::Record(row) => Tree::Record(Box::new(row_tree(s, row, depth + 1))),
        Node::PresYes => Tree::Yes,
        Node::PresNo => Tree::No,
        Node::RowEmpty | Node::RowCons(..) => row_tree(s, id, depth),
    }
}

fn row_tree(s: &Store, id: NodeId, depth: u32) -> Tree {
    let mut fields = Vec::new();
    let mut cur = s.resolve(id);
    let mut steps = depth;
    let tail = loop {
        assert!(steps < MAX_DEPTH, "row does not terminate: cycle");
        steps += 1;
        match s.node(cur) {
            Node::RowCons(l, t, p, rest) => {
                let pres = tree(s, p, steps);
                if pres != Tree::No {
                    fields.push((l.0, tree(s, t, steps), pres));
                }
                cur = s.resolve(rest);
            }
            Node::Var(v) => break Some(v.0),
            _ => break None,
        }
    };
    fields.sort_by_key(|f| f.0);
    Tree::Row { fields, tail }
}

fn int(s: &mut Store) -> NodeId {
    s.base(Base::Int)
}

fn boolean(s: &mut Store) -> NodeId {
    s.base(Base::Bool)
}

fn closed(s: &mut Store, fields: &[(u32, NodeId)]) -> NodeId {
    let mut row = s.row_empty();
    for (l, t) in fields.iter().rev() {
        row = s.row_field(Label(*l), *t, row);
    }
    s.record(row)
}

#[test]
fn base_types() {
    let mut s = Store::new();
    let (a, b, c) = (int(&mut s), int(&mut s), boolean(&mut s));
    assert!(s.unify(a, b).is_ok());
    let err = s.unify(a, c).unwrap_err();
    assert!(matches!(err.error, UnifyError::Mismatch { .. }));
}

#[test]
fn variable_binds_and_resolves() {
    let mut s = Store::new();
    let v = s.fresh_var(Sort::Any);
    let i = int(&mut s);
    s.unify(v, i).unwrap();
    assert_eq!(tree(&s, v, 0), Tree::Base(Base::Int));
}

#[test]
fn variables_unify_with_each_other() {
    let mut s = Store::new();
    let (v, w) = (s.fresh_var(Sort::Any), s.fresh_var(Sort::Any));
    s.unify(v, w).unwrap();
    let i = int(&mut s);
    s.unify(w, i).unwrap();
    assert_eq!(tree(&s, v, 0), Tree::Base(Base::Int));
}

#[test]
fn functions_unify_pointwise() {
    let mut s = Store::new();
    let (v, i, b) = (s.fresh_var(Sort::Any), int(&mut s), boolean(&mut s));
    let f1 = s.fun(v, b);
    let f2 = s.fun(i, b);
    s.unify(f1, f2).unwrap();
    assert_eq!(tree(&s, v, 0), Tree::Base(Base::Int));

    let (i, b) = (int(&mut s), boolean(&mut s));
    let g1 = s.fun(i, b);
    let g2 = s.fun(b, b);
    assert!(s.unify(g1, g2).is_err());
}

#[test]
fn occurs_check_refuses_a_cycle() {
    let mut s = Store::new();
    let v = s.fresh_var(Sort::Any);
    let i = int(&mut s);
    let f = s.fun(v, i);
    let err = s.unify(v, f).unwrap_err();
    assert!(matches!(err.error, UnifyError::Occurs { .. }));
    assert_eq!(s.resolve(v), v);
}

#[test]
fn occurs_check_sees_through_bindings_and_rows() {
    let mut s = Store::new();
    let (a, b) = (s.fresh_var(Sort::Any), s.fresh_var(Sort::Any));
    let i = int(&mut s);
    let fa = s.fun(b, i);
    s.unify(a, fa).unwrap();
    let rec = closed(&mut s, &[(0, a)]);
    let err = s.unify(b, rec).unwrap_err();
    assert!(matches!(err.error, UnifyError::Occurs { .. }));
}

#[test]
fn fuel_exhaustion_is_an_error_value() {
    let mut s = Store::new();
    let mut left = int(&mut s);
    let mut right = int(&mut s);
    for _ in 0..50 {
        let i = int(&mut s);
        left = s.fun(left, i);
        right = s.fun(right, i);
    }
    let err = s.unify_with_fuel(left, right, 10).unwrap_err();
    assert_eq!(err.error, UnifyError::OutOfFuel);
    assert!(s.unify_with_fuel(left, right, 0).is_err());
    assert!(s.unify_with_fuel(left, right, 1000).is_ok());
}

#[test]
fn closed_rows_ignore_field_order() {
    let mut s = Store::new();
    let (i, b) = (int(&mut s), boolean(&mut s));
    let r1 = closed(&mut s, &[(0, i), (1, b)]);
    let r2 = closed(&mut s, &[(1, b), (0, i)]);
    s.unify(r1, r2).unwrap();
}

#[test]
fn closed_rows_with_different_fields_fail() {
    let mut s = Store::new();
    let i = int(&mut s);
    let r1 = closed(&mut s, &[(0, i), (1, i)]);
    let r2 = closed(&mut s, &[(0, i)]);
    let err = s.unify(r1, r2).unwrap_err();
    assert!(matches!(
        err.error,
        UnifyError::MissingField {
            label: Label(1),
            ..
        }
    ));
    let r3 = closed(&mut s, &[(2, i)]);
    assert!(s.unify(r2, r3).is_err());
}

#[test]
fn field_types_must_agree() {
    let mut s = Store::new();
    let (i, b) = (int(&mut s), boolean(&mut s));
    let r1 = closed(&mut s, &[(0, i)]);
    let r2 = closed(&mut s, &[(0, b)]);
    assert!(s.unify(r1, r2).is_err());
}

#[test]
fn open_row_takes_the_missing_fields() {
    let mut s = Store::new();
    let (i, b) = (int(&mut s), boolean(&mut s));
    let rho = s.fresh_var(Sort::Any);
    let open_row = s.row_field(Label(0), i, rho);
    let open = s.record(open_row);
    let full = closed(&mut s, &[(0, i), (1, b)]);
    s.unify(open, full).unwrap();
    assert_eq!(
        tree(&s, rho, 0),
        Tree::Row {
            fields: vec![(1, Tree::Base(Base::Bool), Tree::Yes)],
            tail: None
        }
    );
}

#[test]
fn two_open_rows_share_a_fresh_tail() {
    let mut s = Store::new();
    let (i, b) = (int(&mut s), boolean(&mut s));
    let (rho, sigma) = (s.fresh_var(Sort::Any), s.fresh_var(Sort::Any));
    let row1 = s.row_field(Label(0), i, rho);
    let row2 = s.row_field(Label(1), b, sigma);
    let (r1, r2) = (s.record(row1), s.record(row2));
    s.unify(r1, r2).unwrap();
    assert_eq!(tree(&s, r1, 0), tree(&s, r2, 0));
}

#[test]
fn rows_sharing_a_tail_but_differing_in_fields_fail() {
    let mut s = Store::new();
    let (i, b) = (int(&mut s), boolean(&mut s));
    let rho = s.fresh_var(Sort::Any);
    let row1 = s.row_field(Label(0), i, rho);
    let row2 = s.row_field(Label(1), b, rho);
    let (r1, r2) = (s.record(row1), s.record(row2));
    assert!(s.unify(r1, r2).is_err());
}

#[test]
fn uncertain_field_may_be_absent_from_a_closed_row() {
    let mut s = Store::new();
    let i = int(&mut s);
    let empty = s.row_empty();
    let maybe = s.row_maybe(Label(0), i, empty);
    let with_maybe = s.record(maybe);
    let without = closed(&mut s, &[]);
    s.unify(with_maybe, without).unwrap();
    assert_eq!(tree(&s, with_maybe, 0), tree(&s, without, 0));
}

#[test]
fn certain_field_cannot_be_absent() {
    let mut s = Store::new();
    let i = int(&mut s);
    let with = closed(&mut s, &[(0, i)]);
    let without = closed(&mut s, &[]);
    let err = s.unify(with, without).unwrap_err();
    assert!(matches!(err.error, UnifyError::MissingField { .. }));
}

#[test]
fn uncertain_field_becomes_certain_against_a_present_one() {
    let mut s = Store::new();
    let i = int(&mut s);
    let empty = s.row_empty();
    let maybe = s.row_maybe(Label(0), i, empty);
    let with_maybe = s.record(maybe);
    let with = closed(&mut s, &[(0, i)]);
    s.unify(with_maybe, with).unwrap();
    let Node::Record(row) = s.node(with_maybe) else {
        panic!("not a record")
    };
    let Node::RowCons(_, _, pres, _) = s.node(s.resolve(row)) else {
        panic!("not a field")
    };
    assert_eq!(s.resolve(pres), s.pres_yes());
}

#[test]
fn eq_variable_refuses_functions() {
    let mut s = Store::new();
    let v = s.fresh_var(Sort::Eq);
    let i = int(&mut s);
    let f = s.fun(i, i);
    let err = s.unify(v, f).unwrap_err();
    assert!(matches!(err.error, UnifyError::NotEq { .. }));
    let b = boolean(&mut s);
    s.unify(v, b).unwrap();
}

#[test]
fn eq_sort_spreads_to_variables_it_meets() {
    let mut s = Store::new();
    let (eq, any) = (s.fresh_var(Sort::Eq), s.fresh_var(Sort::Any));
    s.unify(any, eq).unwrap();
    let i = int(&mut s);
    let f = s.fun(i, i);
    assert!(s.unify(any, f).is_err());

    let (eq, inner) = (s.fresh_var(Sort::Eq), s.fresh_var(Sort::Any));
    let rec = closed(&mut s, &[(0, inner)]);
    s.unify(eq, rec).unwrap();
    let Node::Var(inner_var) = s.node(inner) else {
        panic!("not a variable")
    };
    assert_eq!(s.sort(inner_var), Sort::Eq);
    assert!(s.unify(inner, f).is_err());
}

#[test]
fn failure_carries_the_mark_and_rollback_restores() {
    let mut s = Store::new();
    let (v, w) = (s.fresh_var(Sort::Any), s.fresh_var(Sort::Any));
    let (i, b) = (int(&mut s), boolean(&mut s));
    let f1 = s.fun(v, w);
    let f2 = s.fun(i, b);
    s.unify(f1, f2).unwrap();
    let start = s.mark();

    let (x, y) = (s.fresh_var(Sort::Any), s.fresh_var(Sort::Any));
    let g1 = s.fun(x, y);
    let g2 = s.fun(i, i);
    s.unify(g1, g2).unwrap();
    let h1 = s.fun(x, i);
    let h2 = s.fun(b, i);
    let before = s.mark();
    let err = s.unify(h1, h2).unwrap_err();
    assert_eq!(err.mark, before);

    s.rollback(start);
    assert_eq!(s.resolve(x), x);
    assert_eq!(tree(&s, v, 0), Tree::Base(Base::Int));
}

#[test]
fn resolve_at_sees_the_past() {
    let mut s = Store::new();
    let v = s.fresh_var(Sort::Any);
    let (i, b) = (int(&mut s), boolean(&mut s));
    let w = s.fresh_var(Sort::Any);
    s.unify(w, b).unwrap();
    let before = s.mark();
    s.unify(v, i).unwrap();
    assert_eq!(s.resolve_at(v, before), v);
    assert_eq!(s.resolve(v), i);
    assert_eq!(s.resolve_at(w, before), b);
}

#[test]
fn rollback_cuts_shortcuts_through_undone_bindings() {
    let mut s = Store::new();
    let vars: Vec<NodeId> = (0..4).map(|_| s.fresh_var(Sort::Any)).collect();
    s.unify(vars[0], vars[1]).unwrap();
    s.unify(vars[1], vars[2]).unwrap();
    let mark = s.mark();
    s.unify(vars[2], vars[3]).unwrap();
    let i = int(&mut s);
    s.unify(vars[0], i).unwrap();
    assert_eq!(s.resolve(vars[0]), i);

    s.rollback(mark);
    assert_eq!(s.resolve(vars[0]), vars[2]);
    assert_eq!(s.resolve(vars[1]), vars[2]);
    assert_eq!(s.resolve(vars[3]), vars[3]);
}

#[test]
fn long_chains_resolve_after_compression() {
    let mut s = Store::new();
    let vars: Vec<NodeId> = (0..2000).map(|_| s.fresh_var(Sort::Any)).collect();
    for pair in vars.windows(2) {
        s.unify(pair[0], pair[1]).unwrap();
    }
    let i = int(&mut s);
    s.unify(vars[0], i).unwrap();
    for v in &vars {
        s.unify(*v, i).unwrap();
        assert_eq!(s.resolve(*v), i);
        assert_eq!(s.resolve_at(*v, Mark(0)), *v);
    }
}

fn shuffled(labels: &[u32], rng: &mut Rng) -> Vec<u32> {
    let mut out = labels.to_vec();
    for i in (1..out.len()).rev() {
        out.swap(i, rng.below(i as u64 + 1) as usize);
    }
    out
}

fn typed_row(s: &mut Store, labels: &[u32], tail: NodeId, int: NodeId, boolean: NodeId) -> NodeId {
    let mut row = tail;
    for l in labels.iter().rev() {
        let ty = if l % 2 == 0 { int } else { boolean };
        row = s.row_field(Label(*l), ty, row);
    }
    s.record(row)
}

#[test]
fn closed_rows_unify_in_any_field_order() {
    for seed in 1..40u64 {
        let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let mut s = Store::new();
        let (i, b) = (int(&mut s), boolean(&mut s));
        let labels: Vec<u32> = (0..30).collect();
        let (e1, e2) = (s.row_empty(), s.row_empty());
        let r1 = typed_row(&mut s, &shuffled(&labels, &mut rng), e1, i, b);
        let r2 = typed_row(&mut s, &shuffled(&labels, &mut rng), e2, i, b);
        s.unify(r1, r2).unwrap();
        assert_eq!(tree(&s, r1, 0), tree(&s, r2, 0));
    }
}

#[test]
fn open_rows_in_different_orders_exchange_their_fields() {
    for seed in 1..40u64 {
        let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let mut s = Store::new();
        let (i, b) = (int(&mut s), boolean(&mut s));
        let both: Vec<u32> = (0..10).collect();
        let only1: Vec<u32> = (10..16).collect();
        let only2: Vec<u32> = (16..24).collect();
        let (rho, sigma) = (s.fresh_var(Sort::Any), s.fresh_var(Sort::Any));
        let first = [shuffled(&both, &mut rng), only1.clone()].concat();
        let second = [only2.clone(), shuffled(&both, &mut rng)].concat();
        let r1 = typed_row(&mut s, &shuffled(&first, &mut rng), rho, i, b);
        let r2 = typed_row(&mut s, &shuffled(&second, &mut rng), sigma, i, b);
        s.unify(r1, r2).unwrap();
        let (t1, t2) = (tree(&s, r1, 0), tree(&s, r2, 0));
        assert_eq!(t1, t2);
        let Tree::Record(row) = t1 else { panic!() };
        let Tree::Row { fields, .. } = *row else {
            panic!()
        };
        assert_eq!(fields.len(), 24);
    }
}

#[test]
fn reordered_rows_still_check_field_types() {
    let mut s = Store::new();
    let (i, b) = (int(&mut s), boolean(&mut s));
    let (e1, e2) = (s.row_empty(), s.row_empty());
    let r1 = typed_row(&mut s, &[0, 2, 4, 6], e1, i, b);
    let r2 = typed_row(&mut s, &[6, 4, 3, 0], e2, i, b);
    assert!(s.unify(r1, r2).is_err());
}

#[test]
fn reordered_rows_sharing_an_open_tail_fail() {
    let mut s = Store::new();
    let (i, b) = (int(&mut s), boolean(&mut s));
    let rho = s.fresh_var(Sort::Any);
    let r1 = typed_row(&mut s, &[0, 2, 4], rho, i, b);
    let r2 = typed_row(&mut s, &[6, 2, 0], rho, i, b);
    assert!(s.unify(r1, r2).is_err());
}

#[test]
fn wide_reversed_rows_unify() {
    let mut s = Store::new();
    let (i, b) = (int(&mut s), boolean(&mut s));
    let labels: Vec<u32> = (0..3000).collect();
    let reversed: Vec<u32> = labels.iter().rev().copied().collect();
    let (e1, e2) = (s.row_empty(), s.row_empty());
    let r1 = typed_row(&mut s, &labels, e1, i, b);
    let r2 = typed_row(&mut s, &reversed, e2, i, b);
    s.unify(r1, r2).unwrap();
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        (self.next() >> 11) % n
    }
}

struct Gen {
    rng: Rng,
    tvars: Vec<NodeId>,
    rvars: Vec<NodeId>,
    pvars: Vec<NodeId>,
}

const LABELS: u32 = 4;

impl Gen {
    fn new(s: &mut Store, seed: u64) -> Gen {
        let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let mut tvars = Vec::new();
        for _ in 0..4 {
            let sort = if rng.below(4) == 0 {
                Sort::Eq
            } else {
                Sort::Any
            };
            tvars.push(s.fresh_var(sort));
        }
        let rvars = (0..3).map(|_| s.fresh_var(Sort::Any)).collect();
        let pvars = (0..2).map(|_| s.fresh_var(Sort::Any)).collect();
        Gen {
            rng,
            tvars,
            rvars,
            pvars,
        }
    }

    fn pick(&mut self, pool: &[NodeId]) -> NodeId {
        pool[self.rng.below(pool.len() as u64) as usize]
    }

    fn ty(&mut self, s: &mut Store, depth: u32) -> NodeId {
        let limit = if depth == 0 { 2 } else { 6 };
        match self.rng.below(limit) {
            0 => {
                let b = [Base::Int, Base::Bool][self.rng.below(2) as usize];
                s.base(b)
            }
            1 => {
                let pool = self.tvars.clone();
                self.pick(&pool)
            }
            2 | 3 => {
                let (a, r) = (self.ty(s, depth - 1), self.ty(s, depth - 1));
                s.fun(a, r)
            }
            _ => {
                let row = self.row(s, depth - 1);
                s.record(row)
            }
        }
    }

    fn row(&mut self, s: &mut Store, depth: u32) -> NodeId {
        let mut labels = Vec::new();
        for l in 0..LABELS {
            if self.rng.below(2) == 0 {
                labels.push(l);
            }
        }
        for i in (1..labels.len()).rev() {
            let j = self.rng.below(i as u64 + 1) as usize;
            labels.swap(i, j);
        }
        let mut row = if self.rng.below(2) == 0 {
            s.row_empty()
        } else {
            let pool = self.rvars.clone();
            self.pick(&pool)
        };
        for l in labels {
            let t = self.ty(s, depth.saturating_sub(1));
            let pres = match self.rng.below(6) {
                0 => {
                    let pool = self.pvars.clone();
                    self.pick(&pool)
                }
                1 => s.fresh_var(Sort::Any),
                _ => s.pres_yes(),
            };
            row = s.row_cons(Label(l), t, pres, row);
        }
        row
    }

    fn pair(&mut self, s: &mut Store) -> (NodeId, NodeId) {
        let a = self.ty(s, 3);
        let b = self.ty(s, 3);
        (a, b)
    }
}

#[test]
fn successful_unification_equates_both_sides() {
    let (mut ok, mut failed) = (0, 0);
    for seed in 0..4000 {
        let mut s = Store::new();
        let mut g = Gen::new(&mut s, seed);
        let (a, b) = g.pair(&mut s);
        match s.unify(a, b) {
            Ok(()) => {
                ok += 1;
                assert_eq!(tree(&s, a, 0), tree(&s, b, 0), "seed {seed}");
            }
            Err(f) => {
                failed += 1;
                assert_ne!(f.error, UnifyError::OutOfFuel, "seed {seed}");
            }
        }
    }
    assert!(ok > 200 && failed > 200, "ok {ok}, failed {failed}");
}

#[test]
fn unification_succeeds_in_either_order() {
    for seed in 0..4000 {
        let mut s1 = Store::new();
        let (a, b) = Gen::new(&mut s1, seed).pair(&mut s1);
        let mut s2 = Store::new();
        let (a2, b2) = Gen::new(&mut s2, seed).pair(&mut s2);
        assert_eq!(
            s1.unify(a, b).is_ok(),
            s2.unify(b2, a2).is_ok(),
            "seed {seed}"
        );
    }
}

#[test]
fn rolled_back_failures_leave_inputs_unbound() {
    for seed in 0..2000 {
        let mut s = Store::new();
        let mut g = Gen::new(&mut s, seed);
        let (a, b) = g.pair(&mut s);
        let before = (tree(&s, a, 0), tree(&s, b, 0));
        if let Err(f) = s.unify(a, b) {
            s.rollback(f.mark);
            assert_eq!((tree(&s, a, 0), tree(&s, b, 0)), before, "seed {seed}");
        }
    }
}

#[test]
fn occurs_check_refuses_every_generated_cycle() {
    for seed in 0..2000 {
        let mut s = Store::new();
        let mut g = Gen::new(&mut s, seed);
        let v = s.fresh_var(Sort::Any);
        let t = g.ty(&mut s, 2);
        let wrapped = match seed % 3 {
            0 => s.fun(v, t),
            1 => s.fun(t, v),
            _ => {
                let empty = s.row_empty();
                let row = s.row_field(Label(0), v, empty);
                s.record(row)
            }
        };
        let err = s.unify(v, wrapped).unwrap_err();
        assert!(
            matches!(err.error, UnifyError::Occurs { .. }),
            "seed {seed}: {:?}",
            err.error
        );
        assert_eq!(s.resolve(v), v);
    }
}

#[test]
fn small_fuel_never_panics() {
    for seed in 0..2000 {
        let mut s = Store::new();
        let (a, b) = Gen::new(&mut s, seed).pair(&mut s);
        let _ = s.unify_with_fuel(a, b, (seed % 12) as u32);
    }
}

#[test]
fn check_room_accepts_lengths_below_the_id_limit() {
    check_room(0);
    check_room(u32::MAX as usize - 1);
}

#[test]
#[should_panic]
fn check_room_rejects_the_last_id() {
    check_room(u32::MAX as usize);
}

#[test]
#[should_panic]
fn check_room_rejects_lengths_beyond_the_id_limit() {
    check_room(u32::MAX as usize + 1);
}
