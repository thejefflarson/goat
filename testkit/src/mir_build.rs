//! Hand-built MIR: small constructors for expressions, functions and programs, for the tests
//! that plant a shape well-typed source cannot express.

use goat_mir::*;
use std::collections::BTreeMap;

pub fn int(n: i64) -> Expr {
    Expr::Const(Const::Int(n))
}

pub fn local(n: u32) -> Expr {
    Expr::Local(Local(n))
}

pub fn let_(n: u32, rhs: Expr, body: Expr) -> Expr {
    Expr::Let(Local(n), Box::new(rhs), Box::new(body))
}

pub fn add(a: Expr, b: Expr) -> Expr {
    Expr::BinInt(IntOp::Add, Box::new(a), Box::new(b))
}

pub fn func(ret: MTy, body: Expr) -> Func {
    Func {
        params: vec![],
        env: None,
        ret,
        body,
        locals: Default::default(),
        borrowed: Default::default(),
    }
}

pub fn program(funcs: Vec<Func>) -> Program {
    Program {
        profile: Profile::Desktop,
        funcs,
        entry: FuncId(0),
        layouts: vec![
            Layout::Record(vec![MTy::Int]),
            Layout::Variant(BTreeMap::from([(0, vec![]), (1, vec![MTy::Int])])),
        ],
        sigs: vec![],
        data: vec![],
        foreign: vec![],
        interactive: None,
        method_sites: vec![],
        task_main: None,
        origins: BTreeMap::new(),
    }
}

pub fn float(x: f64) -> Expr {
    Expr::Const(Const::Float(x))
}

pub fn boolean(b: bool) -> Expr {
    Expr::Const(Const::Bool(b))
}

pub fn bin_float(op: FloatOp, a: Expr, b: Expr) -> Expr {
    Expr::BinFloat(op, Box::new(a), Box::new(b))
}

pub fn sub(a: Expr, b: Expr) -> Expr {
    Expr::BinInt(IntOp::Sub, Box::new(a), Box::new(b))
}

pub fn cmp(op: CmpOp, a: Expr, b: Expr) -> Expr {
    Expr::Cmp(op, Box::new(a), Box::new(b))
}

pub fn if_(c: Expr, t: Expr, e: Expr) -> Expr {
    Expr::If(Box::new(c), Box::new(t), Box::new(e))
}

pub fn call(f: u32, args: Vec<Expr>) -> Expr {
    Expr::CallDirect(FuncId(f), args)
}

pub fn func_with(params: Vec<(u32, MTy)>, ret: MTy, body: Expr) -> Func {
    Func {
        params: params.into_iter().map(|(n, t)| (Local(n), t)).collect(),
        env: None,
        ret,
        body,
        locals: Default::default(),
        borrowed: Default::default(),
    }
}

pub const RECORD: LayoutId = LayoutId(0);
pub const VARIANT: LayoutId = LayoutId(1);

pub fn record_ty() -> MTy {
    MTy::Ptr(HeapKind::Record(RECORD))
}

/// A record with a computed field: a record of constants alone is one shared
/// immortal cell, which these tests need to be a real allocation.
pub fn alloc_record(n: i64) -> Expr {
    Expr::AllocRecord(RECORD, vec![add(int(n), int(0))])
}

pub fn mul(a: Expr, b: Expr) -> Expr {
    Expr::BinInt(IntOp::Mul, Box::new(a), Box::new(b))
}

pub fn drop_(n: u32) -> Expr {
    Expr::Drop(Local(n))
}

pub fn call_closure(closure: Expr, args: Vec<Expr>) -> Expr {
    Expr::CallClosure(Box::new(closure), args)
}

pub fn closure_ty(sig: u32) -> MTy {
    MTy::Ptr(HeapKind::Closure(SigId(sig)))
}

/// A closure body whose environment is `env` and whose signature is `SigId(0)`.
pub fn closure_fn(
    params: Vec<(u32, MTy)>,
    env: u32,
    captures: Vec<MTy>,
    ret: MTy,
    body: Expr,
) -> Func {
    Func {
        env: Some(Env {
            local: Local(env),
            sig: SigId(0),
            captures,
        }),
        ..func_with(params, ret, body)
    }
}

pub const FNS: LayoutId = LayoutId(2);

/// Adds signature 0, `(sig_params) -> Int`, and a record of two such closures.
pub fn with_closures(mut p: Program, sig_params: Vec<MTy>) -> Program {
    p.sigs = vec![Sig {
        params: sig_params,
        ret: MTy::Int,
    }];
    p.layouts
        .push(Layout::Record(vec![closure_ty(0), closure_ty(0)]));
    p
}

pub fn foreign_fn(name: &str, params: Vec<MTy>, ret: MTy) -> ForeignFn {
    ForeignFn {
        module: "test".into(),
        name: name.into(),
        params,
        ret,
    }
}

/// `StrJoin` and `StrSlice` over literals: "héllo" joined to " wörld" (13
/// bytes), the "é" cut out of the join (2), and that joined to the empty
/// string (2, the same object, retained). It gives 13 + 2 + 2 = 17 and
/// allocates twice.
pub fn text_building() -> Program {
    let drops = [7, 5, 2, 6, 1, 0];
    let tail = drops
        .into_iter()
        .zip(10..)
        .fold(local(8), |rest, (x, at)| let_(at, drop_(x), rest));
    let body = let_(
        0,
        Expr::StrLit(DataId(0)),
        let_(
            1,
            Expr::StrLit(DataId(1)),
            let_(
                2,
                Expr::StrJoin(Local(0), Local(1)),
                let_(
                    3,
                    int(1),
                    let_(
                        4,
                        int(2),
                        let_(
                            5,
                            Expr::StrSlice(Local(2), Local(3), Local(4)),
                            let_(
                                6,
                                Expr::StrLit(DataId(2)),
                                let_(
                                    7,
                                    Expr::StrJoin(Local(5), Local(6)),
                                    let_(
                                        8,
                                        add(
                                            Expr::StrLen(Local(2)),
                                            add(Expr::StrLen(Local(7)), Expr::StrLen(Local(5))),
                                        ),
                                        tail,
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let mut p = program(vec![func(MTy::Int, body)]);
    p.data = ["h\u{e9}llo", " w\u{f6}rld", ""]
        .map(|s| s.as_bytes().to_vec())
        .to_vec();
    p
}

/// The layout of `field_replacement`'s cell: a record of one field that holds a record.
pub const CELL: LayoutId = LayoutId(2);

/// `SetField` over a pointer field: a cell holds `{1}`, a second reference to that record is
/// taken, the cell's field is replaced by `{2}`, and both records are read. The replaced record
/// lives on in the second reference, so it gives `1 * 10 + 2` and allocates three objects.
pub fn field_replacement() -> Program {
    let body = let_(
        0,
        Expr::AllocRecord(CELL, vec![alloc_record(1)]),
        let_(
            1,
            Expr::Field(Local(0), 0),
            let_(
                2,
                Expr::SetField(Local(0), 0, Box::new(alloc_record(2))),
                let_(
                    3,
                    Expr::Field(Local(0), 0),
                    let_(
                        4,
                        add(
                            mul(Expr::Field(Local(1), 0), int(10)),
                            Expr::Field(Local(3), 0),
                        ),
                        let_(5, drop_(3), let_(6, drop_(1), let_(7, drop_(0), local(4)))),
                    ),
                ),
            ),
        ),
    );
    let mut p = program(vec![func(MTy::Int, body)]);
    p.layouts.push(Layout::Record(vec![record_ty()]));
    p
}

/// A block of `links` links, each of which allocates two cells, takes the fields of one,
/// unpacks the other and frees both: one long run of every node whose body carries on a block.
pub fn long_block(links: u32) -> Expr {
    (0..links).rev().fold(int(0), |rest, link| {
        let at = link * 6;
        let [record_, field, variant, payload, freed, spent] =
            std::array::from_fn(|i| at + i as u32);
        let frees = let_(
            freed,
            Expr::Free(Local(record_)),
            let_(spent, Expr::Free(Local(variant)), rest),
        );
        let unpack = Expr::Unpack(Local(variant), 1, vec![Local(payload)], Box::new(frees));
        let alloc = Expr::AllocVariant(LayoutId(1), 1, vec![int(1)]);
        let take = Expr::TakeFields(
            Local(record_),
            vec![(0, Local(field))],
            Box::new(let_(variant, alloc, unpack)),
        );
        let_(record_, alloc_record(1), take)
    })
}
