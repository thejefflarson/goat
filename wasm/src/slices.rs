//! `join_text` and `byte_slice` as module functions: each builds its result
//! with one allocation, so the call sites stay a few instructions.

use wasm_encoder::{BlockType, Function, Instruction, ValType};

use crate::{Code, assemble, layout, memarg, retain};
use goat_abi::layout::MAX_REQUEST;

/// What the two functions call.
pub struct Runtime {
    pub alloc: u32,
    pub counting: crate::Counting,
    /// Code that traps the program with each message `StrSlice` documents, in
    /// that order.
    pub slice_traps: [Code; 4],
}

/// `join(a: i32, b: i32) -> i32`: a new string of `a`'s bytes then `b`'s, or
/// the other operand, retained, when one is empty. A total that wraps or passes
/// `MAX_REQUEST` reaches `alloc` as a request it refuses.
pub fn join(rt: &Runtime) -> Function {
    use Instruction::*;
    let (a, b, len_a, len_b, total, ptr) = (0, 1, 2, 3, 4, 5);
    let len_at = memarg(layout::STR_LEN, 2);
    let mut code: Code = vec![
        LocalGet(a),
        I32Load(len_at),
        LocalSet(len_a),
        LocalGet(b),
        I32Load(len_at),
        LocalSet(len_b),
    ];
    for (empty, other) in [(len_a, b), (len_b, a)] {
        code.extend([LocalGet(empty), I32Eqz, If(BlockType::Empty)]);
        retain(rt.counting, other, &mut code);
        code.extend([LocalGet(other), Return, End]);
    }
    code.extend([
        LocalGet(len_a),
        LocalGet(len_b),
        I32Add,
        LocalSet(total),
        I32Const(-1),
        LocalGet(total),
        I32Const(layout::STR_BYTES as i32),
        I32Add,
        LocalGet(total),
        LocalGet(len_a),
        I32LtU,
        LocalGet(total),
        I32Const(MAX_REQUEST as i32),
        I32GtU,
        I32Or,
        Select,
        Call(rt.alloc),
        LocalSet(ptr),
        LocalGet(ptr),
        LocalGet(total),
        I32Store(len_at),
    ]);
    for (from, offset, len) in [(a, None, len_a), (b, Some(len_a), len_b)] {
        code.extend([LocalGet(ptr), I32Const(layout::STR_BYTES as i32), I32Add]);
        if let Some(offset) = offset {
            code.extend([LocalGet(offset), I32Add]);
        }
        code.extend([
            LocalGet(from),
            I32Const(layout::STR_BYTES as i32),
            I32Add,
            LocalGet(len),
            MemoryCopy {
                src_mem: 0,
                dst_mem: 0,
            },
        ]);
    }
    code.push(LocalGet(ptr));
    assemble(Function::new([(4, ValType::I32)]), &code)
}

/// `slice(s: i32, start: Int, count: Int) -> i32`: a new string of `count`
/// bytes from `start`, trapping as `Expr::StrSlice` documents. `wide` is the
/// `Int` width: `i64` on the desktop profile, `i32` otherwise. The range is
/// checked as `count > len - start` so no sum can wrap, and the cut checks read
/// a byte only inside the string.
pub fn slice(rt: &Runtime, wide: bool) -> Function {
    use Instruction::*;
    let int = if wide { ValType::I64 } else { ValType::I32 };
    let (s, start, count) = (0, 1, 2);
    let (len, start32, count32, end, ptr, len_int) = (3, 4, 5, 6, 7, 8);
    let (zero, less, greater, minus) = if wide {
        (I64Const(0), I64LtS, I64GtU, I64Sub)
    } else {
        (I32Const(0), I32LtS, I32GtU, I32Sub)
    };
    let narrow = |from| {
        let mut code = vec![LocalGet(from)];
        if wide {
            code.push(I32WrapI64);
        }
        code
    };
    let len_at = memarg(layout::STR_LEN, 2);
    let trap_when = |code: &mut Code, condition: Code, message: usize| {
        code.extend(condition);
        code.push(If(BlockType::Empty));
        code.extend(rt.slice_traps[message].iter().cloned());
        code.push(End);
    };
    let mut code: Code = vec![LocalGet(s), I32Load(len_at), LocalSet(len), LocalGet(len)];
    if wide {
        code.push(I64ExtendI32U);
    }
    code.push(LocalSet(len_int));
    trap_when(
        &mut code,
        vec![LocalGet(count), zero.clone(), less.clone()],
        0,
    );
    trap_when(&mut code, vec![LocalGet(start), zero, less], 1);
    trap_when(
        &mut code,
        vec![LocalGet(start), LocalGet(len_int), greater.clone()],
        2,
    );
    trap_when(
        &mut code,
        vec![
            LocalGet(count),
            LocalGet(len_int),
            LocalGet(start),
            minus,
            greater,
        ],
        2,
    );
    for (local, from) in [(start32, start), (count32, count)] {
        code.extend(narrow(from));
        code.push(LocalSet(local));
    }
    code.extend([LocalGet(start32), LocalGet(count32), I32Add, LocalSet(end)]);
    for at in [start32, end] {
        code.extend([LocalGet(at), LocalGet(len), I32LtU, If(BlockType::Empty)]);
        trap_when(
            &mut code,
            vec![
                LocalGet(s),
                LocalGet(at),
                I32Add,
                I32Load8U(memarg(layout::STR_BYTES, 0)),
                I32Const(0xC0),
                I32And,
                I32Const(0x80),
                I32Eq,
            ],
            3,
        );
        code.push(End);
    }
    code.extend([
        LocalGet(count32),
        I32Const(layout::STR_BYTES as i32),
        I32Add,
        Call(rt.alloc),
        LocalSet(ptr),
        LocalGet(ptr),
        LocalGet(count32),
        I32Store(len_at),
        LocalGet(ptr),
        I32Const(layout::STR_BYTES as i32),
        I32Add,
        LocalGet(s),
        I32Const(layout::STR_BYTES as i32),
        I32Add,
        LocalGet(start32),
        I32Add,
        LocalGet(count32),
        MemoryCopy {
            src_mem: 0,
            dst_mem: 0,
        },
        LocalGet(ptr),
    ]);
    assemble(Function::new([(5, ValType::I32), (1, int)]), &code)
}
