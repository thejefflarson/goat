use super::*;

impl<'p> FuncCx<'_, 'p> {
    pub(crate) fn literal_len(&self, data: DataId) -> Result<usize, EmitError> {
        let bytes = self.program.data.get(data.0 as usize);
        bytes
            .map(Vec::len)
            .ok_or(EmitError::Malformed("unknown data"))
    }

    pub(crate) fn string_address(&self, data: DataId) -> Result<u32, EmitError> {
        self.shared
            .strings
            .get(data.0 as usize)
            .copied()
            .ok_or(EmitError::Malformed("unknown data"))
    }

    /// The wasm local holding the string `x`.
    pub(crate) fn string(&self, x: Local) -> Result<u32, EmitError> {
        match self.pointer(x)? {
            (index, HeapKind::Str) => Ok(index),
            _ => Err(EmitError::Malformed("expected a string")),
        }
    }

    /// The wasm local holding the `Int` `x`.
    pub(crate) fn int_local(&self, x: Local) -> Result<u32, EmitError> {
        match self.scope.get(&x) {
            Some(&(Some(index), MTy::Int)) => Ok(index),
            Some(_) => Err(EmitError::Malformed("expected an Int")),
            None => Err(EmitError::UnboundLocal(x)),
        }
    }

    pub(crate) fn handle(&self, x: Local) -> Result<u32, EmitError> {
        match self.pointer(x)? {
            (index, HeapKind::Handle(_)) => Ok(index),
            _ => Err(EmitError::Malformed("expected a handle")),
        }
    }

    /// An `i32` on the stack as an `Int`.
    pub(crate) fn widen_unsigned(&self, out: &mut Code) {
        if self.program.profile == Profile::Desktop {
            out.push(Instruction::I64ExtendI32U);
        }
    }

    /// Leaves the byte of the string in local `s` at the 0-based position in
    /// the `Int` local `position` as an `Int`, trapping outside the string. One
    /// unsigned comparison of `position` against the length covers both ends: a
    /// negative position wraps to a huge index.
    pub(crate) fn string_byte(
        &mut self,
        s: u32,
        position: Local,
        out: &mut Code,
    ) -> Result<(), EmitError> {
        use Instruction::*;
        let &(position, ty) = self
            .scope
            .get(&position)
            .ok_or(EmitError::UnboundLocal(position))?;
        let (Some(position), MTy::Int) = (position, ty) else {
            return Err(EmitError::Malformed("byte position is not an Int"));
        };
        let wide = self.program.profile == Profile::Desktop;
        let index = self.scratch(if wide { ValType::I64 } else { ValType::I32 });
        out.extend([
            LocalGet(position),
            LocalTee(index),
            LocalGet(s),
            I32Load(memarg(layout::STR_LEN, 2)),
        ]);
        self.widen_unsigned(out);
        out.push(if wide { I64GeU } else { I32GeU });
        self.trap_if(BYTE_OUT_OF_RANGE, out)?;
        out.push(LocalGet(s));
        out.push(LocalGet(index));
        if wide {
            out.push(I32WrapI64);
        }
        out.extend([I32Add, I32Load8U(memarg(layout::STR_BYTES, 0))]);
        self.widen_unsigned(out);
        Ok(())
    }

    /// Leaves the number of code points in the string in local `s` as an
    /// `Int`: the bytes that are not UTF-8 continuation bytes.
    pub(crate) fn string_chars(&mut self, s: u32, out: &mut Code) {
        use Instruction::*;
        let (len, i, count) = (
            self.scratch(ValType::I32),
            self.scratch(ValType::I32),
            self.scratch(ValType::I32),
        );
        out.extend([
            LocalGet(s),
            I32Load(memarg(layout::STR_LEN, 2)),
            LocalSet(len),
            I32Const(0),
            LocalSet(i),
            I32Const(0),
            LocalSet(count),
            Block(BlockType::Empty),
            Loop(BlockType::Empty),
            LocalGet(i),
            LocalGet(len),
            I32GeU,
            BrIf(1),
        ]);
        self.is_lead_byte(s, i, out);
        out.extend([
            LocalGet(count),
            I32Add,
            LocalSet(count),
            LocalGet(i),
            I32Const(1),
            I32Add,
            LocalSet(i),
            Br(0),
            End,
            End,
            LocalGet(count),
        ]);
        self.widen_unsigned(out);
    }

    /// Leaves 1 when the byte at offset `at` of the string in local `s` is not
    /// a UTF-8 continuation byte, else 0. The caller keeps `at` inside it.
    pub(crate) fn is_lead_byte(&self, s: u32, at: u32, out: &mut Code) {
        use Instruction::*;
        out.extend([
            LocalGet(s),
            LocalGet(at),
            I32Add,
            I32Load8U(memarg(layout::STR_BYTES, 0)),
            I32Const(0xC0),
            I32And,
            I32Const(0x80),
            I32Ne,
        ]);
    }

    /// Leaves a new string (`rc = 1`) holding the code point at the 0-based
    /// position in the `Int` local `position` of the string in local `s`,
    /// trapping outside the string. The scan counts `position` down to zero as
    /// an unsigned number, so a negative position is a huge count that runs off
    /// the end. Every read is checked against the header's length, so the
    /// copy stays inside the string even when it is not valid UTF-8.
    pub(crate) fn string_char(
        &mut self,
        s: u32,
        position: Local,
        out: &mut Code,
    ) -> Result<(), EmitError> {
        use Instruction::*;
        let &(position, ty) = self
            .scope
            .get(&position)
            .ok_or(EmitError::UnboundLocal(position))?;
        let (Some(position), MTy::Int) = (position, ty) else {
            return Err(EmitError::Malformed("character position is not an Int"));
        };
        let wide = self.program.profile == Profile::Desktop;
        let (one, sub, eqz) = if wide {
            (I64Const(1), I64Sub, I64Eqz)
        } else {
            (I32Const(1), I32Sub, I32Eqz)
        };
        let skip = self.scratch(if wide { ValType::I64 } else { ValType::I32 });
        let (len, start, end, size, copy, ptr) = (
            self.scratch(ValType::I32),
            self.scratch(ValType::I32),
            self.scratch(ValType::I32),
            self.scratch(ValType::I32),
            self.scratch(ValType::I32),
            self.scratch(ValType::I32),
        );
        out.extend([
            LocalGet(position),
            LocalSet(skip),
            LocalGet(s),
            I32Load(memarg(layout::STR_LEN, 2)),
            LocalSet(len),
            I32Const(0),
            LocalSet(start),
            Block(BlockType::Empty),
            Loop(BlockType::Empty),
            LocalGet(start),
            LocalGet(len),
            I32GeU,
        ]);
        self.trap_if(BYTE_OUT_OF_RANGE, out)?;
        self.is_lead_byte(s, start, out);
        out.extend([
            If(BlockType::Empty),
            LocalGet(skip),
            eqz,
            BrIf(2),
            LocalGet(skip),
            one,
            sub,
            LocalSet(skip),
            End,
            LocalGet(start),
            I32Const(1),
            I32Add,
            LocalSet(start),
            Br(0),
            End,
            End,
            LocalGet(start),
            I32Const(1),
            I32Add,
            LocalSet(end),
            Block(BlockType::Empty),
            Loop(BlockType::Empty),
            LocalGet(end),
            LocalGet(len),
            I32GeU,
            BrIf(1),
        ]);
        self.is_lead_byte(s, end, out);
        out.extend([
            BrIf(1),
            LocalGet(end),
            I32Const(1),
            I32Add,
            LocalSet(end),
            Br(0),
            End,
            End,
            LocalGet(end),
            LocalGet(start),
            I32Sub,
            LocalSet(size),
            LocalGet(size),
            I32Const(layout::STR_BYTES as i32),
            I32Add,
            Call(self.shared.alloc_fn),
            LocalSet(ptr),
            LocalGet(ptr),
            LocalGet(size),
            I32Store(memarg(layout::STR_LEN, 2)),
            I32Const(0),
            LocalSet(copy),
            Block(BlockType::Empty),
            Loop(BlockType::Empty),
            LocalGet(copy),
            LocalGet(size),
            I32GeU,
            BrIf(1),
            LocalGet(ptr),
            LocalGet(copy),
            I32Add,
            LocalGet(s),
            LocalGet(start),
            I32Add,
            LocalGet(copy),
            I32Add,
            I32Load8U(memarg(layout::STR_BYTES, 0)),
            I32Store8(memarg(layout::STR_BYTES, 0)),
            LocalGet(copy),
            I32Const(1),
            I32Add,
            LocalSet(copy),
            Br(0),
            End,
            End,
            LocalGet(ptr),
        ]);
        Ok(())
    }

    /// Leaves 1 when the strings in locals `a` and `b` hold the same bytes,
    /// else 0: equal lengths first, then a byte-by-byte loop.
    pub(crate) fn string_equal(&mut self, a: u32, b: u32, out: &mut Code) {
        use Instruction::*;
        let (len, i) = (self.scratch(ValType::I32), self.scratch(ValType::I32));
        let len_at = memarg(layout::STR_LEN, 2);
        let byte_at = memarg(layout::STR_BYTES, 0);
        out.extend([
            LocalGet(a),
            I32Load(len_at),
            LocalTee(len),
            LocalGet(b),
            I32Load(len_at),
            I32Eq,
            If(BlockType::Result(ValType::I32)),
            I32Const(0),
            LocalSet(i),
            Block(BlockType::Result(ValType::I32)),
            Loop(BlockType::Empty),
            LocalGet(i),
            LocalGet(len),
            I32GeU,
            If(BlockType::Empty),
            I32Const(1),
            Br(2),
            End,
            LocalGet(a),
            LocalGet(i),
            I32Add,
            I32Load8U(byte_at),
            LocalGet(b),
            LocalGet(i),
            I32Add,
            I32Load8U(byte_at),
            I32Ne,
            If(BlockType::Empty),
            I32Const(0),
            Br(2),
            End,
            LocalGet(i),
            I32Const(1),
            I32Add,
            LocalSet(i),
            Br(0),
            End,
            Unreachable,
            End,
            Else,
            I32Const(0),
            End,
        ]);
    }
}
