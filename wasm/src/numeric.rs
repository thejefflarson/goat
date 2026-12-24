use super::*;

impl<'p> FuncCx<'_, 'p> {
    pub(crate) fn int_to_float(&mut self, operand: Ty, out: &mut Code) -> Result<Ty, EmitError> {
        match operand {
            Some(MTy::Int) => {
                out.push(match self.program.profile {
                    Profile::Desktop => Instruction::F64ConvertI64S,
                    Profile::Embedded => Instruction::F32ConvertI32S,
                });
                Ok(Some(MTy::Float))
            }
            Some(_) => Err(EmitError::Malformed("conversion of a non-int")),
            None => Ok(None),
        }
    }

    pub(crate) fn float_op(&mut self, op: FloatOp, out: &mut Code) {
        let helper = match op {
            FloatOp::FloorDiv => Helper::FloorDiv,
            FloatOp::Mod => Helper::FloorMod,
            _ => return self.float_arith(op, out),
        };
        let call = Instruction::Call(self.shared.helper(helper));
        match self.program.profile {
            Profile::Desktop => out.push(call),
            Profile::Embedded => {
                let divisor = self.scratch(ValType::F32);
                out.extend([
                    Instruction::LocalSet(divisor),
                    Instruction::F64PromoteF32,
                    Instruction::LocalGet(divisor),
                    Instruction::F64PromoteF32,
                    call,
                    Instruction::F32DemoteF64,
                ]);
            }
        }
    }

    pub(crate) fn float_arith(&self, op: FloatOp, out: &mut Code) {
        out.push(match (self.program.profile, op) {
            (Profile::Desktop, FloatOp::Add) => Instruction::F64Add,
            (Profile::Desktop, FloatOp::Sub) => Instruction::F64Sub,
            (Profile::Desktop, FloatOp::Mul) => Instruction::F64Mul,
            (Profile::Desktop, FloatOp::Div) => Instruction::F64Div,
            (Profile::Embedded, FloatOp::Add) => Instruction::F32Add,
            (Profile::Embedded, FloatOp::Sub) => Instruction::F32Sub,
            (Profile::Embedded, FloatOp::Mul) => Instruction::F32Mul,
            (Profile::Embedded, FloatOp::Div) => Instruction::F32Div,
            (_, FloatOp::FloorDiv | FloatOp::Mod) => unreachable!("lowered to a helper call"),
        });
    }

    pub(crate) fn compare(
        &self,
        op: CmpOp,
        ta: Ty,
        tb: Ty,
        out: &mut Code,
    ) -> Result<Ty, EmitError> {
        if ta.zip(tb).is_some_and(|(x, y)| x != y) {
            return Err(EmitError::Malformed("comparison operand types differ"));
        }
        let instr = match (self.program.profile, ta.or(tb), op) {
            (Profile::Desktop, Some(MTy::Int), CmpOp::Eq) => Instruction::I64Eq,
            (Profile::Desktop, Some(MTy::Int), CmpOp::Ne) => Instruction::I64Ne,
            (Profile::Desktop, Some(MTy::Int), CmpOp::Lt) => Instruction::I64LtS,
            (Profile::Desktop, Some(MTy::Int), CmpOp::Le) => Instruction::I64LeS,
            (Profile::Desktop, Some(MTy::Int), CmpOp::Gt) => Instruction::I64GtS,
            (Profile::Desktop, Some(MTy::Int), CmpOp::Ge) => Instruction::I64GeS,
            (Profile::Embedded, Some(MTy::Int), CmpOp::Eq) => Instruction::I32Eq,
            (Profile::Embedded, Some(MTy::Int), CmpOp::Ne) => Instruction::I32Ne,
            (Profile::Embedded, Some(MTy::Int), CmpOp::Lt) => Instruction::I32LtS,
            (Profile::Embedded, Some(MTy::Int), CmpOp::Le) => Instruction::I32LeS,
            (Profile::Embedded, Some(MTy::Int), CmpOp::Gt) => Instruction::I32GtS,
            (Profile::Embedded, Some(MTy::Int), CmpOp::Ge) => Instruction::I32GeS,
            (Profile::Desktop, Some(MTy::Float), CmpOp::Eq) => Instruction::F64Eq,
            (Profile::Desktop, Some(MTy::Float), CmpOp::Ne) => Instruction::F64Ne,
            (Profile::Desktop, Some(MTy::Float), CmpOp::Lt) => Instruction::F64Lt,
            (Profile::Desktop, Some(MTy::Float), CmpOp::Le) => Instruction::F64Le,
            (Profile::Desktop, Some(MTy::Float), CmpOp::Gt) => Instruction::F64Gt,
            (Profile::Desktop, Some(MTy::Float), CmpOp::Ge) => Instruction::F64Ge,
            (Profile::Embedded, Some(MTy::Float), CmpOp::Eq) => Instruction::F32Eq,
            (Profile::Embedded, Some(MTy::Float), CmpOp::Ne) => Instruction::F32Ne,
            (Profile::Embedded, Some(MTy::Float), CmpOp::Lt) => Instruction::F32Lt,
            (Profile::Embedded, Some(MTy::Float), CmpOp::Le) => Instruction::F32Le,
            (Profile::Embedded, Some(MTy::Float), CmpOp::Gt) => Instruction::F32Gt,
            (Profile::Embedded, Some(MTy::Float), CmpOp::Ge) => Instruction::F32Ge,
            _ => return Err(EmitError::Malformed("comparison operands")),
        };
        out.push(instr);
        Ok(Some(MTy::Bool))
    }

    /// An `If` once its condition is lowered: both branches, then the block
    /// that picks between them.
    pub(crate) fn branch(
        &mut self,
        then: &Expr,
        els: &Expr,
        out: &mut Code,
    ) -> Result<Ty, EmitError> {
        let mut then_code = Code::new();
        let mut else_code = Code::new();
        let then_ty = self.lower(then, &mut then_code)?;
        let else_ty = self.lower(els, &mut else_code)?;
        let ty = then_ty.or(else_ty);
        out.push(Instruction::If(self.block_type(ty)));
        out.extend(then_code);
        out.push(Instruction::Else);
        out.extend(else_code);
        out.push(Instruction::End);
        if ty.is_none() {
            out.push(Instruction::Unreachable);
        }
        Ok(ty)
    }

    #[inline(never)]
    pub(crate) fn float_fn(
        &mut self,
        function: FloatFn,
        value: Ty,
        out: &mut Code,
    ) -> Result<Ty, EmitError> {
        if value.is_none() {
            return Ok(None);
        }
        match function {
            FloatFn::Sqrt => {
                out.push(match self.program.profile {
                    Profile::Desktop => Instruction::F64Sqrt,
                    Profile::Embedded => Instruction::F32Sqrt,
                });
                Ok(Some(MTy::Float))
            }
            FloatFn::Truncate => {
                self.truncate_to_int(out)?;
                Ok(Some(MTy::Int))
            }
        }
    }

    /// `a op b` on the two `i64`s on the stack, trapping where the result does
    /// not fit: wasm's own `i64` arithmetic would wrap, and `i64.div_s` traps
    /// with no message.
    #[inline(never)]
    pub(crate) fn checked_int(&mut self, op: IntOp, out: &mut Code) -> Result<(), EmitError> {
        if self.program.profile == Profile::Embedded {
            return self.checked_int32(op, out);
        }
        use Instruction::{
            I32Const, I64Add, I64And, I64Const, I64DivS, I64Eq, I64Eqz, I64LtS, I64Mul, I64Ne,
            I64Sub, I64Xor, LocalGet, LocalSet,
        };
        let (a, b) = (self.scratch(ValType::I64), self.scratch(ValType::I64));
        out.extend([LocalSet(b), LocalSet(a)]);
        match op {
            IntOp::Add | IntOp::Sub => {
                let r = self.scratch(ValType::I64);
                // Add overflows when the sum's sign differs from both
                // operands'; Sub when the operands differ in sign and the
                // result's sign differs from the minuend's.
                let (arithmetic, first, second) = match op {
                    IntOp::Add => (I64Add, (a, r), (b, r)),
                    _ => (I64Sub, (a, b), (a, r)),
                };
                out.extend([
                    LocalGet(a),
                    LocalGet(b),
                    arithmetic,
                    LocalSet(r),
                    LocalGet(first.0),
                    LocalGet(first.1),
                    I64Xor,
                    LocalGet(second.0),
                    LocalGet(second.1),
                    I64Xor,
                    I64And,
                    I64Const(0),
                    I64LtS,
                ]);
                self.trap_if(INT_OVERFLOW, out)?;
                out.push(LocalGet(r));
            }
            IntOp::Mul => {
                // Overflow unless a is 0, or a is -1 and b is not the minimum,
                // or dividing the product by a gives b back.
                let flag = BlockType::Result(ValType::I32);
                out.extend([
                    LocalGet(a),
                    I64Eqz,
                    Instruction::If(flag),
                    I32Const(0),
                    Instruction::Else,
                    LocalGet(a),
                    I64Const(-1),
                    I64Eq,
                    Instruction::If(flag),
                    LocalGet(b),
                    I64Const(i64::MIN),
                    I64Eq,
                    Instruction::Else,
                    LocalGet(a),
                    LocalGet(b),
                    I64Mul,
                    LocalGet(a),
                    I64DivS,
                    LocalGet(b),
                    I64Ne,
                    Instruction::End,
                    Instruction::End,
                ]);
                self.trap_if(INT_OVERFLOW, out)?;
                out.extend([LocalGet(a), LocalGet(b), I64Mul]);
            }
            IntOp::Div | IntOp::FloorDiv | IntOp::Mod => self.divide(op, a, b, out)?,
        }
        Ok(())
    }

    /// `a op b` for `Div`, `FloorDiv` and `Mod` on the `i64` locals `a` and
    /// `b`, trapping on a zero divisor and on the one quotient that does not fit.
    pub(crate) fn divide(
        &mut self,
        op: IntOp,
        a: u32,
        b: u32,
        out: &mut Code,
    ) -> Result<(), EmitError> {
        use Instruction::{
            I64Add, I64Const, I64DivS, I64Eq, I64Eqz, I64ExtendI32U, I64RemS, I64Sub, LocalGet,
            LocalSet,
        };
        out.extend([LocalGet(b), I64Eqz]);
        self.trap_if(DIVISION_BY_ZERO, out)?;
        if op != IntOp::Mod {
            // `i64::MIN / -1` is the one quotient that does not fit;
            // as a remainder it is 0, which `i64.rem_s` gives.
            out.extend([
                LocalGet(a),
                I64Const(i64::MIN),
                I64Eq,
                LocalGet(b),
                I64Const(-1),
                I64Eq,
                Instruction::I32And,
            ]);
            self.trap_if(INT_OVERFLOW, out)?;
        }
        match op {
            IntOp::Div => out.extend([LocalGet(a), LocalGet(b), I64DivS]),
            IntOp::FloorDiv => {
                let r = self.scratch(ValType::I64);
                out.extend([LocalGet(a), LocalGet(b), I64DivS]);
                out.extend([LocalGet(a), LocalGet(b), I64RemS, LocalSet(r)]);
                self.rounds_down(r, b, out);
                out.extend([I64ExtendI32U, I64Sub]);
            }
            _ => {
                let r = self.scratch(ValType::I64);
                out.extend([LocalGet(a), LocalGet(b), I64RemS, LocalSet(r)]);
                out.extend([LocalGet(r), LocalGet(b), I64Add, LocalGet(r)]);
                self.rounds_down(r, b, out);
                out.push(Instruction::Select);
            }
        }
        Ok(())
    }

    /// Pushes an `i32`: whether truncating division left the remainder `r`
    /// on the other side of zero from the divisor `b`, so the floor is one
    /// step below the truncated quotient.
    pub(crate) fn rounds_down(&mut self, r: u32, b: u32, out: &mut Code) {
        use Instruction::{I64Const, I64Eqz, I64LtS, I64Xor, LocalGet};
        out.extend([
            LocalGet(r),
            I64Eqz,
            Instruction::I32Eqz,
            LocalGet(r),
            LocalGet(b),
            I64Xor,
            I64Const(0),
            I64LtS,
            Instruction::I32And,
        ]);
    }

    /// Turns the `Float` on the stack into the `Int` with its fraction dropped,
    /// trapping for NaN and for a value the profile's `Int` cannot hold, where
    /// `trunc_f` would trap with no message.
    pub(crate) fn truncate_to_int(&mut self, out: &mut Code) -> Result<(), EmitError> {
        use Instruction::{
            F32Const, F32Ge, F32Lt, F32Trunc, F64Const, F64Ge, F64Lt, F64Trunc, I32And, I32Eqz,
            I32TruncF32S, I64TruncF64S, LocalGet, LocalSet,
        };
        let embedded = self.program.profile == Profile::Embedded;
        let whole = self.scratch(if embedded { ValType::F32 } else { ValType::F64 });
        let (trunc, low, ge, high, lt, convert) = if embedded {
            (
                F32Trunc,
                F32Const((-(2.0_f32.powi(31))).into()),
                F32Ge,
                F32Const(2.0_f32.powi(31).into()),
                F32Lt,
                I32TruncF32S,
            )
        } else {
            (
                F64Trunc,
                F64Const((-(2.0_f64.powi(63))).into()),
                F64Ge,
                F64Const(2.0_f64.powi(63).into()),
                F64Lt,
                I64TruncF64S,
            )
        };
        out.extend([
            trunc,
            LocalSet(whole),
            LocalGet(whole),
            low,
            ge,
            LocalGet(whole),
            high,
            lt,
            I32And,
            I32Eqz,
        ]);
        self.trap_if(NOT_A_WHOLE_NUMBER, out)?;
        out.extend([LocalGet(whole), convert]);
        Ok(())
    }

    /// `checked_int` for `i32` operands: the operation runs in `i64`, where
    /// two `i32`s cannot overflow, and `narrow_int` traps if the result does
    /// not fit back (`-2^31 // -1`, for one).
    pub(crate) fn checked_int32(&mut self, op: IntOp, out: &mut Code) -> Result<(), EmitError> {
        use Instruction::{I64Add, I64ExtendI32S, I64Mul, I64Sub, LocalGet, LocalSet};
        let (a, b) = (self.scratch(ValType::I64), self.scratch(ValType::I64));
        out.extend([I64ExtendI32S, LocalSet(b), I64ExtendI32S, LocalSet(a)]);
        match op {
            IntOp::Add | IntOp::Sub | IntOp::Mul => out.extend([
                LocalGet(a),
                LocalGet(b),
                match op {
                    IntOp::Add => I64Add,
                    IntOp::Sub => I64Sub,
                    _ => I64Mul,
                },
            ]),
            IntOp::Div | IntOp::FloorDiv | IntOp::Mod => self.divide(op, a, b, out)?,
        }
        self.narrow_int(out)
    }

    /// Turns the `i64` on the stack into the profile's `i32` `Int`, trapping
    /// where it does not fit.
    pub(crate) fn narrow_int(&mut self, out: &mut Code) -> Result<(), EmitError> {
        use Instruction::{I32WrapI64, I64ExtendI32S, I64Ne, LocalGet, LocalTee};
        let wide = self.scratch(ValType::I64);
        out.extend([
            LocalTee(wide),
            LocalGet(wide),
            I32WrapI64,
            I64ExtendI32S,
            I64Ne,
        ]);
        self.trap_if(INT_OVERFLOW, out)?;
        out.extend([LocalGet(wide), I32WrapI64]);
        Ok(())
    }

    /// Traps with `message` when the `i32` on the stack is nonzero.
    pub(crate) fn trap_if(&mut self, message: &str, out: &mut Code) -> Result<(), EmitError> {
        out.push(Instruction::If(BlockType::Empty));
        self.trap(message, out)?;
        out.push(Instruction::End);
        Ok(())
    }

    /// Emits `call`, which waits on a result: under a call-depth bound it also
    /// counts the call in `DEPTH_GLOBAL` and traps past the bound.
    pub(crate) fn bound_call(
        &mut self,
        call: Instruction<'static>,
        out: &mut Code,
    ) -> Result<(), EmitError> {
        use Instruction::*;
        let Some(limit) = self.shared.call_depth else {
            out.push(call);
            return Ok(());
        };
        out.extend([
            GlobalGet(DEPTH_GLOBAL),
            I32Const(1),
            I32Add,
            GlobalSet(DEPTH_GLOBAL),
            GlobalGet(DEPTH_GLOBAL),
            I32Const(limit as i32),
            I32GtU,
        ]);
        self.trap_if(STACK_OVERFLOW, out)?;
        out.extend([
            call,
            GlobalGet(DEPTH_GLOBAL),
            I32Const(1),
            I32Sub,
            GlobalSet(DEPTH_GLOBAL),
        ]);
        Ok(())
    }

    #[inline(never)]
    pub(crate) fn trap(&mut self, message: &str, out: &mut Code) -> Result<Ty, EmitError> {
        let address = *self
            .shared
            .trap_messages
            .get(message)
            .ok_or(EmitError::Malformed("trap message not collected"))?;
        self.shared.push_data_address(address, out);
        out.extend([
            Instruction::Call(self.shared.trap_import),
            Instruction::Unreachable,
        ]);
        Ok(None)
    }

    #[inline(never)]
    pub(crate) fn trap_text(&mut self, text: Local, out: &mut Code) -> Result<Ty, EmitError> {
        let text = self.string(text)?;
        out.extend([
            Instruction::LocalGet(text),
            Instruction::Call(self.shared.trap_import),
            Instruction::Unreachable,
        ]);
        Ok(None)
    }

    #[inline(never)]
    pub(crate) fn site(
        &mut self,
        start: usize,
        end: usize,
        out: &mut Code,
    ) -> Result<Ty, EmitError> {
        let number = self
            .shared
            .sites
            .iter()
            .position(|&site| site == (start, end))
            .ok_or(EmitError::Malformed("site not collected"))?;
        out.extend([
            Instruction::I32Const(number as i32 + 1),
            Instruction::GlobalSet(SITE_GLOBAL),
        ]);
        Ok(Some(MTy::Unit))
    }
}
