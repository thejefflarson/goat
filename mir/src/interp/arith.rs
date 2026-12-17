use super::{InterpError, Value};
use crate::mir::*;

pub(super) fn int_op(op: IntOp, a: Value, b: Value) -> Result<Value, InterpError> {
    let (Value::Int(a), Value::Int(b)) = (a, b) else {
        return Err(InterpError::Malformed("int operands"));
    };
    let result = match op {
        IntOp::Add => a.checked_add(b),
        IntOp::Sub => a.checked_sub(b),
        IntOp::Mul => a.checked_mul(b),
        IntOp::Div | IntOp::FloorDiv | IntOp::Mod if b == 0 => {
            return Err(InterpError::Trap(DIVISION_BY_ZERO.into()));
        }
        IntOp::Div => a.checked_div(b),
        IntOp::FloorDiv => floor_div(a, b),
        IntOp::Mod => floor_mod(a, b),
    };
    result
        .map(Value::Int)
        .ok_or_else(|| InterpError::Trap(INT_OVERFLOW.into()))
}

/// `a // b`, rounding toward negative infinity. `None` on overflow
/// (`i64::MIN // -1`) or a zero divisor.
#[inline(never)]
pub(super) fn floor_div(a: i64, b: i64) -> Option<i64> {
    let quotient = a.checked_div(b)?;
    let remainder = a % b;
    Some(if remainder != 0 && (remainder < 0) != (b < 0) {
        quotient - 1
    } else {
        quotient
    })
}

/// `a % b`, with the sign of `b`. `None` for a zero divisor.
#[inline(never)]
pub(super) fn floor_mod(a: i64, b: i64) -> Option<i64> {
    if b == -1 {
        return Some(0);
    }
    let remainder = a.checked_rem(b)?;
    Some(if remainder != 0 && (remainder < 0) != (b < 0) {
        remainder + b
    } else {
        remainder
    })
}

/// An `IntToFloat` or `FloatFn` node applied to its operand's value.
#[inline(never)]
pub(super) fn convert(profile: Profile, node: &Expr, value: Value) -> Result<Value, InterpError> {
    match (node, value) {
        (Expr::IntToFloat(_), Value::Int(n)) => Ok(Value::Float(profile.round_float(n as f64))),
        (Expr::FloatFn(FloatFn::Sqrt, _), Value::Float(x)) => {
            Ok(Value::Float(profile.round_float(x.sqrt())))
        }
        (Expr::FloatFn(FloatFn::Truncate, _), Value::Float(x)) => {
            let whole = x.trunc();
            // `-2^63 <= whole < 2^63` is false for NaN too.
            if (-TWO_POW_63..TWO_POW_63).contains(&whole) && profile.fits_int(whole as i64) {
                Ok(Value::Int(whole as i64))
            } else {
                Err(InterpError::Trap(NOT_A_WHOLE_NUMBER.into()))
            }
        }
        _ => Err(InterpError::Malformed("conversion of the wrong type")),
    }
}

pub(super) const TWO_POW_63: f64 = 9_223_372_036_854_775_808.0;

pub(super) fn float_op(op: FloatOp, a: Value, b: Value) -> Result<Value, InterpError> {
    let (Value::Float(a), Value::Float(b)) = (a, b) else {
        return Err(InterpError::Malformed("float operands"));
    };
    Ok(Value::Float(match op {
        FloatOp::Add => a + b,
        FloatOp::Sub => a - b,
        FloatOp::Mul => a * b,
        FloatOp::Div => a / b,
        FloatOp::FloorDiv => floor_div_float(a, b),
        FloatOp::Mod => mod_float(a, b),
    }))
}

/// CPython's `float_divmod` (`Objects/floatobject.c`), minus its zero-divisor
/// error: Rust's `%` on `f64` is C's `fmod`.
pub(super) fn divmod_float(a: f64, b: f64) -> (f64, f64) {
    let mut modulus = a % b;
    let mut quotient = (a - modulus) / b;
    if modulus != 0.0 {
        if (b < 0.0) != (modulus < 0.0) {
            modulus += b;
            quotient -= 1.0;
        }
    } else {
        modulus = 0.0_f64.copysign(b);
    }
    let floored = if quotient != 0.0 {
        let floor = quotient.floor();
        if quotient - floor > 0.5 {
            floor + 1.0
        } else {
            floor
        }
    } else {
        0.0_f64.copysign(a / b)
    };
    (floored, modulus)
}

pub(super) fn floor_div_float(a: f64, b: f64) -> f64 {
    if b == 0.0 {
        a / b
    } else {
        divmod_float(a, b).0
    }
}

pub(super) fn mod_float(a: f64, b: f64) -> f64 {
    divmod_float(a, b).1
}

pub(super) fn compare(op: CmpOp, a: Value, b: Value) -> Result<Value, InterpError> {
    use std::cmp::Ordering::*;
    let ord = match (a, b) {
        (Value::Int(a), Value::Int(b)) => a.partial_cmp(&b),
        (Value::Float(a), Value::Float(b)) => a.partial_cmp(&b),
        _ => return Err(InterpError::Malformed("comparison operands")),
    };
    Ok(Value::Bool(match op {
        CmpOp::Eq => ord == Some(Equal),
        CmpOp::Ne => ord != Some(Equal),
        CmpOp::Lt => ord == Some(Less),
        CmpOp::Le => matches!(ord, Some(Less | Equal)),
        CmpOp::Gt => ord == Some(Greater),
        CmpOp::Ge => matches!(ord, Some(Greater | Equal)),
    }))
}
