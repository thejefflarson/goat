//! A function's locals, shared: two that are never in use at the same time get one slot when
//! their wasm types match. An engine allows a function only [`MAX_LOCALS`], and lowering gives
//! every binding and temporary a local of its own.

use std::collections::{HashMap, HashSet};

use wasm_encoder::{Instruction, ValType};

use crate::{Code, EmitError};
use goat_mir::Backend;

/// Parameters included (wasmparser's `MAX_WASM_FUNCTION_LOCALS`).
const MAX_LOCALS: usize = 50_000;

/// The stretch of `code` during which a declared local holds a value.
#[derive(Clone, Copy)]
struct Life {
    first: usize,
    last: usize,
    /// Whether some read can see the zero a local starts with.
    needs_zero: bool,
}

/// Renumbers the declared locals of `code` (those after the `params`) and returns the types of
/// the slots they now share. Parameters keep their slots to themselves.
pub(crate) fn share(
    params: u32,
    declared: &[ValType],
    code: &mut Code,
) -> Result<Vec<ValType>, EmitError> {
    let lives = lives(params, declared.len(), code);
    let (slots, types) = assign(declared, &lives);
    if params as usize + types.len() > MAX_LOCALS {
        return Err(EmitError::Unsupported(
            Backend::Wasm,
            "a function that needs more than 50000 locals at once",
        ));
    }
    for instr in code {
        if let Instruction::LocalGet(l) | Instruction::LocalSet(l) | Instruction::LocalTee(l) =
            instr
            && let Some(declared) = l.checked_sub(params)
        {
            *l = params + slots[declared as usize];
        }
    }
    Ok(types)
}

/// Linear scan: in the order lives begin, each takes a slot whose last life has ended. A life
/// that reads the initial zero takes a slot nothing has written.
fn assign(declared: &[ValType], lives: &[Option<Life>]) -> (Vec<u32>, Vec<ValType>) {
    let mut starts: Vec<(Life, usize)> = lives
        .iter()
        .enumerate()
        .filter_map(|(local, life)| life.map(|life| (life, local)))
        .collect();
    let mut ends: Vec<(usize, usize)> = starts.iter().map(|&(life, l)| (life.last, l)).collect();
    starts.sort_unstable_by_key(|&(life, local)| (life.first, local));
    ends.sort_unstable();

    let mut slots = vec![0; declared.len()];
    let mut types = Vec::new();
    let mut free: HashMap<ValType, Vec<u32>> = HashMap::new();
    let mut ended = ends.into_iter().peekable();
    for (life, local) in starts {
        while let Some((_, done)) = ended.next_if(|&(last, _)| last < life.first) {
            free.entry(declared[done]).or_default().push(slots[done]);
        }
        let ty = declared[local];
        let reused = match life.needs_zero {
            true => None,
            false => free.get_mut(&ty).and_then(Vec::pop),
        };
        slots[local] = reused.unwrap_or_else(|| {
            types.push(ty);
            types.len() as u32 - 1
        });
    }
    (slots, types)
}

/// Where each declared local is first and last used. Code runs forwards except round a loop, so
/// a local used inside a loop is in use for the whole of the outermost one.
fn lives(params: u32, count: usize, code: &[Instruction]) -> Vec<Option<Life>> {
    let mut lives: Vec<Option<Life>> = vec![None; count];
    let mut written = Written::new(count);
    let mut depth = 0;
    let mut outer_loop = None;
    let mut in_loop: Vec<usize> = Vec::new();
    for (at, instr) in code.iter().enumerate() {
        let (l, reads) = match *instr {
            Instruction::LocalGet(l) => (l, true),
            Instruction::LocalSet(l) | Instruction::LocalTee(l) => (l, false),
            Instruction::Block(_) | Instruction::If(_) | Instruction::Loop(_) => {
                if matches!(instr, Instruction::Loop(_)) && outer_loop.is_none() {
                    outer_loop = Some((at, depth));
                }
                depth += 1;
                written.open(matches!(instr, Instruction::If(_)));
                continue;
            }
            Instruction::Else => {
                written.otherwise();
                continue;
            }
            Instruction::End => {
                depth -= 1;
                written.close();
                if outer_loop.is_some_and(|(_, at_depth)| at_depth == depth) {
                    outer_loop = None;
                    for local in in_loop.drain(..) {
                        if let Some(life) = &mut lives[local] {
                            life.last = at;
                        }
                    }
                }
                continue;
            }
            _ => continue,
        };
        let Some(local) = l.checked_sub(params).map(|l| l as usize) else {
            continue;
        };
        let start = outer_loop.map_or(at, |(start, _)| start);
        let life = lives[local].get_or_insert(Life {
            first: start,
            last: at,
            needs_zero: false,
        });
        life.first = life.first.min(start);
        life.last = at;
        if outer_loop.is_some() {
            in_loop.push(local);
        }
        if reads {
            life.needs_zero |= !written.has(local);
        } else {
            written.add(local);
        }
    }
    lives
}

/// The locals every path to the current instruction has written.
struct Written {
    has: Vec<bool>,
    /// The locals in `has`, in the order they joined it.
    order: Vec<usize>,
    frames: Vec<Frame>,
}

struct Frame {
    /// The length of `order` when the frame opened.
    start: usize,
    is_if: bool,
    /// What the first arm of an `if` wrote, once its `else` is reached.
    then: Option<HashSet<usize>>,
}

impl Written {
    fn new(count: usize) -> Self {
        Written {
            has: vec![false; count],
            order: Vec::new(),
            frames: Vec::new(),
        }
    }

    fn has(&self, local: usize) -> bool {
        self.has[local]
    }

    fn add(&mut self, local: usize) {
        if !std::mem::replace(&mut self.has[local], true) {
            self.order.push(local);
        }
    }

    fn open(&mut self, is_if: bool) {
        self.frames.push(Frame {
            start: self.order.len(),
            is_if,
            then: None,
        });
    }

    fn forget_from(&mut self, start: usize) -> Vec<usize> {
        let forgotten = self.order.split_off(start);
        for &local in &forgotten {
            self.has[local] = false;
        }
        forgotten
    }

    fn otherwise(&mut self) {
        if let Some(start) = self.frames.last().map(|f| f.start) {
            let then = self.forget_from(start).into_iter().collect();
            if let Some(frame) = self.frames.last_mut() {
                frame.then = Some(then);
            }
        }
    }

    /// A write inside a frame counts after it only when both arms of an `if` make it. A `block`
    /// or `loop` can be left early, and an `if` with one arm can be skipped.
    fn close(&mut self) {
        let Some(frame) = self.frames.pop() else {
            return;
        };
        let inside = self.forget_from(frame.start);
        if let (true, Some(then)) = (frame.is_if, frame.then) {
            for local in inside.into_iter().filter(|l| then.contains(l)) {
                self.add(local);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Instruction::{Else, End, I32Const, LocalGet, LocalSet, Loop};
    use wasm_encoder::BlockType;

    /// The slot of each of `count` declared `i32` locals, numbered after one parameter.
    fn shared(count: usize, mut code: Code) -> (Vec<u32>, usize) {
        let before = code.clone();
        let types = share(1, &vec![ValType::I32; count], &mut code).expect("fits");
        let mut slots = vec![0; count];
        for (old, new) in before.iter().zip(&code) {
            if let (LocalGet(a) | LocalSet(a), LocalGet(b) | LocalSet(b)) = (old, new)
                && *a > 0
            {
                slots[*a as usize - 1] = *b;
            }
        }
        (slots, types.len())
    }

    fn set(local: u32) -> [Instruction<'static>; 2] {
        [I32Const(1), LocalSet(local)]
    }

    fn if_() -> Instruction<'static> {
        Instruction::If(BlockType::Empty)
    }

    #[test]
    fn a_slot_is_taken_over_after_its_last_use() {
        let code = [set(1), set(1)]
            .into_iter()
            .flatten()
            .chain([LocalGet(1)])
            .chain(set(2))
            .chain([LocalGet(2)])
            .collect();
        assert_eq!(shared(2, code), (vec![1, 1], 1));
    }

    #[test]
    fn locals_in_use_together_stay_apart() {
        let code = [set(1), set(2)]
            .into_iter()
            .flatten()
            .chain([LocalGet(1), LocalGet(2)])
            .collect();
        assert_eq!(shared(2, code), (vec![1, 2], 2));
    }

    #[test]
    fn a_local_used_round_a_loop_is_in_use_for_the_whole_loop() {
        let code = [
            &set(1)[..],
            &[Loop(BlockType::Empty), LocalGet(1)],
            &set(2),
            &[LocalGet(2), End],
        ]
        .concat();
        assert_eq!(shared(2, code), (vec![1, 2], 2));
    }

    #[test]
    fn a_local_written_on_one_path_keeps_the_zero_it_starts_with() {
        let code = [
            &set(1)[..],
            &[LocalGet(1), I32Const(0), if_()],
            &set(2),
            &[End, LocalGet(2)],
        ]
        .concat();
        assert_eq!(shared(2, code), (vec![1, 2], 2));
    }

    #[test]
    fn a_local_written_on_both_arms_takes_over_a_slot() {
        let code = [
            &set(1)[..],
            &[LocalGet(1), I32Const(0), if_()],
            &set(2),
            &[Else],
            &set(2),
            &[End, LocalGet(2)],
        ]
        .concat();
        assert_eq!(shared(2, code), (vec![1, 1], 1));
    }

    #[test]
    fn locals_of_different_types_never_share() {
        let mut code: Code = [set(1), [LocalGet(1), Instruction::Drop], set(2)]
            .into_iter()
            .flatten()
            .collect();
        let types = share(1, &[ValType::I32, ValType::I64], &mut code).expect("fits");
        assert_eq!(types, [ValType::I32, ValType::I64]);
    }
}
