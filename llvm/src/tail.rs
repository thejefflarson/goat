//! Tail calls on the native backend (ADR 0042, D4). A function that tail-calls
//! itself becomes a loop. A group of functions joined by direct tail calls
//! becomes one function with a `which` argument and a `switch`, so mutual
//! recursion is a loop too. Every other tail call is `musttail call tailcc`, or,
//! on a target whose backend cannot guarantee one, a bounce through the
//! trampoline below.
//!
//! A `tailcc` signature keeps its arguments in registers. Apple clang's
//! aarch64 backend, at -O1 and above, returns from a `tailcc` function with
//! stack arguments without popping them, so a call passes the arguments past
//! the register budget through the instance's spill area instead. The area is
//! one set of words per instance: a caller stores them after it has evaluated
//! every argument and the callee loads them before it does anything else, and
//! a goat instance is single-threaded, so nothing runs between the two.
//!
//! The trampoline: a tail call that is not a loop stores its arguments in the
//! spill words, stores the address of a thunk for its target in the last spill
//! word, and returns. The thunk loads the arguments and calls the target. Every
//! non-tail call site, and `goat_main`, passes the result of its call through a
//! helper that runs the pending thunk, over and over, until none is pending, so
//! a chain of tail calls runs in constant stack. The last spill word is
//! reserved for the pending thunk, which leaves `SPILL_WORDS - 1` for arguments.
//! A tail call carrying more words than that is an ordinary call that the
//! call-depth bound counts.
//!
//! A call with more spilled arguments than the area holds fills all but the
//! area's last usable word and passes the rest in a block in the caller's
//! frame, whose address goes in that last word; the callee copies the block out
//! before it does anything else. The block dies with the caller's frame, so such
//! a call is never a `musttail` call: it is an ordinary call the depth bound
//! counts (ADR 0042, "Calls wider than the spill area").

use super::heap::CLOSURE_CODE_AT;
use super::*;

/// How many arguments a `tailcc` signature carries in registers, and whether the
/// target guarantees `musttail`. The defaults are the smallest register files
/// of the 64-bit targets goat builds for (x86-64's six integer registers,
/// aarch64's eight vector ones), so one body is right on both.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Abi {
    pub int_registers: usize,
    pub float_registers: usize,
    /// `false` for a target whose LLVM backend cannot tail call (thumbv6m): a
    /// tail call that is not a loop is then an error instead of `musttail`.
    pub musttail: bool,
    /// On a target without `musttail`, a tail call that is not a loop returns to
    /// the nearest non-tail call site, which makes it (ADR 0042, decision 4),
    /// instead of being an error.
    pub trampoline: bool,
    /// The width of a pointer in the target, 32 or 64 (little-endian either way).
    pub pointer_bits: u32,
    /// The calling convention of every goat function: `tailcc` where the
    /// target's backend has it, else `fastcc`, which keeps register arguments
    /// and honors `musttail` when nothing spills to the stack.
    pub convention: &'static str,
}

impl Abi {
    pub const DEFAULT: Abi = Abi {
        int_registers: 6,
        float_registers: 8,
        musttail: true,
        trampoline: false,
        pointer_bits: 64,
        convention: "tailcc",
    };

    /// RV32 with no floating-point registers (ilp32): a `float` argument travels
    /// in an integer register, so the two budgets share the eight a-registers.
    /// LLVM's RISC-V backend has no `tailcc`, and `musttail` under another
    /// convention needs identical prototypes, so only loops are tail calls.
    pub const RISCV32: Abi = Abi {
        int_registers: 6,
        float_registers: 2,
        musttail: false,
        trampoline: true,
        pointer_bits: 32,
        convention: "fastcc",
    };

    /// Thumb-1 (the RP2040's Cortex-M0+), whose AAPCS passes the first four
    /// words in r0-r3 whatever their type, since there is no FPU. Three integer
    /// plus one float argument fill them. LLVM's Thumb-1 backend cannot tail
    /// call, so a tail call that is not a loop bounces like it does on RISC-V.
    pub const THUMBV6M: Abi = Abi {
        int_registers: 3,
        float_registers: 1,
        musttail: false,
        trampoline: true,
        pointer_bits: 32,
        convention: "fastcc",
    };
}

/// Words in the instance's spill area, as `INSTANCE_FIELDS` declares it.
pub const SPILL_WORDS: usize = 8;

/// The spill word that holds the thunk a tail call left pending, or zero. A
/// target with a trampoline never spills an ordinary argument into it.
const PENDING_WORD: usize = SPILL_WORDS - 1;

/// Where a call argument travels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Spill {
    Register,
    /// This word of the instance's spill area.
    Word(usize),
    /// This word of the block the last usable spill word points to.
    Block(usize),
}

/// What a tail call that bounces through the trampoline calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Bounce {
    Direct(FuncId),
    Closure(SigId),
}

/// Functions emitted as one: `members[i]` runs when `which` is `i`. Each
/// member's parameters sit in `slots`, a parameter taking the first slot of
/// its LLVM type no earlier parameter of the member took.
pub(crate) struct Group {
    pub(crate) name: String,
    pub(crate) members: Vec<FuncId>,
    pub(crate) slots: Vec<&'static str>,
    /// For each member, the slot of each of its parameters (`None` for a `Unit`).
    pub(crate) assigned: Vec<Vec<Option<usize>>>,
    pub(crate) ret: MTy,
}

#[derive(Default)]
pub(crate) struct Plan {
    pub(crate) groups: Vec<Group>,
    member: BTreeMap<FuncId, (usize, usize)>,
    loops: BTreeSet<FuncId>,
    /// Some tail call is neither a loop nor a branch within a group.
    bounces: bool,
}

impl Plan {
    pub(crate) fn new(program: &Program, narrow: bool) -> Plan {
        let mut plan = Plan::default();
        let eligible =
            |id: usize| program.funcs[id].env.is_none() && FuncId(id as u32) != program.entry;
        let mut edges = vec![Vec::new(); program.funcs.len()];
        for (index, func) in program.funcs.iter().enumerate() {
            func.body.for_each_node(&mut |e| {
                let Expr::TailCall(callee, _) = e else { return };
                match callee {
                    Callee::Direct(g) if g.0 as usize == index => {
                        plan.loops.insert(FuncId(index as u32));
                    }
                    Callee::Direct(g) => {
                        let g = g.0 as usize;
                        if g < edges.len() && eligible(index) && eligible(g) {
                            edges[index].push(g);
                        }
                    }
                    Callee::Closure(c) => {
                        if let (Expr::Local(l), Some(env)) = (&**c, &func.env)
                            && *l == env.local
                        {
                            plan.loops.insert(FuncId(index as u32));
                        }
                    }
                }
            });
        }
        for members in components(&edges) {
            let index = plan.groups.len();
            for (i, m) in members.iter().enumerate() {
                plan.member.insert(FuncId(*m as u32), (index, i));
            }
            plan.groups.push(group(program, narrow, index, &members));
        }
        plan.bounces = program
            .funcs
            .iter()
            .enumerate()
            .any(|(index, func)| plan.bounces_in(index, func));
        plan
    }

    fn bounces_in(&self, index: usize, func: &Func) -> bool {
        let mut found = false;
        func.body.for_each_node(&mut |e| {
            let Expr::TailCall(callee, _) = e else { return };
            let loops = match callee {
                Callee::Direct(g) => match (self.group_of(FuncId(index as u32)), self.group_of(*g))
                {
                    (Some((a, _)), Some((b, _))) => a == b,
                    (None, None) => g.0 as usize == index,
                    _ => false,
                },
                Callee::Closure(c) => {
                    matches!((&**c, &func.env), (Expr::Local(l), Some(env)) if *l == env.local)
                }
            };
            found |= !loops;
        });
        found
    }

    pub(crate) fn group_of(&self, f: FuncId) -> Option<(usize, usize)> {
        self.member.get(&f).copied()
    }

    pub(crate) fn loops(&self, f: FuncId) -> bool {
        self.loops.contains(&f)
    }
}

fn group(program: &Program, narrow: bool, index: usize, members: &[usize]) -> Group {
    let mut slots: Vec<&'static str> = Vec::new();
    let mut assigned = Vec::new();
    for &m in members {
        let mut taken = vec![false; slots.len()];
        let mut mine = Vec::new();
        for (_, ty) in &program.funcs[m].params {
            let Some(llty) = llvm_type(narrow, *ty) else {
                mine.push(None);
                continue;
            };
            let slot = match (0..slots.len()).find(|&s| slots[s] == llty && !taken[s]) {
                Some(s) => s,
                None => {
                    slots.push(llty);
                    taken.push(false);
                    slots.len() - 1
                }
            };
            taken[slot] = true;
            mine.push(Some(slot));
        }
        assigned.push(mine);
    }
    Group {
        name: format!("@goat_g{index}"),
        members: members.iter().map(|m| FuncId(*m as u32)).collect(),
        slots,
        assigned,
        ret: program.funcs[members[0]].ret,
    }
}

/// The strongly connected components of `edges` with more than one node, each
/// in ascending order and the components in order of their first node.
fn components(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = edges.len();
    let mut order = Vec::with_capacity(n);
    let mut seen = vec![false; n];
    for root in 0..n {
        if seen[root] {
            continue;
        }
        seen[root] = true;
        let mut stack = vec![(root, 0)];
        while let Some((node, next)) = stack.pop() {
            if let Some(&to) = edges[node].get(next) {
                stack.push((node, next + 1));
                if !seen[to] {
                    seen[to] = true;
                    stack.push((to, 0));
                }
            } else {
                order.push(node);
            }
        }
    }
    let mut back = vec![Vec::new(); n];
    for (from, tos) in edges.iter().enumerate() {
        for &to in tos {
            back[to].push(from);
        }
    }
    let mut component = vec![usize::MAX; n];
    let mut found: Vec<Vec<usize>> = Vec::new();
    for &root in order.iter().rev() {
        if component[root] != usize::MAX {
            continue;
        }
        let id = found.len();
        let mut members = Vec::new();
        let mut stack = vec![root];
        component[root] = id;
        while let Some(node) = stack.pop() {
            members.push(node);
            for &from in &back[node] {
                if component[from] == usize::MAX {
                    component[from] = id;
                    stack.push(from);
                }
            }
        }
        members.sort_unstable();
        found.push(members);
    }
    found.retain(|members| members.len() > 1);
    found.sort();
    found
}

/// The LLVM type of a value, `None` for the erased `Unit`.
pub(crate) fn llvm_type(narrow: bool, ty: MTy) -> Option<&'static str> {
    match ty {
        MTy::Int => Some(if narrow { "i32" } else { "i64" }),
        MTy::Float => Some(if narrow { "float" } else { "double" }),
        MTy::Bool => Some("i1"),
        MTy::Unit => None,
        MTy::Ptr(_) => Some("ptr"),
    }
}

/// Stands for an argument a group member does not take, in a slot it does not use.
const UNUSED: &str = "undef";

/// A branch back to the top of the function being lowered.
struct Edge {
    from: String,
    which: Option<usize>,
    values: Vec<String>,
}

/// The loop at the top of a function: its slots, what they hold when the
/// function is entered, and the tail calls that branch back to it.
pub(crate) struct Loop {
    slots: Vec<&'static str>,
    group: Option<usize>,
    entry: Vec<String>,
    entry_which: String,
    edges: Vec<Edge>,
}

impl Module<'_> {
    /// Whether tail calls that are not loops bounce through the trampoline.
    pub(crate) fn trampolined(&self) -> bool {
        self.options.abi.trampoline && self.plan.bounces
    }

    /// Whether a tail call carrying `words` words bounces through the trampoline;
    /// a wider one is a counted call instead.
    pub(crate) fn bounces_at_all(&self, words: usize) -> bool {
        self.options.abi.trampoline && words <= PENDING_WORD
    }

    /// Spill words an argument may use.
    fn spill_room(&self) -> usize {
        if self.options.abi.trampoline {
            PENDING_WORD
        } else {
            SPILL_WORDS
        }
    }

    /// For each of `tys`, the arguments after a signature's `fixed`
    /// integer-class ones (the instance, the environment, `which`): where each
    /// travels. When more are spilled than the area holds, the last usable word
    /// holds the address of a block carrying the overflow.
    pub(crate) fn spill_plan(&self, fixed: usize, tys: &[&str]) -> Vec<Spill> {
        let abi = self.options.abi;
        let room = self.spill_room();
        let (mut ints, mut floats) = (fixed, 0);
        let in_register: Vec<bool> = tys
            .iter()
            .map(|ty| {
                let (used, budget) = if matches!(*ty, "float" | "double") {
                    (&mut floats, abi.float_registers)
                } else {
                    (&mut ints, abi.int_registers)
                };
                let fits = *used < budget;
                *used += usize::from(fits);
                fits
            })
            .collect();
        let count = in_register.iter().filter(|r| !**r).count();
        let in_words = if count > room { room - 1 } else { room };
        let mut next = 0;
        in_register
            .into_iter()
            .map(|in_register| {
                if in_register {
                    return Spill::Register;
                }
                next += 1;
                if next <= in_words {
                    Spill::Word(next - 1)
                } else {
                    Spill::Block(next - 1 - in_words)
                }
            })
            .collect()
    }

    /// Whether a call with these arguments passes some through a block.
    pub(crate) fn overflows(&self, fixed: usize, tys: &[&str]) -> bool {
        self.spill_plan(fixed, tys)
            .iter()
            .any(|spill| matches!(spill, Spill::Block(_)))
    }

    /// The spill word that holds a block's address.
    fn block_word(&self) -> usize {
        self.spill_room() - 1
    }
}

impl<'a> Module<'a> {
    fn thunk_name(which: Bounce) -> String {
        match which {
            Bounce::Direct(f) => format!("@goat.tail.f{}", f.0),
            Bounce::Closure(sig) => format!("@goat.tail.c{}", sig.0),
        }
    }

    /// The call that runs the tail calls pending after a call that returned
    /// `result`, or `None` when the program has none.
    pub(crate) fn run_pending(
        &mut self,
        ret: MTy,
        result: Option<&str>,
    ) -> Result<Option<String>, EmitError> {
        if !self.trampolined() {
            return Ok(None);
        }
        let ty = self.ret_ty(ret)?;
        self.runners.insert(ty);
        let cc = self.options.abi.convention;
        Ok(Some(match result {
            Some(result) if ret != MTy::Unit => {
                format!("call {cc} {ty} @goat.run_tail.{ty}(ptr %inst, {ty} {result})")
            }
            _ => format!("call {cc} void @goat.run_tail.void(ptr %inst)"),
        }))
    }

    /// The thunks that tail calls name and the loops that run them.
    pub(crate) fn trampoline_text(&mut self) -> Result<String, EmitError> {
        let mut out = String::new();
        for which in std::mem::take(&mut self.bounces) {
            out.push_str(&self.thunk(which)?);
            out.push('\n');
        }
        let slot = instance_slot("spill");
        let cc = self.options.abi.convention;
        for ty in std::mem::take(&mut self.runners) {
            let (params, joined, call, ret) = if ty == "void" {
                (
                    "ptr %inst".to_string(),
                    String::new(),
                    format!("call {cc} void %fn(ptr %inst)"),
                    "ret void".to_string(),
                )
            } else {
                (
                    format!("ptr %inst, {ty} %first"),
                    format!("  %r = phi {ty} [ %first, %entry ], [ %next, %run ]\n"),
                    format!("%next = call {cc} {ty} %fn(ptr %inst)"),
                    format!("ret {ty} %r"),
                )
            };
            let _ = write!(
                out,
                "define internal {cc} {ty} @goat.run_tail.{ty}({params}) nounwind {{\n\
                 entry:\n  br label %check\n\
                 check:\n{joined}  \
                 %at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 {slot}, i32 {PENDING_WORD}\n  \
                 %p = load i64, ptr %at\n  \
                 %pending = icmp ne i64 %p, 0\n  \
                 br i1 %pending, label %run, label %done\n\
                 run:\n  \
                 store i64 0, ptr %at\n  \
                 %fn = inttoptr i64 %p to ptr\n  \
                 {call}\n  br label %check\n\
                 done:\n  {ret}\n}}\n\n"
            );
        }
        Ok(out)
    }

    /// The function a tail call leaves pending: loads the arguments it stored
    /// and calls its target.
    fn thunk(&mut self, which: Bounce) -> Result<String, EmitError> {
        let program = self.program;
        let entry = program.entry;
        let (name, tys, ret) = match which {
            Bounce::Direct(f) => {
                let func = program
                    .funcs
                    .get(f.0 as usize)
                    .ok_or(EmitError::UnknownFunc(f))?;
                let tys: Vec<_> = func.params.iter().map(|(_, ty)| *ty).collect();
                (Self::thunk_name(which), tys, func.ret)
            }
            Bounce::Closure(sig) => {
                let sig = program
                    .sigs
                    .get(sig.0 as usize)
                    .ok_or(EmitError::Malformed("unknown signature"))?;
                (Self::thunk_name(which), sig.params.clone(), sig.ret)
            }
        };
        let narrow = self.narrow();
        let cc = self.options.abi.convention;
        let ret_ty = self.ret_ty(ret)?;
        let mut l = FuncLower::new(self, entry, &program.funcs[entry.0 as usize]);
        let mut word = 0;
        let mut load = |l: &mut FuncLower, ty: &'static str| {
            let at = l.spill_address(word);
            word += 1;
            let loaded = l.emit(format!("load i64, ptr {at}"));
            l.unspill_word(ty, &loaded)
        };
        let env = matches!(which, Bounce::Closure(_)).then(|| load(&mut l, "ptr"));
        let values: Vec<_> = tys
            .iter()
            .map(|ty| match llvm_type(narrow, *ty) {
                Some(llty) => Val::Op(*ty, load(&mut l, llty)),
                None => Val::Unit,
            })
            .collect();
        let call = match (which, env) {
            (Bounce::Direct(f), _) => {
                let (target, prefix, operands) = l.direct_target(f, &values);
                let arguments = l.call_arguments(prefix, &operands)?;
                format!("call {cc} {ret_ty} {target}({arguments})")
            }
            (Bounce::Closure(_), Some(env)) => {
                let word = l.load_i64_at(&env, CLOSURE_CODE_AT);
                let code = l.emit(format!("inttoptr i64 {word} to ptr"));
                let prefix = vec!["ptr %inst".to_string(), format!("ptr {env}")];
                let operands = l.typed_operands(&values);
                let arguments = l.call_arguments(prefix, &operands)?;
                format!("call {cc} {ret_ty} {code}({arguments})")
            }
            (Bounce::Closure(_), None) => return Err(EmitError::Malformed("a closure thunk")),
        };
        if ret == MTy::Unit {
            l.line(call);
            l.line("ret void".to_string());
        } else {
            let result = l.emit(call);
            l.line(format!("ret {ret_ty} {result}"));
        }
        Ok(format!(
            "define internal {cc} {ret_ty} {name}(ptr %inst) nounwind {{\nentry:\n{}{}{}}}\n",
            l.allocas, l.prologue, l.body
        ))
    }
}

impl<'a> FuncLower<'_, 'a> {
    /// The calling convention the target's functions use.
    pub(crate) fn cc(&self) -> &'static str {
        self.module.options.abi.convention
    }

    /// The LLVM type and operand of each value that is not a `Unit`.
    fn typed_operands(&self, values: &[Val]) -> Vec<(&'static str, String)> {
        let narrow = self.module.narrow();
        values
            .iter()
            .filter_map(|value| match value {
                Val::Op(ty, operand) => llvm_type(narrow, *ty).map(|ty| (ty, operand.clone())),
                Val::Unit => None,
            })
            .collect()
    }

    /// The callee, its leading arguments and the rest of them, for a direct
    /// call. A member of a group is called through the group's function, naming
    /// the member in `which`.
    pub(crate) fn direct_target(
        &self,
        callee: FuncId,
        values: &[Val],
    ) -> (String, Vec<String>, Vec<(&'static str, String)>) {
        let Some((index, member)) = self.module.plan.group_of(callee) else {
            let name = self.module.func_name(callee);
            return (
                name,
                vec!["ptr %inst".to_string()],
                self.typed_operands(values),
            );
        };
        let group = &self.module.plan.groups[index];
        let mut operands: Vec<_> = group
            .slots
            .iter()
            .map(|ty| (*ty, UNUSED.to_string()))
            .collect();
        for (slot, value) in group.assigned[member].iter().zip(values) {
            if let (Some(slot), Val::Op(_, operand)) = (slot, value) {
                operands[*slot].1 = operand.clone();
            }
        }
        let prefix = vec!["ptr %inst".to_string(), format!("i32 {member}")];
        (group.name.clone(), prefix, operands)
    }

    pub(crate) fn call(
        &mut self,
        callee: FuncId,
        args: &[Expr],
        tail: bool,
    ) -> Result<Lowered, EmitError> {
        let target = self
            .module
            .program
            .funcs
            .get(callee.0 as usize)
            .ok_or(EmitError::UnknownFunc(callee))?;
        let tys: Vec<_> = target.params.iter().map(|(_, ty)| *ty).collect();
        let Some(values) = self.values(args, &tys)? else {
            return Ok(None);
        };
        if tail && let Some(edge) = self.loop_edge(callee, &values) {
            return Ok(self.branch_back(edge));
        }
        let operands = self.typed_operands(&values);
        if tail && self.module.bounces_at_all(operands.len()) {
            return self.bounce(Bounce::Direct(callee), None, &operands, target.ret);
        }
        let (name, prefix, operands) = self.direct_target(callee, &values);
        let wide = self.passes_a_block(prefix.len(), &operands);
        let arguments = self.call_arguments(prefix, &operands)?;
        let ret = self.module.ret_ty(target.ret)?;
        self.finish_call(
            format!("call {} {ret} {name}({arguments})", self.cc()),
            target.ret,
            tail,
            wide,
        )
    }

    pub(crate) fn call_closure(
        &mut self,
        closure: &Expr,
        args: &[Expr],
        tail: bool,
    ) -> Result<Lowered, EmitError> {
        let Some(callee) = self.expr(closure)? else {
            return Ok(None);
        };
        let Val::Op(MTy::Ptr(HeapKind::Closure(sig_id)), env) = callee else {
            return Err(EmitError::Malformed("callee is not a closure"));
        };
        let sig = self
            .module
            .program
            .sigs
            .get(sig_id.0 as usize)
            .ok_or(EmitError::Malformed("unknown signature"))?;
        if sig.params.len() != args.len() {
            return Err(EmitError::Malformed("closure call arity"));
        }
        let Some(values) = self.values(args, &sig.params)? else {
            return Ok(None);
        };
        let own_env = self.func.env.as_ref().map(|env| env.local);
        if tail && self.looped.is_some() && matches!(closure, Expr::Local(l) if Some(*l) == own_env)
        {
            let values = self
                .typed_operands(&values)
                .into_iter()
                .map(|(_, v)| v)
                .collect();
            let edge = Edge {
                from: String::new(),
                which: None,
                values,
            };
            return Ok(self.branch_back(edge));
        }
        let operands = self.typed_operands(&values);
        if tail && self.module.bounces_at_all(operands.len() + 1) {
            return self.bounce(Bounce::Closure(sig_id), Some(&env), &operands, sig.ret);
        }
        let word = self.load_i64_at(&env, CLOSURE_CODE_AT);
        let code = self.emit(format!("inttoptr i64 {word} to ptr"));
        let prefix = vec!["ptr %inst".to_string(), format!("ptr {env}")];
        let wide = self.passes_a_block(prefix.len(), &operands);
        let arguments = self.call_arguments(prefix, &operands)?;
        let ret = self.module.ret_ty(sig.ret)?;
        self.finish_call(
            format!("call {} {ret} {code}({arguments})", self.cc()),
            sig.ret,
            tail,
            wide,
        )
    }

    fn passes_a_block(&self, fixed: usize, operands: &[(&'static str, String)]) -> bool {
        let tys: Vec<_> = operands.iter().map(|(ty, _)| *ty).collect();
        self.module.overflows(fixed, &tys)
    }

    /// Emits `call`: a tail call, or one that waits on a result. `wide` is a
    /// call that passes arguments in a block of this frame, which a tail call
    /// would pop before the callee reads it.
    pub(crate) fn finish_call(
        &mut self,
        call: String,
        ret: MTy,
        tail: bool,
        wide: bool,
    ) -> Result<Lowered, EmitError> {
        if !tail {
            return Ok(Some(self.bound_call(call, ret)?));
        }
        let abi = self.module.options.abi;
        if wide || !abi.musttail {
            if !abi.musttail && !abi.trampoline {
                return Err(EmitError::Unsupported(
                    Backend::Native,
                    "a tail call on a target without guaranteed tail calls",
                ));
            }
            // Too wide to bounce: an ordinary call the depth bound counts.
            match self.bound_call(call, ret)? {
                Val::Op(ty, operand) => {
                    let ty = self.module.ret_ty(ty)?;
                    self.line(format!("ret {ty} {operand}"));
                }
                Val::Unit => self.line("ret void".to_string()),
            }
            return Ok(None);
        }
        if ret == MTy::Unit {
            self.line(format!("musttail {call}"));
            self.line("ret void".to_string());
        } else {
            let result = self.emit(format!("musttail {call}"));
            let ret = self.module.ret_ty(ret)?;
            self.line(format!("ret {ret} {result}"));
        }
        Ok(None)
    }

    /// A tail call that is not a loop, on a target that cannot guarantee one:
    /// leaves the target's arguments and its thunk pending and returns, so the
    /// non-tail call site that is waiting runs it.
    fn bounce(
        &mut self,
        which: Bounce,
        env: Option<&str>,
        operands: &[(&'static str, String)],
        ret: MTy,
    ) -> Result<Lowered, EmitError> {
        let words: Vec<_> = env
            .map(|env| ("ptr", env.to_string()))
            .into_iter()
            .chain(operands.iter().cloned())
            .collect();
        for (word, (ty, operand)) in words.iter().enumerate() {
            let value = self.spill_word(ty, operand);
            let at = self.spill_address(word);
            self.line(format!("store i64 {value}, ptr {at}"));
        }
        self.module.bounces.insert(which);
        let thunk = Module::thunk_name(which);
        let at = self.spill_address(PENDING_WORD);
        self.line(format!("store i64 ptrtoint (ptr {thunk} to i64), ptr {at}"));
        let ret_ty = self.module.ret_ty(ret)?;
        match self.module.llty(ret)? {
            None => self.line("ret void".to_string()),
            Some("float") => self.line(format!("ret {ret_ty} 0.0")),
            Some("ptr") => self.line(format!("ret {ret_ty} null")),
            Some(_) => self.line(format!("ret {ret_ty} 0")),
        }
        Ok(None)
    }

    /// The call, after `result`, that runs whatever tail calls are pending.
    pub(crate) fn run_pending(&mut self, ret: MTy, result: Val) -> Result<Val, EmitError> {
        let Some(call) = self.module.run_pending(ret, result.operand().ok())? else {
            return Ok(result);
        };
        Ok(match result {
            Val::Unit => {
                self.line(call);
                Val::Unit
            }
            Val::Op(ty, _) => Val::Op(ty, self.emit(call)),
        })
    }

    /// The branch back that a tail call to `callee` is, when the function being
    /// lowered is the loop `callee` is the top of.
    fn loop_edge(&self, callee: FuncId, values: &[Val]) -> Option<Edge> {
        let looped = self.looped.as_ref()?;
        let from = String::new();
        match (looped.group, self.module.plan.group_of(callee)) {
            (Some(g), Some((index, member))) if g == index => {
                let (_, _, operands) = self.direct_target(callee, values);
                let values = operands.into_iter().map(|(_, v)| v).collect();
                Some(Edge {
                    from,
                    which: Some(member),
                    values,
                })
            }
            (None, None) if callee == self.id => {
                let values = self
                    .typed_operands(values)
                    .into_iter()
                    .map(|(_, v)| v)
                    .collect();
                Some(Edge {
                    from,
                    which: None,
                    values,
                })
            }
            _ => None,
        }
    }

    fn branch_back(&mut self, mut edge: Edge) -> Lowered {
        edge.from = self.block.clone();
        self.line("br label %loop".to_string());
        self.looped
            .as_mut()
            .expect("a loop edge needs a loop")
            .edges
            .push(edge);
        None
    }

    fn spill_address(&mut self, word: usize) -> String {
        let slot = instance_slot("spill");
        self.emit(format!(
            "getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 {slot}, i32 {word}"
        ))
    }

    /// The text of a call's arguments: `prefix` (the instance and whatever else
    /// is passed first), then each operand, with the ones past the register
    /// budget stored to the spill area instead.
    pub(crate) fn call_arguments(
        &mut self,
        prefix: Vec<String>,
        operands: &[(&'static str, String)],
    ) -> Result<String, EmitError> {
        let tys: Vec<_> = operands.iter().map(|(ty, _)| *ty).collect();
        let plan = self.module.spill_plan(prefix.len(), &tys);
        let blocked = plan.iter().filter(|s| matches!(s, Spill::Block(_))).count();
        let block = (blocked > 0).then(|| self.alloca(&format!("[{blocked} x i64]")));
        let mut passed = prefix;
        for ((ty, operand), spill) in operands.iter().zip(plan) {
            match spill {
                Spill::Register => passed.push(format!("{ty} {operand}")),
                _ if operand == UNUSED => {}
                Spill::Word(word) => {
                    let value = self.spill_word(ty, operand);
                    let at = self.spill_address(word);
                    self.line(format!("store i64 {value}, ptr {at}"));
                }
                Spill::Block(index) => {
                    let value = self.spill_word(ty, operand);
                    let at = self.block_address(block.as_deref(), index);
                    self.line(format!("store i64 {value}, ptr {at}"));
                }
            }
        }
        if let Some(block) = block {
            let address = self.emit(format!("ptrtoint ptr {block} to i64"));
            let at = self.spill_address(self.module.block_word());
            self.line(format!("store i64 {address}, ptr {at}"));
        }
        Ok(passed.join(", "))
    }

    fn block_address(&mut self, block: Option<&str>, index: usize) -> String {
        let block = block.expect("a block argument has a block");
        self.emit(format!(
            "getelementptr inbounds i64, ptr {block}, i64 {index}"
        ))
    }

    fn spill_word(&mut self, ty: &str, operand: &str) -> String {
        match ty {
            "i64" => operand.to_string(),
            "i32" | "i1" => self.emit(format!("zext {ty} {operand} to i64")),
            "ptr" => self.emit(format!("ptrtoint ptr {operand} to i64")),
            "double" => self.emit(format!("bitcast double {operand} to i64")),
            _ => {
                let bits = self.emit(format!("bitcast float {operand} to i32"));
                self.emit(format!("zext i32 {bits} to i64"))
            }
        }
    }

    fn unspill_word(&mut self, ty: &str, word: &str) -> String {
        match ty {
            "i64" => word.to_string(),
            "i32" | "i1" => self.emit(format!("trunc i64 {word} to {ty}")),
            "ptr" => self.emit(format!("inttoptr i64 {word} to ptr")),
            "double" => self.emit(format!("bitcast i64 {word} to double")),
            _ => {
                let bits = self.emit(format!("trunc i64 {word} to i32"));
                self.emit(format!("bitcast i32 {bits} to float"))
            }
        }
    }

    /// The parameter list of the function being lowered: `fixed` (`ptr %inst`
    /// and the like), then each of `names`, a value's LLVM type and the name its
    /// register is given. A value past the register budget is loaded from the
    /// spill area at the top of the function instead. Returns the list and what
    /// each value is called in the body.
    fn signature(
        &mut self,
        mut fixed: Vec<String>,
        names: &[(&'static str, String)],
    ) -> Result<(String, Vec<String>), EmitError> {
        let tys: Vec<_> = names.iter().map(|(ty, _)| *ty).collect();
        let plan = self.module.spill_plan(fixed.len(), &tys);
        let block = plan
            .iter()
            .any(|spill| matches!(spill, Spill::Block(_)))
            .then(|| {
                let at = self.spill_address(self.module.block_word());
                let address = self.emit(format!("load i64, ptr {at}"));
                self.emit(format!("inttoptr i64 {address} to ptr"))
            });
        let mut operands = Vec::new();
        for ((ty, name), spill) in names.iter().zip(plan) {
            let at = match spill {
                Spill::Register => {
                    fixed.push(format!("{ty} {name}"));
                    operands.push(name.clone());
                    continue;
                }
                Spill::Word(word) => self.spill_address(word),
                Spill::Block(index) => self.block_address(block.as_deref(), index),
            };
            let loaded = self.emit(format!("load i64, ptr {at}"));
            operands.push(self.unspill_word(ty, &loaded));
        }
        self.prologue = std::mem::take(&mut self.body);
        Ok((fixed.join(", "), operands))
    }

    pub(crate) fn lower(mut self) -> Result<String, EmitError> {
        let id = self.id;
        let func = self.func;
        let mut fixed = vec!["ptr %inst".to_string()];
        if let Some(env) = &func.env {
            if id == self.module.program.entry {
                return Err(EmitError::Malformed("the entry function has an env"));
            }
            fixed.push("ptr %env".to_string());
            let ty = MTy::Ptr(HeapKind::Closure(env.sig));
            self.locals
                .insert(env.local, Val::Op(ty, "%env".to_string()));
        }
        let looped = self.module.plan.loops(id);
        let mut names = Vec::new();
        for (local, ty) in &func.params {
            if let Some(llty) = self.module.llty(*ty)? {
                let name = if looped {
                    format!("%in{}", names.len())
                } else {
                    format!("%l{}", local.0)
                };
                names.push((llty, name));
            }
        }
        let (signature, operands) = self.signature(fixed, &names)?;
        let mut operands = operands.into_iter();
        let mut entry = Vec::new();
        for (local, ty) in &func.params {
            let value = if *ty == MTy::Unit {
                Val::Unit
            } else {
                let operand = operands.next().ok_or(EmitError::Malformed("a parameter"))?;
                if looped {
                    entry.push(operand);
                    Val::Op(*ty, format!("%s{}", entry.len() - 1))
                } else {
                    Val::Op(*ty, operand)
                }
            };
            self.locals.insert(*local, value);
        }
        if looped {
            self.looped = Some(Loop {
                slots: names.iter().map(|(ty, _)| *ty).collect(),
                group: None,
                entry,
                entry_which: String::new(),
                edges: Vec::new(),
            });
        }
        self.return_value(func)?;
        let linkage = if id == self.module.program.entry {
            ""
        } else {
            "internal "
        };
        let ret = self.module.ret_ty(func.ret)?;
        let name = self.module.func_name(id);
        self.assemble(
            &format!("{linkage}{} {ret} {name}", self.cc()),
            &signature,
            "",
        )
    }

    pub(crate) fn lower_group(mut self, index: usize) -> Result<String, EmitError> {
        let program = self.module.program;
        let group = &self.module.plan.groups[index];
        let (name, ret, slots) = (group.name.clone(), group.ret, group.slots.clone());
        let members = group.members.clone();
        let mut names = vec![("i32", "%in_which".to_string())];
        names.extend(
            slots
                .iter()
                .enumerate()
                .map(|(i, ty)| (*ty, format!("%in{i}"))),
        );
        let (signature, mut operands) = self.signature(vec!["ptr %inst".to_string()], &names)?;
        let entry_which = operands.remove(0);
        self.looped = Some(Loop {
            slots,
            group: Some(index),
            entry: operands,
            entry_which,
            edges: Vec::new(),
        });
        let labels: Vec<_> = (0..members.len()).map(|i| format!("member.{i}")).collect();
        let last = members.len() - 1;
        let cases: Vec<_> = labels[..last]
            .iter()
            .enumerate()
            .map(|(i, label)| format!("i32 {i}, label %{label}"))
            .collect();
        let dispatch = format!(
            "  switch i32 %which, label %{} [ {} ]\n",
            labels[last],
            cases.join(" ")
        );
        for (i, member) in members.iter().enumerate() {
            let func = &program.funcs[member.0 as usize];
            self.id = *member;
            self.func = func;
            self.locals.clear();
            let assigned = &self.module.plan.groups[index].assigned[i];
            for ((local, ty), slot) in func.params.iter().zip(assigned) {
                let value = match slot {
                    Some(slot) => Val::Op(*ty, format!("%s{slot}")),
                    None => Val::Unit,
                };
                self.locals.insert(*local, value);
            }
            self.start(&labels[i]);
            self.return_value(func)?;
        }
        let ret = self.module.ret_ty(ret)?;
        self.assemble(
            &format!("internal {} {ret} {name}", self.cc()),
            &signature,
            &dispatch,
        )
    }

    /// Lowers `func`'s body and returns what it evaluates to, unless it ended
    /// in a trap, a loop or a tail call.
    fn return_value(&mut self, func: &'a Func) -> Result<(), EmitError> {
        let ret = self.module.ret_ty(func.ret)?;
        match self.expr(&func.body)? {
            Some(Val::Op(_, op)) => self.line(format!("ret {ret} {op}")),
            Some(Val::Unit) => self.line("ret void".to_string()),
            None => {}
        }
        Ok(())
    }

    /// The function: its entry block, then the loop header when there is one,
    /// then the body.
    fn assemble(&self, head: &str, signature: &str, dispatch: &str) -> Result<String, EmitError> {
        let mut out = format!(
            "define {head}({signature}) nounwind {{\nentry:\n{}{}",
            self.allocas, self.prologue
        );
        if let Some(looped) = &self.looped {
            out.push_str("  br label %loop\nloop:\n");
            if looped.group.is_some() {
                let mut incoming = vec![format!("[ {}, %entry ]", looped.entry_which)];
                for edge in &looped.edges {
                    let which = edge.which.expect("a group edge names its member");
                    incoming.push(format!("[ {which}, %{} ]", edge.from));
                }
                let _ = writeln!(out, "  %which = phi i32 {}", incoming.join(", "));
            }
            for (i, ty) in looped.slots.iter().enumerate() {
                let mut incoming = vec![format!("[ {}, %entry ]", looped.entry[i])];
                for edge in &looped.edges {
                    incoming.push(format!("[ {}, %{} ]", edge.values[i], edge.from));
                }
                let _ = writeln!(out, "  %s{i} = phi {ty} {}", incoming.join(", "));
            }
            out.push_str(dispatch);
        }
        out.push_str(&self.body);
        out.push_str("}\n");
        Ok(out)
    }
}
