use super::*;

impl Mono<'_> {
    pub(super) fn specialize(
        &mut self,
        cx: &FnCx,
        target: Target,
        site: &hir::Expr,
    ) -> (FuncId, Ty) {
        let use_ty = self.node_ty(cx, site.id);
        self.specialize_at(&cx.subst, target, use_ty, site.span)
    }

    /// The specialization of `target` at the ground type `use_ty`, as used in
    /// code whose type variables `scope` fixes.
    pub(super) fn specialize_at(
        &mut self,
        scope: &Subst,
        target: Target,
        use_ty: Ty,
        span: Span,
    ) -> (FuncId, Ty) {
        self.work
            .request(&self.src, &mut self.funcs, scope, target, use_ty, span)
    }

    /// The closure value of `target` at a use site: a static closure when it
    /// captures nothing, else a fresh heap closure over the captured variables.
    pub(super) fn closure_value(
        &mut self,
        cx: &mut FnCx,
        target: Target,
        site: &hir::Expr,
    ) -> Expr {
        let (id, ty) = self.specialize(cx, target, site);
        let captures = self.src.lambdas[&target].captures.clone();
        if captures.is_empty() {
            return self.closure_of(id, &ty);
        }
        let values = captures
            .into_iter()
            .map(|c| self.variable_value(cx, c))
            .collect();
        Expr::MakeClosure(id, values)
    }

    /// A generalized value binding at a use: its value lowered at the use's
    /// type. A syntactic value has no effects, so evaluating it per use is
    /// unobservable, and its layout depends on the instantiation, so one copy
    /// cannot serve two types.
    pub(super) fn rematerialize(
        &mut self,
        cx: &mut FnCx,
        symbol: Symbol,
        use_site: &hir::Expr,
    ) -> Expr {
        let use_ty = self.node_ty(cx, use_site.id);
        let value = self.src.values[&symbol];
        let scheme = &self.src.typed.schemes[&symbol];
        let saved = cx.subst.clone();
        cx.subst.extend(instance(scheme, &use_ty));
        let lowered = self.expr(cx, value, false);
        cx.subst = saved;
        lowered
    }

    /// A captured or local variable's value.
    pub(super) fn variable_value(&mut self, cx: &mut FnCx, symbol: Symbol) -> Expr {
        if let Some(&local) = cx.locals.get(&symbol) {
            return Expr::Local(local);
        }
        if let Some(&index) = cx.captures.get(&symbol) {
            return Expr::Capture(index);
        }
        unreachable!("the checker rejects a use of a function before its captures are bound")
    }

    /// A zero-capture closure over `target`: a wrapper that takes the closure
    /// as `env` and tail-calls `target`.
    pub(super) fn closure_of(&mut self, target: FuncId, ty: &Ty) -> Expr {
        let wrapper = match self.funcs.wrappers.get(&target) {
            Some(&w) => w,
            None => {
                let MTy::Ptr(HeapKind::Closure(sig)) = self.lower_ty(ty) else {
                    unreachable!("function type lowers to a closure");
                };
                let Sig { params, ret } = self.layouts.sigs[sig.0 as usize].clone();
                let env = Local(params.len() as u32);
                let locals: Vec<_> = (0..params.len() as u32).map(Local).collect();
                let body = Expr::TailCall(
                    Callee::Direct(target),
                    locals.iter().map(|l| Expr::Local(*l)).collect(),
                );
                let id = self.funcs.push(Func {
                    params: locals.into_iter().zip(params).collect(),
                    env: Some(Env {
                        local: env,
                        sig,
                        captures: Vec::new(),
                    }),
                    ret,
                    body,
                    locals: BTreeMap::new(),
                });
                self.funcs.wrappers.insert(target, id);
                id
            }
        };
        Expr::MakeClosure(wrapper, Vec::new())
    }

    pub(super) fn specialize_body(
        &mut self,
        target: Target,
        subst: Subst,
        capture_tys: Vec<Ty>,
    ) -> Func {
        let Lambda {
            params,
            body,
            ty,
            captures,
        } = self.src.lambdas[&target].clone();
        let unfolded = ty.unfold_head();
        let Ty::Func(arg_tys, ret_ty) = &unfolded else {
            unreachable!("function literal without a function type");
        };
        let mut cx = FnCx::new(subst);
        let mut mparams = Vec::new();
        for (param, ty) in params.iter().zip(arg_tys) {
            let ty = self.src.ground(ty, &cx.subst);
            let mty = self.lower_ty(&ty);
            let local = cx.fresh(mty);
            cx.locals.insert(param.symbol, local);
            mparams.push((local, mty));
        }
        let ret = self.src.ground(ret_ty, &cx.subst);
        let env = if captures.is_empty() {
            None
        } else {
            Some(self.bind_env(&mut cx, target, ty, &captures, &capture_tys))
        };
        let ret = self.lower_ty(&ret);
        let body = self.expr(&mut cx, body, true);
        cx.into_func(mparams, env, ret, body)
    }

    /// Give a capturing function its `env` parameter.
    fn bind_env(
        &mut self,
        cx: &mut FnCx,
        target: Target,
        ty: &Ty,
        captures: &[Symbol],
        capture_tys: &[Ty],
    ) -> Env {
        let ty = self.src.ground(ty, &cx.subst);
        let MTy::Ptr(HeapKind::Closure(sig)) = self.lower_ty(&ty) else {
            unreachable!("function type lowers to a closure");
        };
        let local = cx.fresh(MTy::Ptr(HeapKind::Closure(sig)));
        cx.captures = captures.iter().copied().zip(0..).collect();
        if let Target::Named(symbol) = target {
            cx.self_env = Some((symbol, local));
        }
        Env {
            local,
            sig,
            captures: capture_tys.iter().map(|t| self.lower_ty(t)).collect(),
        }
    }

    /// The import for the foreign binding `symbol`, registered on first use.
    fn import(&mut self, symbol: Symbol) -> ForeignId {
        self.imports.register(self.src.foreign[&symbol].clone())
    }

    /// A foreign function used as a value: a closure over a function that
    /// forwards its parameters to the import.
    #[inline(never)]
    pub(super) fn foreign_value(&mut self, cx: &FnCx, symbol: Symbol, use_id: ExprId) -> Expr {
        let target = match self.funcs.foreign_fns.get(&symbol) {
            Some(&f) => f,
            None => {
                let foreign = self.src.foreign[&symbol].clone();
                let locals: Vec<Local> = (0..foreign.params.len() as u32).map(Local).collect();
                let body = match foreign.intrinsic() {
                    Some(Intrinsic::Float(function)) => {
                        Expr::FloatFn(function, Box::new(Expr::Local(Local(0))))
                    }
                    _ => self.foreign_op(symbol, &foreign, &locals),
                };
                let id = self.funcs.push(Func {
                    params: locals.into_iter().zip(foreign.params).collect(),
                    env: None,
                    ret: foreign.ret,
                    body,
                    locals: BTreeMap::new(),
                });
                self.funcs.foreign_fns.insert(symbol, id);
                id
            }
        };
        let ty = self.node_ty(cx, use_id);
        self.closure_of(target, &ty)
    }

    /// The call to `symbol` over `args`: the import, or the MIR node of the
    /// compiler's own `text` function.
    fn foreign_op(&mut self, symbol: Symbol, foreign: &ForeignFn, args: &[Local]) -> Expr {
        match (foreign.intrinsic(), args) {
            (Some(Intrinsic::ByteLength), &[s]) => Expr::StrLen(s),
            (Some(Intrinsic::ByteAt), &[s, i]) => Expr::StrByte(s, i),
            (Some(Intrinsic::CharCount), &[s]) => Expr::StrChars(s),
            (Some(Intrinsic::CharAt), &[s, i]) => Expr::StrChar(s, i),
            _ => Expr::CallForeign(self.import(symbol), args.to_vec()),
        }
    }

    /// `import(args)`, or the compiler's own `math` or `text` function. Each
    /// argument is bound to a local, in order, because the call borrows its
    /// pointers (see `Expr::CallForeign`); an `Int` argument to a `Float`
    /// parameter widens. `byte_at` and `char_at` name `span` as the code to blame
    /// for their trap.
    #[inline(never)]
    pub(super) fn foreign_call(
        &mut self,
        cx: &mut FnCx,
        span: Span,
        symbol: Symbol,
        args: &[hir::Expr],
    ) -> Expr {
        let foreign = self.src.foreign[&symbol].clone();
        if let Some(Intrinsic::Float(function)) = foreign.intrinsic()
            && let [arg] = args
        {
            let value = self.argument(cx, arg, true);
            return Expr::FloatFn(function, Box::new(value));
        }
        let bound: Vec<(Local, Expr)> = args
            .iter()
            .zip(foreign.params.iter().copied())
            .map(|(a, ty)| (cx.fresh(ty), self.argument(cx, a, ty == MTy::Float)))
            .collect();
        let locals: Vec<Local> = bound.iter().map(|(l, _)| *l).collect();
        let mut call = self.foreign_op(symbol, &foreign, &locals);
        if matches!(
            foreign.intrinsic(),
            Some(Intrinsic::ByteAt | Intrinsic::CharAt)
        ) && !span.in_prelude()
        {
            call = Self::at_site(cx, span, call);
        }
        Expr::lets(bound, call)
    }
}

/// The value binding of each generalized symbol the program refers to. An
/// unreferenced one is lowered in place like any binding, so the layouts it
/// builds still exist.
pub(super) fn generalized_values(checked: &Checked) -> HashMap<Symbol, &hir::Expr> {
    let mut values = HashMap::new();
    let mut referenced = HashSet::new();
    for_each_node(&checked.root, &mut |e| match &e.kind {
        ExprKind::Var { symbol, .. } => {
            referenced.insert(*symbol);
        }
        ExprKind::Let { symbol, value, .. }
            if !matches!(value.kind, ExprKind::Func { .. } | ExprKind::Foreign { .. })
                && checked
                    .typed
                    .schemes
                    .get(symbol)
                    .is_some_and(|s| !s.vars.is_empty()) =>
        {
            values.insert(*symbol, &**value);
        }
        _ => {}
    });
    values.retain(|symbol, _| referenced.contains(symbol));
    values
}

impl Worklist {
    /// The specialization of `target` at the ground type `use_ty`, as used in
    /// code whose type variables `scope` fixes.
    pub(super) fn request(
        &mut self,
        src: &Source,
        funcs: &mut Funcs,
        scope: &Subst,
        target: Target,
        use_ty: Ty,
        span: Span,
    ) -> (FuncId, Ty) {
        let Lambda { ty, captures, .. } = src.lambdas[&target].clone();
        let capture_tys: Vec<Ty> = captures
            .iter()
            .map(|c| src.ground(&src.var_tys[c], scope))
            .collect();
        let key = (target, use_ty, capture_tys);
        if let Some(&id) = self.specs.get(&key) {
            return (id, key.1);
        }
        if self.specs.len() >= MAX_SPECIALIZATIONS {
            if self.errors.is_empty() {
                self.errors.push(GoatError::new(
                    span,
                    "program too complex: it needs too many specialized functions",
                ));
            }
            // The program is rejected, so the placeholder is never emitted.
            return (FuncId(0), key.1);
        }
        let (_, use_ty, capture_tys) = &key;
        let id = funcs.reserve();
        if let Target::Anon(expr) = target
            && let Some(binding) = self.method_bindings.get(&expr)
        {
            self.method_funcs.push((id, binding.clone()));
        }

        // The body also mentions the enclosing scope's type variables; the
        // captured variables' ground types recover them.
        let mut subst = Subst::new();
        match_ty(ty, use_ty, &mut subst);
        for (c, capture_ty) in captures.iter().zip(capture_tys) {
            match_ty(&src.var_tys[c], capture_ty, &mut subst);
        }
        self.pending
            .push((id, target, subst, capture_tys.clone(), span));
        let use_ty = use_ty.clone();
        self.specs.insert(key, id);
        (id, use_ty)
    }
}
