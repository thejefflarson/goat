const GENERATED: usize = 4000;
const GENERATED_TYPED: usize = 6000;
const GENERATED_GROUPS: usize = 8000;
const GENERATED_SPREADS: usize = 3000;
const GENERATED_LISTS: usize = 4000;
const TYPED_DEPTH: u32 = 4;
/// Each seed drives all three generators, so a change to one stream cannot
/// hide a mismatch another seed's programs would show.
const SEEDS: [u64; 3] = [
    0x9E37_79B9_7F4A_7C15,
    0xD1B5_4A32_D192_ED03,
    0x2545_F491_4F6C_DD1D,
];
const MAX_DEPTH: u32 = 6;

pub struct Rng {
    state: u64,
}

impl Rng {
    pub fn seeded(seed: u64) -> Rng {
        Rng { state: seed }
    }

    fn next(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// A quarter of the generated whole numbers are negative literals, chosen from
/// the number itself so the generators draw the same random stream as without.
fn negate_some(n: usize) -> String {
    if n % 4 == 3 {
        format!("-{n}")
    } else {
        n.to_string()
    }
}

/// How a generated expression must be wrapped where it is an operand.
#[derive(Clone, Copy, PartialEq)]
enum Shape {
    Plain,
    Let,
    Num,
    Proj,
}

/// Writes closed curried programs: unary functions, one argument per call. A
/// function binding gets a name used nowhere else, since goat lets a function
/// see itself and the functions of its block, which the core's `let` does not.
struct Gen {
    rng: Rng,
    scope: Vec<String>,
    functions: u32,
}

impl Gen {
    fn wrap(text: String, shape: Shape, parenthesise: &[Shape]) -> String {
        if parenthesise.contains(&shape) {
            format!("({text})")
        } else {
            text
        }
    }

    fn leaf(&mut self) -> (String, Shape) {
        match self.rng.below(3) {
            0 if !self.scope.is_empty() => (
                self.scope[self.rng.below(self.scope.len())].clone(),
                Shape::Plain,
            ),
            1 => (
                if self.rng.below(2) == 0 {
                    "true"
                } else {
                    "false"
                }
                .to_string(),
                Shape::Plain,
            ),
            _ => (negate_some(self.rng.below(1000)), Shape::Num),
        }
    }

    fn term(&mut self, depth: u32) -> (String, Shape) {
        if depth >= MAX_DEPTH {
            return self.leaf();
        }
        let depth = depth + 1;
        match self.rng.below(10) {
            0..=2 => self.leaf(),
            3 | 4 => {
                let name = format!("v{}", self.rng.below(3));
                self.scope.push(name.clone());
                let (body, _) = self.term(depth);
                self.scope.pop();
                (format!("program({name}) do {body} done"), Shape::Plain)
            }
            5 | 6 => {
                let (callee, shape) = self.term(depth);
                let (arg, _) = self.term(depth);
                let callee = Self::wrap(callee, shape, &[Shape::Let, Shape::Num, Shape::Proj]);
                (format!("{callee}({arg})"), Shape::Plain)
            }
            7 => {
                let (value, shape) = self.term(depth);
                let is_function = value.starts_with("program(") && shape == Shape::Plain;
                let name = if is_function {
                    self.functions += 1;
                    format!("fun{}", self.functions)
                } else {
                    format!("v{}", self.rng.below(3))
                };
                self.scope.push(name.clone());
                let (body, _) = self.term(depth);
                self.scope.pop();
                let value = Self::wrap(value, shape, &[Shape::Let]);
                (format!("{name} = {value}; {body}"), Shape::Let)
            }
            8 => {
                let mut labels: Vec<u64> = Vec::new();
                for _ in 0..self.rng.below(4) {
                    let label = self.rng.next() % 5;
                    if !labels.contains(&label) {
                        labels.push(label);
                    }
                }
                let fields: Vec<String> = labels
                    .iter()
                    .map(|l| format!("lab{l}: {}", self.term(depth).0))
                    .collect();
                (format!("{{{}}}", fields.join(", ")), Shape::Plain)
            }
            _ => {
                let (base, shape) = self.term(depth);
                let base = Self::wrap(base, shape, &[Shape::Let, Shape::Num]);
                (format!("{base}.lab{}", self.rng.next() % 5), Shape::Proj)
            }
        }
    }
}

/// The types the typed generator writes.
#[derive(Clone, Copy, PartialEq)]
enum Prim {
    Int,
    Float,
    Bool,
    Str,
}

const PRIMS: [Prim; 4] = [Prim::Int, Prim::Float, Prim::Bool, Prim::Str];

/// Writes closed curried programs that use the phase-1 forms, aiming each
/// subterm at a type so most programs check. Now and then an operand gets the
/// wrong type, which the checker and the model must both reject. Every compound
/// term is parenthesised, so it is safe as an operand.
struct TypedGen {
    rng: Rng,
    scope: Vec<(String, Prim)>,
    names: u32,
    /// Whether the program being written still owes one wrong-typed operand.
    fault: bool,
}

impl TypedGen {
    fn literal(&mut self, ty: Prim) -> String {
        match ty {
            Prim::Int => negate_some(self.rng.below(100)),
            Prim::Float => format!("{}.{}", self.rng.below(10), self.rng.below(10)),
            Prim::Bool => ["true", "false"][self.rng.below(2)].to_string(),
            Prim::Str => format!("\"{}\"", ["a", "b", "ab", ""][self.rng.below(4)]),
        }
    }

    fn leaf(&mut self, ty: Prim) -> String {
        let vars: Vec<String> = self
            .scope
            .iter()
            .filter(|(_, t)| *t == ty)
            .map(|(n, _)| n.clone())
            .collect();
        if !vars.is_empty() && self.rng.below(2) == 0 {
            vars[self.rng.below(vars.len())].clone()
        } else {
            self.literal(ty)
        }
    }

    fn fresh_name(&mut self) -> String {
        self.names += 1;
        format!("v{}", self.names)
    }

    fn operand(&mut self, ty: Prim, depth: u32) -> String {
        if self.fault && self.rng.below(6) == 0 {
            self.fault = false;
            let wrong = PRIMS[self.rng.below(PRIMS.len())];
            self.term(wrong, depth)
        } else {
            self.term(ty, depth)
        }
    }

    fn pick(&mut self, options: &[&str]) -> String {
        options[self.rng.below(options.len())].to_string()
    }

    fn operation(&mut self, ty: Prim, depth: u32) -> Option<String> {
        let (op, left, right) = match ty {
            Prim::Int => (self.pick(&["+", "-", "*", "//", "%"]), Prim::Int, Prim::Int),
            Prim::Float => {
                let op = self.pick(&["+", "-", "*", "/"]);
                let left = PRIMS[self.rng.below(2)];
                let mut right = PRIMS[self.rng.below(2)];
                if op != "/" && left == Prim::Int {
                    right = Prim::Float;
                }
                (op, left, right)
            }
            Prim::Bool => {
                let op = self.pick(&["<", "<=", ">", ">=", "==", "!="]);
                let side = PRIMS[self.rng.below(PRIMS.len())];
                let mixed = side == Prim::Int && self.rng.below(3) == 0;
                (op, side, if mixed { Prim::Float } else { side })
            }
            Prim::Str => return None,
        };
        let a = self.operand(left, depth);
        let b = self.operand(right, depth);
        Some(format!("({a} {op} {b})"))
    }

    fn term(&mut self, ty: Prim, depth: u32) -> String {
        if depth >= TYPED_DEPTH {
            return self.leaf(ty);
        }
        let depth = depth + 1;
        match self.rng.below(9) {
            0 | 1 => self.leaf(ty),
            2 => {
                let c = self.term(Prim::Bool, depth);
                let a = self.term(ty, depth);
                let b = self.term(ty, depth);
                format!("(if {c} then {a} else {b} done)")
            }
            3 => {
                let bound = PRIMS[self.rng.below(PRIMS.len())];
                let value = self.term(bound, depth);
                let name = self.fresh_name();
                self.scope.push((name.clone(), bound));
                let body = self.term(ty, depth);
                self.scope.pop();
                format!("({name} = {value}; {body})")
            }
            4 => {
                let param = PRIMS[self.rng.below(PRIMS.len())];
                let name = self.fresh_name();
                self.scope.push((name.clone(), param));
                let body = self.term(ty, depth);
                self.scope.pop();
                let arg_ty = if param == Prim::Float && self.rng.below(3) == 0 {
                    Prim::Int
                } else {
                    param
                };
                let arg = self.operand(arg_ty, depth);
                format!("(program({name}) do {body} done({arg}))")
            }
            _ => self.operation(ty, depth).unwrap_or_else(|| self.leaf(ty)),
        }
    }
}

/// Writes closed curried programs built from blocks of functions that call
/// themselves and each other, in any order and at any depth, with computed
/// values between them. Most bodies and uses are not aimed at a type, so the
/// checker and the model must agree on rejections too.
struct GroupGen {
    rng: Rng,
    names: u32,
    /// Whether the program being written keeps to bodies that mostly check.
    careful: bool,
}

impl GroupGen {
    fn name(&mut self, prefix: &str) -> String {
        self.names += 1;
        format!("{prefix}{}", self.names)
    }

    fn pick(&mut self, from: &[String]) -> String {
        from[self.rng.below(from.len())].clone()
    }

    fn call(&mut self, functions: &[String], argument: &str) -> String {
        format!("{}({argument})", self.pick(functions))
    }

    /// A value to pass or bind: a name, a literal, a record, or a call.
    fn value(&mut self, functions: &[String], vars: &[String]) -> String {
        match self.rng.below(8) {
            0 | 1 if !vars.is_empty() => self.pick(vars),
            2 => format!("({} // 1)", self.rng.below(10)),
            3 => "true".to_string(),
            4 => "\"s\"".to_string(),
            5 => format!("{{lab{}: {}}}", self.rng.below(2), "true"),
            6 if !functions.is_empty() => {
                let argument = format!("({} // 1)", self.rng.below(10));
                self.call(functions, &argument)
            }
            _ => "true".to_string(),
        }
    }

    fn body(&mut self, param: &str, functions: &[String], vars: &[String], depth: u32) -> String {
        let choice = if self.careful {
            [0, 1, 1, 2, 5, 8, 12][self.rng.below(7)]
        } else {
            self.rng.below(13)
        };
        match choice {
            0 => param.to_string(),
            1 | 2 => self.call(functions, param),
            3 => format!("{{lab0: {param}, lab1: {}}}", self.call(functions, param)),
            4 => {
                let inner = self.call(functions, param);
                self.call(functions, &inner)
            }
            5 | 6 => {
                let rest = self.call(functions, &format!("{param} // 2"));
                format!("(if {param} // 2 < 1 then (0 // 1) else {rest} done)")
            }
            7 => {
                let rest = self.call(functions, &format!("{param} // 2"));
                format!("(if {param} // 2 == 0 then true else {rest} done)")
            }
            8 => {
                let (a, b) = (self.call(functions, param), self.call(functions, param));
                format!("(if true then {a} else {b} done)")
            }
            9 => format!("{param}.lab0"),
            10 => {
                let argument = self.value(functions, vars);
                self.call(functions, &argument)
            }
            11 => {
                let callee = self.call(functions, param);
                format!("{callee}.lab1")
            }
            _ if depth < 2 => format!("({})", self.block(depth + 1, functions, vars)),
            _ => param.to_string(),
        }
    }

    /// A block of `count` functions and a few values, then a result that uses
    /// them. `outer` holds the functions and `vars` the names the block sees.
    fn block(&mut self, depth: u32, outer: &[String], vars: &[String]) -> String {
        let count = 1 + self.rng.below(3);
        let functions: Vec<String> = (0..count).map(|_| self.name("g")).collect();
        let all: Vec<String> = outer.iter().chain(&functions).cloned().collect();
        let values = self.rng.below(3);
        // A slot is a function (`Some`) or a value (`None`). Values mostly go
        // first, sometimes after the functions, and now and then between them.
        let mut slots: Vec<Option<usize>> = (0..count).map(Some).collect();
        let layout = self.rng.below(6);
        for _ in 0..values {
            let at = match layout {
                0..=3 => 0,
                4 => slots.len(),
                _ => self.rng.below(slots.len() + 1),
            };
            slots.insert(at, None);
        }
        let mut seen: Vec<String> = Vec::new();
        let mut bound: Vec<String> = vars.to_vec();
        let mut text = String::new();
        for slot in slots {
            match slot {
                Some(i) => {
                    let param = self.name("p");
                    let mut inside = bound.clone();
                    inside.push(param.clone());
                    let body = self.body(&param, &all, &inside, depth);
                    text.push_str(&format!(
                        "{} = program({param}) do {body} done; ",
                        functions[i]
                    ));
                    seen.push(functions[i].clone());
                }
                None => {
                    let name = self.name("v");
                    let value = self.value(&seen, &bound);
                    text.push_str(&format!("{name} = {value}; "));
                    bound.push(name);
                }
            }
        }
        let result = match self.rng.below(6) {
            0 => self.call(&functions, "(1 // 1)"),
            1 => {
                let (a, b) = (
                    self.call(&functions, "(1 // 1)"),
                    self.call(&functions, "true"),
                );
                format!("{{lab0: {a}, lab1: {b}}}")
            }
            2 => {
                let (a, b) = (
                    self.call(&functions, "(1 // 1)"),
                    self.call(&functions, "{lab0: true}"),
                );
                format!("{{lab0: {a}, lab1: {b}}}")
            }
            3 => self.pick(&functions),
            4 if bound.len() > vars.len() => self.pick(&bound),
            _ => {
                let inner = self.call(&functions, "(1 // 1)");
                self.call(&functions, &inner)
            }
        };
        text.push_str(&result);
        text
    }
}

/// Programs of spreads and rest patterns over records of three labels: a
/// function that sets or drops a label, called at records that have it and
/// records that lack it, and spreads of record literals, nested. Values are
/// numerals, booleans and strings, so a call or an update often changes a
/// field's type and the checker and the model must agree on the rejection.
struct SpreadGen {
    rng: Rng,
}

impl SpreadGen {
    const LABELS: [&'static str; 3] = ["a", "b", "c"];

    fn label(&mut self) -> &'static str {
        Self::LABELS[self.rng.below(Self::LABELS.len())]
    }

    fn value(&mut self) -> String {
        match self.rng.below(3) {
            0 => negate_some(self.rng.below(100)),
            1 => ["true", "false"][self.rng.below(2)].to_string(),
            _ => "\"s\"".to_string(),
        }
    }

    /// Distinct labels, each with a value.
    fn fields(&mut self, most: usize) -> Vec<(&'static str, String)> {
        let mut out: Vec<(&'static str, String)> = Vec::new();
        for _ in 0..self.rng.below(most + 1) {
            let label = self.label();
            if out.iter().all(|(l, _)| *l != label) {
                out.push((label, self.value()));
            }
        }
        out
    }

    fn record(&mut self, depth: u32) -> String {
        if depth == 0 || self.rng.below(2) == 0 {
            let fields = self.fields(3);
            let body: Vec<String> = fields.iter().map(|(l, v)| format!("{l}: {v}")).collect();
            return format!("{{{}}}", body.join(", "));
        }
        let base = self.record(depth - 1);
        let mut fields = self.fields(2);
        if fields.is_empty() {
            fields.push((self.label(), self.value()));
        }
        let body: Vec<String> = fields.iter().map(|(l, v)| format!("{l}: {v}")).collect();
        format!("{{...{base}, {}}}", body.join(", "))
    }

    fn program(&mut self) -> String {
        let (one, two) = (self.label(), self.label());
        let value = self.value();
        let (first, second) = (self.record(2), self.record(2));
        match self.rng.below(5) {
            0 => format!(
                "f = program(p) do {{...p, {one}: {value}}} done\n{{x: f({first}), y: f({second})}}"
            ),
            1 => format!("f = program(p) do\n  {{{one}, ...r}} = p\n  r\ndone\nf({first})"),
            2 => format!(
                "f = program(p) do\n  {{{one}, ...r}} = p\n  {{...r, {two}: {value}}}\ndone\nf({first})"
            ),
            3 => format!(
                "f = program(p) do\n  {{{one}, {two}, ...r}} = p\n  r\ndone\n{{x: f({first}), y: f({second})}}"
            ),
            _ => {
                format!("f = program(p, q) do {{...p, {one}: q.{two}}} done\nf({first}, {second})")
            }
        }
    }
}

/// Programs that take lists apart with list patterns: a `match` of several arms,
/// a destructuring from a parameter and from a literal (the lengths that fit
/// and the ones that do not), and parameters that are patterns. The patterns
/// take zero to three items and perhaps a rest name; the bodies add the items
/// up, so the results are numbers and the lowering's decision tree is what the
/// checker must type the same way the model does.
struct ListGen {
    rng: Rng,
}

impl ListGen {
    /// A pattern over the names in `pool`: the names of the items it takes,
    /// and its text. The rest name is `rest`.
    fn pattern(
        &mut self,
        pool: &[&'static str],
        rest: &'static str,
    ) -> (Vec<&'static str>, String) {
        let items = pool[..self.rng.below(pool.len() + 1)].to_vec();
        let mut parts: Vec<String> = items.iter().map(|n| (*n).to_string()).collect();
        if self.rng.below(2) == 0 {
            parts.push(format!("...{rest}"));
        }
        let trailing = if !parts.is_empty() && self.rng.below(5) == 0 {
            ","
        } else {
            ""
        };
        (items, format!("[{}{trailing}]", parts.join(", ")))
    }

    fn body(&mut self, names: &[&'static str]) -> String {
        let mut terms: Vec<String> = names.iter().map(|n| (*n).to_string()).collect();
        if terms.is_empty() || self.rng.below(3) == 0 {
            terms.push(self.rng.below(10).to_string());
        }
        terms.join(" + ")
    }

    fn literal(&mut self) -> String {
        let items: Vec<String> = (0..self.rng.below(4))
            .map(|_| self.rng.below(10).to_string())
            .collect();
        format!("[{}]", items.join(", "))
    }

    fn program(&mut self) -> String {
        const FIRST: [&str; 3] = ["a", "b", "c"];
        const SECOND: [&str; 3] = ["d", "e", "f"];
        match self.rng.below(6) {
            0 | 1 => {
                let mut arms = String::new();
                for _ in 0..1 + self.rng.below(4) {
                    let (items, pattern) = self.pattern(&FIRST, "r");
                    let body = self.body(&items);
                    arms.push_str(&format!("    {pattern} then {body}\n"));
                }
                if self.rng.below(3) == 0 {
                    arms.push_str(&format!("    else {}\n", self.rng.below(10)));
                }
                let arg = self.literal();
                format!("f = program(xs) do\n  match xs do\n{arms}  done\ndone\nf({arg})")
            }
            2 | 5 => {
                let (items, pattern) = self.pattern(&FIRST, "r");
                let body = self.body(&items);
                let arg = self.literal();
                format!("f = program(xs) do\n  {pattern} = xs\n  {body}\ndone\nf({arg})")
            }
            3 => {
                let (items, pattern) = self.pattern(&FIRST, "r");
                let body = self.body(&items);
                let value = self.literal();
                format!("{pattern} = {value}\n{body}")
            }
            _ => {
                let (first, p) = self.pattern(&FIRST, "r");
                let (second, q) = self.pattern(&SECOND, "s");
                let names: Vec<&str> = first.iter().chain(&second).copied().collect();
                let body = self.body(&names);
                let (x, y) = (self.literal(), self.literal());
                format!("f = program({p}, {q}) do {body} done\nf({x}, {y})")
            }
        }
    }
}

/// Programs from the generators at their fixed seeds, in the order the
/// differential reads them.
pub fn seeded_programs() -> Vec<String> {
    let mut sources: Vec<String> = Vec::new();
    for seed in SEEDS {
        let mut gen_ = Gen {
            rng: Rng::seeded(seed),
            scope: Vec::new(),
            functions: 0,
        };
        for _ in 0..GENERATED {
            gen_.functions = 0;
            sources.push(gen_.term(0).0);
        }

        let mut typed_gen = TypedGen {
            rng: Rng::seeded(seed ^ 0xA5A5),
            scope: Vec::new(),
            names: 0,
            fault: false,
        };
        for _ in 0..GENERATED_TYPED {
            typed_gen.names = 0;
            typed_gen.fault = typed_gen.rng.below(4) == 0;
            let ty = PRIMS[typed_gen.rng.below(PRIMS.len())];
            sources.push(typed_gen.term(ty, 0));
        }

        let mut group_gen = GroupGen {
            rng: Rng::seeded(seed ^ 0x5EED),
            names: 0,
            careful: false,
        };
        for _ in 0..GENERATED_GROUPS {
            group_gen.names = 0;
            group_gen.careful = group_gen.rng.below(2) == 0;
            sources.push(group_gen.block(0, &[], &[]));
        }

        let mut spread_gen = SpreadGen {
            rng: Rng::seeded(seed ^ 0x5B4E),
        };
        for _ in 0..GENERATED_SPREADS {
            sources.push(spread_gen.program());
        }

        let mut list_gen = ListGen {
            rng: Rng::seeded(seed ^ 0x0115_7A77),
        };
        for _ in 0..GENERATED_LISTS {
            sources.push(list_gen.program());
        }
    }
    sources
}
