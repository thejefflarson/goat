//! Closed, well-typed programs built from bytes, for the fuzz target.

/// Names are unique and a function only calls earlier ones, so every program terminates.
struct Gen<'a> {
    data: &'a [u8],
    next_name: usize,
    numbers: Vec<String>,
    functions: Vec<(String, usize)>,
}

impl Gen<'_> {
    fn byte(&mut self) -> u8 {
        let (first, rest) = self
            .data
            .split_first()
            .map_or((0, self.data), |(b, r)| (*b, r));
        self.data = rest;
        first
    }

    fn fresh(&mut self) -> String {
        self.next_name += 1;
        format!("v{}", self.next_name)
    }

    /// A whole number, or now and then a `Float`.
    fn literal(&mut self) -> String {
        let n = self.byte();
        if n.is_multiple_of(4) {
            format!("{}.5", n / 4)
        } else {
            n.to_string()
        }
    }

    fn number(&mut self, depth: u8) -> String {
        let choice = if depth >= 4 {
            self.byte() % 2
        } else {
            self.byte() % 8
        };
        match choice {
            0 => self.literal(),
            1 if !self.numbers.is_empty() => {
                let i = self.byte() as usize % self.numbers.len();
                self.numbers[i].clone()
            }
            1 => self.literal(),
            2 => {
                let op = ["+", "-", "*", "/"][self.byte() as usize % 4];
                format!(
                    "({}) {op} ({})",
                    self.number(depth + 1),
                    self.number(depth + 1)
                )
            }
            3 => {
                let cond = self.boolean(depth + 1);
                format!(
                    "if {cond} then {} else {} done",
                    self.number(depth + 1),
                    self.number(depth + 1)
                )
            }
            4 => {
                let name = self.fresh();
                let value = self.number(depth + 1);
                self.numbers.push(name.clone());
                let rest = self.number(depth + 1);
                self.numbers.pop();
                format!("{name} = ({value})\n0 + ({rest})")
            }
            6 => self.closure(depth),
            7 => self.curried_closure(depth),
            _ if !self.functions.is_empty() => {
                let i = self.byte() as usize % self.functions.len();
                let (name, arity) = self.functions[i].clone();
                let args: Vec<String> = (0..arity).map(|_| self.number(depth + 1)).collect();
                format!("{name}({})", args.join(", "))
            }
            _ => format!("-({})", self.number(depth + 1)),
        }
    }

    /// A local `program` whose body sees every number in scope, so it may
    /// capture, and may ignore its own parameter.
    fn closure(&mut self, depth: u8) -> String {
        let name = self.fresh();
        let param = self.fresh();
        self.numbers.push(param.clone());
        let body = self.number(depth + 1);
        self.numbers.pop();
        let arg = self.number(depth + 1);
        format!("{name} = program({param}) do {body} done\n0 + ({name}({arg}))")
    }

    /// A function returning a function: the inner body may capture the outer
    /// parameter, and the returned closure outlives the call that made it.
    fn curried_closure(&mut self, depth: u8) -> String {
        let (make, made) = (self.fresh(), self.fresh());
        let (outer, inner) = (self.fresh(), self.fresh());
        self.numbers.push(outer.clone());
        self.numbers.push(inner.clone());
        let body = self.number(depth + 1);
        self.numbers.pop();
        self.numbers.pop();
        let (first, second) = (self.number(depth + 1), self.number(depth + 1));
        format!(
            "{make} = program({outer}) do program({inner}) do {body} done done\n\
             {made} = {make}({first})\n0 + ({made}({second}))"
        )
    }

    fn boolean(&mut self, depth: u8) -> String {
        if self.byte().is_multiple_of(4) {
            return self.byte().is_multiple_of(2).to_string();
        }
        let op = ["<", "<=", ">", ">="][self.byte() as usize % 4];
        format!(
            "({}) {op} ({})",
            self.number(depth + 1),
            self.number(depth + 1)
        )
    }

    fn program(&mut self) -> String {
        let mut source = String::new();
        for _ in 0..self.byte() % 3 {
            let name = self.fresh();
            let arity = self.byte() as usize % 3;
            let params: Vec<String> = (0..arity).map(|_| self.fresh()).collect();
            let outer = std::mem::replace(&mut self.numbers, params.clone());
            let body = self.number(2);
            self.numbers = outer;
            source += &format!("{name} = program({}) do {body} done\n", params.join(", "));
            self.functions.push((name, arity));
        }
        source += &if self.byte().is_multiple_of(3) {
            format!("if true then {} else false done", self.boolean(0))
        } else {
            format!("0 + ({})", self.number(0))
        };
        source
    }
}

/// The program `data` encodes.
pub fn generate(data: &[u8]) -> String {
    Gen {
        data,
        next_name: 0,
        numbers: Vec::new(),
        functions: Vec::new(),
    }
    .program()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generator_emits_nested_capturing_closures() {
        let nested = (0u8..=255)
            .map(|seed| generate(&[seed, 0, 7, 3, 7, 1, 7, 4, 6, 2, 6, 5, 6, 9]))
            .filter(|src| src.contains("do program("))
            .count();
        assert!(nested > 0, "no curried closure generated");
    }

    #[test]
    fn generator_emits_floats_and_ints() {
        assert!(generate(&[0, 1, 0, 8]).contains("2.5"));
        assert!(generate(&[0, 1, 0, 9]).contains("9"));
    }
}
