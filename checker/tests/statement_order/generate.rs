//! A fixed, seeded set of programs that mix whole numbers with fractions, divide, call helpers
//! defined in any order and replace fields of an outer record.

use std::collections::BTreeSet;

const EACH: usize = 60;

struct Lcg(u64);

impl Lcg {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((self.0 >> 33) as usize) % n
    }

    fn pick<'a>(&mut self, from: &[&'a str]) -> &'a str {
        from[self.below(from.len())]
    }

    /// `count` different entries of `from`, each with `{}` replaced by its place.
    fn statements(&mut self, from: &[&str], count: usize) -> Vec<String> {
        let mut left = from.to_vec();
        (0..count)
            .map(|at| {
                let one = left.remove(self.below(left.len()));
                one.replace("{}", &at.to_string())
            })
            .collect()
    }
}

const NUMBERS: [&str; 20] = [
    "a{} = item([1, 2], x)",
    "b{} = item([1, 2], y)",
    "c{} = sqrt(x)",
    "d{} = sqrt(y)",
    "e{} = x / 2",
    "f{} = x / y",
    "g{} = 2 / y",
    "h{} = [x, w]",
    "i{} = [x, y]",
    "j{} = x + 1.5",
    "k{} = y + 1",
    "l{} = x * w",
    "m{} = program() do x / 2 done",
    "n{} = if true then x else y done",
    "o{} = x == y",
    "p{} = x / x",
    "q{} = program(v) do v / x done",
    "r{} = x / y\n  s{} = r{} + 1",
    "t{} = [Box(x), Box(w)]",
    "u{} = match Box(y) do Box(v) then v / 2 done",
];

fn numbers(rng: &mut Lcg) -> String {
    let outer = rng.pick(&["round(2.5)", "2.5", "2"]);
    let body = rng.statements(&NUMBERS, 3).join("\n  ");
    let result = rng.pick(&["x", "y", "[x, y]", "0"]);
    let call = rng.pick(&["f(1, 2)", "f(2.5, 1)", "f(1, 2.5)", "0"]);
    format!(
        "tag Boxed = Box(_)\nw = {outer}\nf = program(x, y) do\n  {body}\n  {result}\ndone\nprint({call})"
    )
}

const HELPERS: [&str; 7] = [
    "half = program(n) do n / 2 done",
    "pick = program(n) do item([1, 2], n) done",
    "root = program(n) do sqrt(n) done",
    "more = program(n) do n + 1.5 done",
    "twice = program(n) do half(half(n)) done",
    "both = program(n) do [pick(n), root(n)] done",
    "wrap = program(n) do [n] done",
];

/// The helpers `helper` calls, itself included.
fn needs(helper: &str) -> &'static [usize] {
    match helper {
        "half" => &[0],
        "pick" => &[1],
        "root" => &[2],
        "more" => &[3],
        "twice" => &[4, 0],
        "both" => &[5, 1, 2],
        _ => &[6],
    }
}

fn helpers(rng: &mut Lcg) -> String {
    let names = ["half", "pick", "root", "more", "twice", "both", "wrap"];
    let called = [rng.pick(&names), rng.pick(&names)];
    let defined: BTreeSet<usize> = called.iter().flat_map(|c| needs(c)).copied().collect();
    let definitions: Vec<&str> = defined.iter().map(|&i| HELPERS[i]).collect();
    let [first, second] = called.map(|helper| {
        let argument = rng.pick(&["1", "2.5", "x", "round(1.5)"]);
        format!("{helper}({argument})")
    });
    format!(
        "x = {}\n{}\nu = {first}\nv = {second}\n[u]",
        rng.pick(&["1", "2.5"]),
        definitions.join("\n"),
    )
}

const SPREADS: [&str; 9] = [
    "g = program(z) do {...r, id: z} done",
    "h = program(z) do {...r, n: z / 2} done",
    "c{} = r.id",
    "d{} = r.n",
    "e{} = r.n + 1.5",
    "f{} = item([1, 2], r.n)",
    "s{} = {...r, id: \"s\"}",
    "t{} = {...r, n: 1}",
    "u{} = {...r, n: 2.5}",
];

const USES: [&str; 5] = [
    "v{} = g(\"s\")",
    "w{} = g(1)",
    "y{} = h(1)",
    "z{} = h(2.5)",
    "k{} = [r.n, round(1.5)]",
];

fn spreads(rng: &mut Lcg) -> String {
    let mut body = rng.statements(&SPREADS, 2);
    for one in rng.statements(&USES, 2) {
        let inner = match one.split_once(" = ") {
            Some((_, call)) if call.starts_with("g(") => Some(SPREADS[0]),
            Some((_, call)) if call.starts_with("h(") => Some(SPREADS[1]),
            _ => None,
        };
        if let Some(inner) = inner
            && !body.iter().any(|s| s == inner)
        {
            body.insert(0, inner.to_string());
        }
        body.push(one);
    }
    format!("f = program(r) do\n  {}\n  1\ndone\nf", body.join("\n  "))
}

type Family = fn(&mut Lcg) -> String;

pub fn programs() -> Vec<String> {
    let families: [(u64, Family); 3] = [
        (0x9e37_79b9_7f4a_7c15, numbers),
        (0x1234_5678_9abc_def1, helpers),
        (0x0bad_c0de_cafe_f00d, spreads),
    ];
    families
        .into_iter()
        .flat_map(|(seed, family)| {
            let mut rng = Lcg(seed);
            (0..EACH).map(move |_| family(&mut rng))
        })
        .collect()
}
