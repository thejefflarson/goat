//! Writes the programs of the differential test (ADR 0037, decision 6), one per
//! line, with what the Rust checker says about each:
//!
//!     MODE <TAB> SEXP <TAB> VERDICT <TAB> SOURCE
//!
//! The lexer and parser differentials (`differential/README.md`) read the
//! sources these lines carry.
//!
//! The programs are every goat source the repository holds (`examples/`, the
//! code blocks of `docs/llm.md`, every string literal in the checker's Rust
//! sources and tests) plus generators run at fixed seeds. A program is kept when it is
//! in the fragment of `proofs/goat_ln.ott`: numerals, Float literals, strings,
//! unit, booleans, functions, calls, `if` with an `else`, the twelve binary
//! operators on Int, Float, String and Bool, `and`, `or` and `not` (read as the
//! `if` they are derived forms of: `a and b` is `if a then b else false`,
//! `a or b` is `if a then true else b`, `not a` is `if a then false else true`), `let` of any value, record
//! literals with distinct labels, field access, spread (`{...p, x: v}`) and
//! rest patterns, using only names it binds.
//! The calculus generalizes a `let` of a syntactic value (`is_gen_value` in
//! `proofs/Calculus/Defs.v`, the checker's `is_syntactic_value`) and types any other
//! `let` monomorphically (`T_LetMono`). Of a value that is neither a function
//! nor a bare numeral, the algorithm leaves the `Literal` variables of its type
//! shared and generalizes the rest, as the checker does (ADR 0038). A function that calls itself, or that
//! belongs to a group of functions that mention each other, is a `letrec` of
//! the group (`T_Letrec`), generalized once the whole group is typed, as the
//! checker does. A group whose functions are not next to each other in their
//! block (a value binding between them) is written as one `letrec`, placed
//! after the last binding its members mention and before the value bindings
//! that use it.
//!
//! The calculus has no implicit Int-to-Float widening: elaboration writes
//! `float(e)` where the checker accepts an Int for a Float (an operand beside a
//! Float operand, each operand of `/` that is not a Float, an argument to a Float parameter, a
//! branch of an `if` whose result is a Float, a numeral inside a comparison). A numeral the checker settled as a Float
//! elsewhere is written bare, which the calculus types at `Float`. This reader
//! inserts the coercions from the checker's node types, so the differential test
//! also checks that those places are exactly where the checker widens. `+ - *`
//! on operands the checker leaves as type variables are generic in the calculus
//! and are compared, a record passed to one included (the calculus applies them
//! to records of numbers field by field). A program is outside the fragment when an operator's
//! operands are not all Int, Float, String or Bool or open numeric variables, when
//! a comparison has an operand that is a parameter's generic type
//! (`differential/README.md`), or when a rest pattern has no fields.
//! Every other program outside the fragment is counted under one `Feature` it
//! uses, the first in that enum's order.
//!
//! A program in which the checker gives some node a recursive type is mode `R`
//! (mode `K` when the recursive type's body holds a record with an open row),
//! and its verdict writes a recursive type as `(mu mK. T)`, `mK` naming the
//! binder by its depth. A field the checker reads as a method (a `program(self)`
//! written directly in a record literal) is written `(meth e)`: the calculus
//! gives the methods of one literal a single receiver (`T_Obj`).
//!
//!     cargo run -q -p goat_testkit --bin corpus > corpus.tsv
//!
//! With `--maybe-calls` it also counts, on stderr, the programs whose check makes a `unify` call
//! outside the class `unify_plain`'s most-general claim covers because a reading holds an entry
//! of uncertain presence (`goat_unify::stats::CallClass`).
//!
//! With `--certify` it writes no corpus. It certifies each accepted program (ADR 0045), of the
//! sources above and of the other test directories, and counts the outcomes.
//!
//! With `--coverage` it writes no corpus. It checks each source with the shipped prelude and
//! counts, on stdout, the accepted programs that use a construct `typing` in `proofs/Calculus/Defs.v`
//! has no rule for (`docs/design/certified-acceptance-inventory.md`).
//!
//! With `--tries` it writes the programs that hold a `?` instead, for the differential of the
//! proofs' model of the rewrite (`differential/README.md`).
//!
//! With `--chain` it writes list destructurings lowered as a chain, for the differential of the
//! proofs' `chain_links` (`differential/README.md`). With `--trees` it writes `match`es on list
//! patterns, for the differential of the proofs' `lmatch`.
//!
//! With `--sources` it writes every source it collected, whether or not it is
//! in the fragment, one per line as decimal code points: the programs the
//! lexer's differential test reads (`parser/examples/lex_dump.rs`).

mod certify;
mod chain;
mod coverage;
mod emit;
mod generate;
mod known;
mod tree;
mod tries;
mod walk;

use std::path::Path;

fn main() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let (mut sources, origins) = walk::collect(&root);
    let flag = |name| std::env::args().any(|arg| arg == name);

    if flag("--coverage") {
        coverage::report(&sources, &origins);
    } else if flag("--certify") {
        sources.extend(goat_testkit::corpus::other_test_programs());
        certify::report(&sources, flag("--samples"));
    } else if flag("--chain") {
        chain::write();
    } else if flag("--trees") {
        tree::write();
    } else if flag("--tries") {
        tries::write(&sources);
    } else if flag("--sources") {
        for source in &sources {
            let code_points: Vec<String> = source.chars().map(|c| (c as u32).to_string()).collect();
            println!("{}", code_points.join(" "));
        }
    } else {
        emit::write(&sources, flag("--maybe-calls"));
    }
}
