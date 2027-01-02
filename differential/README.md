# Differential tests: the proofs' models against the Rust ones

ADR 0037 (decision 6) ties the lexer and parser proved in `proofs/` to `parser/` by running both
on the same programs. (The extracted inference algorithm and its row fuzzer were retired with
Rocq W; ADR 0037, 2026-12-19 amendment.)

- `testkit/src/bin/corpus/` collects the programs (`corpus --sources`).
- `proofs/Extract/Lexer.v` and `proofs/Extract/Parser.v` extract the Rocq lexer and parser to OCaml.
- `lex_driver.ml` and `parse_driver.ml` run them on those programs and exit non-zero on any
  disagreement with the Rust lexer and parser.

- `proofs/Extract/Terms.v` extracts the two models that run on calculus terms, which
  `terms.ml` reads from the corpus: `untry`, the `?` rewrite, which `tries_driver.ml` compares
  with `checker/src/tries.rs` ([below](#the--rewrite)), and `chain_form`, which
  `chain_driver.ml` compares with `chain_list_pattern` ([below](#the-list-chain)).

Run it with `make -C proofs differential` (it is part of `make -C proofs ci` and of the `coq`
workflow).

## The lexer

`proofs/Extract/Lexer.v` extracts the Coq lexer `lex` (`proofs/Syntax/Lexer/Lexer.v`) to
OCaml, and `lex_driver.ml` compares it with `parser::lexer::lex` token for token,
kind and span, with spans counted in code points (the model reads a list of
Unicode code points; the Rust lexer reads UTF-8). `parser/examples/lex_dump.rs`
writes what the Rust lexer says:

- the Unicode identifier tables, from `unicode_ident`, as ranges of the code
  points of 128 and up (`X` lines). The Coq development declares the two
  predicates and does not copy the tables, so this is where they are checked: the
  driver gives `lex` these tables, and first checks that the model's own ASCII
  answers are the same as the tables';
- one line per source (`L` lines): every `.goat` file of the repo, every program
  `corpus --sources` collects (the examples, the code blocks of `docs/llm.md`,
  every string literal of the checker and parser sources, and the four generators
  at three seeds, whether or not the program is in the fragment), and a
  fixed-seed fuzz of lexer fragments (unterminated strings, `1e+`, `start at`,
  names of 255 characters, non-ASCII identifiers, code points no token takes).

Any disagreement prints the source and both token lists and fails the run. It
reads the grammar's ordered classes and the model's longest-match choice as the
same lexer; if they ever differ, this is where it shows.

## The parser

`proofs/Extract/Parser.v` extracts the executable parser `parse_fuel`
(`proofs/Syntax/Peg/Exec.v`, with `pf_sound`) and the generated `rule_name`, and
`parse_driver.ml` compares its tree with `parser::interp::parse`, node for node.
`parser/examples/parse_dump.rs` reads the lexer differential's sources (`lex_dump`'s
output, the same files, generated programs and fuzz) and writes, per source, a
`P` line: the parser's tokens (a name `I<text>`, a number `N`, a string `S`,
anything else `Y<text>`, with space, tab, line break and `%` in a text written as
`%` and two hex digits) and the Rust tree as nested parentheses (`ERR` when `parse`
fails). Every seventeenth source that parses also gets up to eight token positions
broken three ways (the token dropped, doubled, or swapped with the next), so the
comparison covers rejections and backtracking as well as accepted trees.

The two read the same generated grammar. What this pins is the Rust interpreter's
ordered choice, repetition, `$` and contextual-word matching against the
relation's semantics. A source `parse` refuses only for nesting (`MAX_NESTING`) is
not written; the model has fuel in its place (`400 * (tokens + 8)` in the driver).
Running out of fuel, a different tree, or a parse on one side only prints the
tokens and both results and fails the run.

## The `?` rewrite

The parsing theorem reads `e?` as the `match` the checker rewrites it to, by a model of that
rewrite (`proofs/Syntax/Denotation/Tries.v`, ADR 0051). `corpus --tries` writes each program that
holds a `?` twice, as calculus terms: as lowered, with each `?` marked option or result from the
checker's types, and as rewritten. `tries_driver.ml` runs `untry` on the first and requires the
second exactly.

The programs are one for each place a `?` can stand, which must all be compared, and those the
repository holds that need no more of the prelude than `Option` and `Result`. The rest are
counted on stderr: programs the checker rejects, and programs that call a builtin or a prelude
function. The calculus export has no term for a builtin such as `print`, nor for the trap some
prelude functions end in, so carrying the prelude's declarations would not be enough to read
them.

A program is also left out where the two build terms that differ and behave the same: a `?`
after the first argument of a call or the first field of a spread (the model's calls and spreads
take one value at a time, so it names the call so far), and a block where the rewrite moves a
function above a value (the model leaves it in place). `conformance/tests/question_mark.rs` runs
those three shapes on every backend, with operands that print.

## The list chain

A list destructuring that is called across is lowered to one check and read per cell, and the
denotation reads it as `chain_links` (`proofs/Syntax/Denotation/Denotation.v`). `corpus --chain`
writes a program for each pattern of up to three names, with and without a rest, ending in each of
the names, with the term lowering made. `chain_driver.ml` builds `chain_form` for the same pattern
and requires that term. The one difference it allows is the label inside the trap, which the
calculus leaves free. `checker/tests/list_pattern_shape.rs` pins the lowered shape, and
`conformance/tests/list_destructure.rs` runs both lowerings of one program on the backends.

## The list matches

A `match` on list patterns is lowered to a tree of matches on `Empty` and `Link`, and the
denotation reads it as `lmatch`. `corpus --trees` writes every `match` of up to three patterns of
up to three items each, on a list literal and on a name, with and without an `else`, whose arms
agree on a type, with the term lowering made. `tree_driver.ml` builds `lmatch` for the same arms
and requires that term, again allowing the label inside a trap. This covers the form where an arm
several lengths reach runs after the tree, reading only what it names, and the others stay in it.

