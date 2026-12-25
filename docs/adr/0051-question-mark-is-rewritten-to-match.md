# ADR 0051 — `?` is rewritten to `match` after inference

- Status: accepted (2026-12-24)
- Context: ADR 0050 (errors are values), ADR 0037 (the proofs cover the whole language), ADR 0045
  (certified acceptance). The brief, with the typing rules, is
  [docs/ideas/option-and-result.md](../ideas/option-and-result.md).

## Context

`e?` takes the value out of `Ok` or `Some`, or makes the nearest `program` answer the failure. goat
has no type annotations and no `return`, so the checker must find out which of the two types `e` is
without letting the order of statements or definitions change the answer, and no backend or proof
should have to learn an early exit.

## Decision

1. **Inference decides the type.** A `?` is decided as soon as its operand or its program's answer is
   known. Until then it waits with the other unsettled facts, its type variables are not
   generalized, and it moves outward while an enclosing scope can still say something. It is refused
   only when nothing left can. No choice is made by default, so nothing depends on which was seen
   first.
2. **A rewrite removes it.** After inference the checker turns each `?` into a `match` whose failure
   arm is the program's answer and whose success arm is the rest of the program. Where two paths
   join, as after an `if`, the rest becomes a local function. Function definitions move up as far as
   their own dependencies allow, so that the rest can still name them. MIR, both backends, the
   interpreter and the certificate see only `match` and calls.
3. **No new typing rule.** The calculus, the unifier and the certificate checker are unchanged. What
   the certificate checks is the rewritten program.
4. **The parsing theorem reads `?` as the rewritten `match`.** The denotation marks each `?`, and
   `proofs/Syntax/Denotation/Tries.v` rewrites the marked program as `checker/src/tries.rs` does.
   A parse does not know whether a `?` takes an option or a result, so `parse_denotes_lc` holds
   for every assignment of the two. A `?` at the top level or in a loop's body is a `Reject`. The
   refusals that rest on types or on the host (an operand that is neither, a `?` in `update` or
   `draw`) leave the tree denoting a term. The nesting limit is a resource bound, outside the
   calculus. The printer never writes a `?`, as it never writes a loop. `make differential`
   compares the model with the shipped rewrite.

## Consequences

- Each `?` nests the rest of its program one `match` deeper, so it counts several times toward the
  nesting limit. A program with more than about 60 is refused as nested too deeply.
- `?` is refused inside a loop's body, at the top level and in `update` and `draw`. A function written
  elsewhere and then named as `update` gets an ordinary type mismatch instead of the `?` message.
- The model is the meaning of `?` in the proofs; no theorem relates it to a separate semantics of
  early exit. It differs from the rewrite in two ways that behave the same: it takes a call's
  arguments and a spread's fields one at a time, and it leaves functions where they are written.
  The conformance suite compares the rewrite on every backend.

## Alternative rejected

Writing the denotation in continuation-passing style, so that each `?` gets its meaning where it
is read. It changes the statement and the proof of every chain and block case. Marking the `?` and
rewriting the whole program afterwards changes one rule of the denotation and follows the shape of
the Rust.
