# Verify the real checker with Aeneas

> **Amended 2026-12-01.** The owner chose Verus over Aeneas. This brief is the
> record of the original plan; see the
> [amendment to ADR 0044](../adr/0044-verify-the-real-unifier-with-verus.md#amendment-2026-12-01-verus).

Owner, 2026-11-30: "Aeneas testing the actual inference engine is a huge plus."
The owner asked to plan the whole epic. Decisions are in
[ADR 0044](../adr/0044-verify-the-real-unifier-with-verus.md).

## The problem

ADR 0037 asks for proof that the checker matches the rules. Today that proof
covers a hand-written Rocq model of Algorithm W (`proofs/Inference/`). It
does not cover the Rust checker. The two are tied only by testing: the
extracted W is compared with `checker/src/infer/` on about 50,000 corpus
programs and by the nightly fuzz. Since 2026-11-01, 14 of the 68 commits that
touched `infer/` also had to change `proofs/`. Examples are held equations,
the `Quot` sort, and sorts on presence variables.

## Tools

- **Aeneas** translates safe Rust to a pure functional model in Lean, Rocq,
  F\* or HOL4. Its frontend, **Charon**, reads the Rust compiler's internal
  representation, so it needs a pinned nightly compiler.
- **What Aeneas cannot translate:** interior mutability (`Rc`, `RefCell`,
  `Cell`) and raw pointers. Support for closures is partial, and there is no
  model of `HashMap`.
- **What would change in the checker:** `infer/` has 5,764 non-test lines.
  It keeps one mutable `Inferer`, a substitution of `Rc` values, `RefCell`
  caches, and pointer-identity sets for recursive types. Before Aeneas can
  translate it, its core must move to:
  - an arena of types addressed by `u32` ids;
  - type variables that index a `Vec`;
  - interned labels;
  - explicit `&mut` caches in place of `RefCell`;
  - loops in place of closures;
  - errors returned as data.

## What the idea assumed, and what holds

- **"Aeneas tests the actual engine."** Aeneas proves rather than tests. Its
  subject is the core after the refactor, not today's code. Spans, messages and
  error recovery stay as unverified Rust around a verified core.
- **"Aeneas removes dual maintenance."** Not quite. There is then one copy of
  the algorithm instead of two, but any edit to the verified core changes the
  generated model and can break proofs. That includes performance-only edits,
  which today can use the `no-semantics-change` waiver.
- **"Use the Lean backend."** Aeneas's Lean backend is its most mature. But
  goat's calculus, Ott and metalib are all Rocq, about 58,000 lines, and stating
  the rules in two proof assistants would bring the drift back one level up.
  Lean cannot compile to `wasm32-unknown-unknown`, so an inference core written
  directly in Lean is ruled out too.
- **"The Phase 7 work is wasted."** Partly. The calculus, its metatheory, and
  the lemmas about the calculus's own relations carry over. The proofs about
  the Rocq W's code (soundness in `GoatInfer*.v` and the code-specific parts of
  `GoatComplete*`) remain a blueprint only.

## Plan

1. **Spike, 3–5 sessions.** A standalone arena unifier in Aeneas's style,
   covering base types, functions, closed and open rows, uncertain fields,
   the occurs check and the `Any`/`Eq` sorts. Translate it to Rocq, and to Lean
   for comparison. Prove the base-and-function fragment sound against `teq`.
   Make one performance-only edit and count the proof lines it breaks. Compare
   speed with `unify_ty`. Build for wasm32. All four go criteria must hold:
   1. the Rocq backend translates the crate on Rocq 9.1.1 with metalib and no
      hand-written axioms;
   2. the fragment's soundness takes 2 sessions or fewer, at no more than about
      1.5 times the lines of the comparable `proofs/Inference/UnifySound.v` lemmas;
   3. it is no slower, and the wasm32 build is green;
   4. the performance-only edit breaks fewer than about 10% of the proof's lines.

   If any criterion fails, fall back to restructuring the Rust unifier to
   mirror W function for function, plus a differential fuzz at the unifier
   level.
2. **The real unifier (B), 25–40 sessions, on a go.** Move the substitution
   store and the unifier into an Aeneas-shaped `checker` module behind the
   existing `Inferer` API. Errors become data, and the shell keeps spans and
   messages. Translate it with Aeneas to Rocq, then prove it sound and most
   general against the calculus's relations: first the plain fragment, then
   rows and uncertain fields, then sorts. A CI job runs Charon and Aeneas, and
   the module joins the proof gate.
3. **The whole engine (A), 80–150 sessions, decided later on evidence.** It
   covers generalization, instantiation, held equations, flows, recursive
   groups, and finally retiring the Rocq W and the differential.

Phase 7 continues alongside. The completeness work on the Rocq W's
absent-field unifier is paused, because step 2 replaces it.
