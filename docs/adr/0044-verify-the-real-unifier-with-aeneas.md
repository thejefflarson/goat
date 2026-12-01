# ADR 0044 — Verify the real checker with Aeneas, starting with the unifier

- Status: accepted (2026-11-30). Step 2 is gated on the spike's go criteria.
- Amends: [ADR 0037](0037-the-proofs-cover-the-whole-language.md) decision 6
  (the Rust checker is tied to the proofs by testing). Once step 2 lands, the
  unifier is tied by proof.
- Brief: [docs/ideas/aeneas-verified-unifier.md](../ideas/aeneas-verified-unifier.md)

## Context

The proofs cover a hand-written Rocq model of Algorithm W, not the shipped Rust
checker. The two are tied by a differential over about 50,000 programs and by a
nightly fuzz. Semantic fixes land twice: since 2026-11-01, 14 of the 68 commits
that touched `infer.rs` also changed `proofs/`. Aeneas, with its frontend
Charon, translates safe Rust into a functional model a proof assistant can reason
about. The owner wants the theorems to be about the code that ships.

## Decision

1. **Backend: Rocq.** The calculus, Ott and metalib stay where they are, and the
   declarative rules are stated once. If only the Lean backend works, this plan
   stops there and the owner decides separately whether to port the calculus.
2. **Order: spike, then the unifier, then reconsider the whole engine.**
   - The spike has four go criteria (the brief lists them). If any fails, the
     fallback is to mirror W in Rust and fuzz at the unifier level.
   - The verified boundary is the substitution store and the unifier, including
     sort and lacks propagation and `drop_abs`.
   - Generalization, instantiation, held equations, flows and recursive groups
     stay outside it until the unifier is done and its maintenance cost is
     measured.
3. **Representation: an internal arena.** Inside the core, types live in an
   arena and are addressed by `u32` ids. Type variables index a `Vec`, labels
   are interned, caches are explicit `&mut`, and there is no `Rc` or `RefCell`.
   The public `ty::Ty` and `Row` do not change, and the core converts at its
   boundary, so mono, MIR and the wasm32 build are untouched.
4. **Errors as data.** The core returns `Result<_, UnifyError>` with
   id-carrying variants. The Rust shell maps ids to spans and writes the
   messages. Errors still come only from the checker, and every diagnostic still
   carries a span. Diagnostic snapshot tests must not change.
5. **Termination by fuel.** The core's existing budgets become explicit fuel,
   which matches Aeneas's Rocq backend and W's `Stable` reading.
6. **Proof gate.** Once the verified module lands, it joins ADR 0037's gate list.
   The `no-semantics-change` waiver no longer applies to it, because a
   performance-only change there needs a proof repair.
7. **Toolchain.** Charon runs on a pinned nightly compiler in a CI job only. The
   checker still builds on stable and for `wasm32-unknown-unknown`. The generated
   `.v` files are committed and diffed.
8. **Phase 7 continues.** Its statement A stands. The completeness work on the
   Rocq W's absent-field unifier (7.8m–o) is paused, because step 2 re-proves
   that unifier against the real code. Closed theorems that need no absent
   entries go on.

## Consequences

- The most change-heavy part of the checker gets theorems about the code that
  ships.
- Edits to the verified core, performance-only ones included, need proof
  repair. That cost is accepted and is measured by the spike's fourth criterion.
- The Rocq W remains the model for the rest of inference until the whole-engine
  step is decided.
- Aeneas is research software, so its version is pinned and updated
  deliberately.
