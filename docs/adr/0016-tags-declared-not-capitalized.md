# ADR 0016 — Tags are declared, not capitalized; a `tag` declaration is a closed variant type

- Status: accepted (2026-11-07)
- Context: language design for user-defined variants, `docs/plan.md`
  ("Variants are structural and inferred — no declarations"; "named types are
  an advanced tier … kids never write type declarations"), ADR 0010 (first-use
  variant layout families), ADR 0015 (the host vocabulary in `checker/src/vocab.rs`).
  Supersedes the lexical rule that an uppercase-initial identifier *is* a tag
  (`parser/src/grammar.pest`). Decided with the owner over a long design
  conversation. This is a one-way syntax door: it changes how tags are written
  in every program.

## Context

Today a variant tag springs into existence purely from **capitalization** — an
uppercase-initial identifier is a tag, a lowercase one is a variable, decided in
the lexer with no declaration. Two problems with that for a language aimed at
kids:

1. **Capitalization is invisible, load-bearing magic.** `color` and `Color` mean
   entirely different things, and a miscapitalization silently flips meaning with
   no safety net — you can match on a tag you never defined and can't define.
2. **There is no way to get exhaustive `match`.** The checker already has the
   machinery — a *closed* variant row (a `Row` with an `Empty` tail) and
   `close_match` (`checker/src/infer/`), which errors "match doesn't handle X"
   on an uncovered closed-row tag, and which the ADR-0015 host contract relies on
   today — but a user has no way to *declare a closed set*, so their matches stay
   over open rows and always need an `else`.

The owner wants: tags you **declare** (not conjure by capitalizing), and
**exhaustive matching**. Those two converge on one feature.

## Decision

### 1. Tags are introduced by declaration, not by capitalization

A name is a tag **iff** a `tag` declaration (user-written or a compiler-provided
built-in) is in scope. Capitalization becomes **pure style** — `up` and `Up` are
equally valid names, and either can be a tag (if declared) or a variable (if
bound). The lexical case split is removed; `ident` and `tag_name` merge into one
`name` lexeme.

Tag-vs-variable is resolved in `lower`, not the grammar (the grammar gets
*simpler*):
- A `match` **pattern head is always a tag** (goat patterns never bind a bare
  variable — binders live only inside the payload parens), so there is no
  ambiguity there; an undeclared pattern tag is a spanned **"unknown tag"** error.
- A bare `Name` in expression position resolves by precedence: a local binding →
  variable (a binding shadows a tag); else a declared tag → nullary tag; else a
  builtin; else the existing "unknown name" error (with a "did you mean the tag
  `…`?" hint when close).
- `Name(args)` resolves to a **tag construction** iff `Name` is a declared tag
  (and not locally bound), else an ordinary function application — which is why
  `Other(s)` and a call share one syntax, disambiguated by the declaration.

A miscapitalized or misspelled tag (`Dwon` with no `tag Dwon` in scope) is thus a
catchable checker error — the safety net the old lexical rule could never give.

### 2. A `tag` declaration groups tags into a closed variant type

```
tag Red | Green | Blue                              # flat set; name optional
tag Num(n) | Word(s) | Items(xs)                    # payload-carrying cases
tag Tree = Leaf | Node({left: Tree, right: Tree})   # named — referenced in the payload
```

The `|`-separated declaration **closes** the set, and each tag is **bound** to
its group. Constructing a tag therefore yields that *closed* type (not an open
row), so a `match` over it is checked **exhaustive with no annotation** — a
missing arm is the existing `close_match` error; `else` stays optional. A tag
belongs to **exactly one group**. The **name is optional**: omit it for a flat
set, give it (`tag Name = …`) when something must refer back — today that means
**recursion**, and tomorrow type annotations if we ever add them.

This is spelled as *tags* and is deliberately **not** the deferred "named type /
annotation" tier: the closedness rides in on the declaration, so no annotation
syntax is needed at a match site.

### 3. Recursive groups reuse the existing μ-types

`tag Tree = Leaf | Node({left: Tree, right: Tree})` resolves to a `Ty::Rec`
subject to the existing contractiveness rule (a cycle must cross a variant tag) —
the same machinery lists already ride (`Empty | Link(item, rest)`). No new
recursion machinery.

### 4. Literal patterns on scalars

`match` gains literal patterns for the scalar types:

```
match cmd do  "go" then …   "stop" then …   else …  done
match n   do  0 then …      1 then …        else …  done
```

A literal-pattern match is value-matching over the scrutinee's single scalar type
and **always requires an `else`** — number/string domains are infinite, so it can
never be exhaustive (bool, being finite, is the one exception). Orthogonal to the
tag work. `match` still operates on **one** type: all arms are patterns for the
scrutinee's single type (variant tags of one group, or scalar literals, or list
patterns) — never a blend of base types.

## Consequences

- The capitalization magic is gone; a tag typo is a checker error; and users can
  declare their own closed variants and get exhaustive `match` — all three of the
  owner's wants, with one small surface (`tag`).
- Structural rows, parametric polymorphism, and row polymorphism are **unchanged**
  underneath; a closed variant is `Ty::Variant(closed row)`, exactly what
  `close_match` and the ADR-0015 contract already feed mono, so ADR-0010 layout
  families and codegen need no change. "Errors come only from the checker" holds:
  every new failure (unknown/duplicate tag, non-exhaustive match, bad payload) is
  a spanned front-end diagnostic; mono/MIR/codegen see only well-typed closed
  variants.
- **Breaking, pervasive migration (the one-way door):** every tag site is
  affected. The `[]`/`[x, ...xs]` list sugar desugars to `Empty`/`Link`, so those
  get built-in `tag` declarations in the prelude; the ADR-0015 host-vocabulary tag
  *names* (`Tick`, `KeyDown`, `Up`/`Down`/…, `Polyline`, `Line`, …) are injected as
  built-in tag declarations sourced from `vocab.rs` so it stays the single source
  of truth for their payload types and the contract (this is **not** the deferred
  "move the host vocab into the prelude" — only the names become resolvable).
  Examples and test fixtures that use their own ad-hoc tags each gain a `tag` decl.

### Deliberately deferred (reversible / later tiers)

- **Generic / parameterized named types** (`tag Box(a) = …`) — v1 named groups are
  monomorphic; the roadmap's future payoff of this tier.
- **Nested patterns** (`KeyDown(Up)`, `Tick(0)`, `Node({left: Leaf})`) — matching a
  payload's value/sub-tag in the same arm; today you nest a second `match`. A
  natural follow-on (nested patterns + nested exhaustiveness).
- **Type annotations** (`program(c: Color) do …`) — not needed for v1 because
  closedness flows from the declaration; the optional group name is the hook if we
  ever add them.
- **Moving the host vocabulary into a goat prelude** — amends ADR 0015; separable
  follow-on. v1 only makes the vocab tag *names* declared.

## Amendment: every tag is closed, and `_` leaves a payload to each use

The decision above left a lone `tag Ping` open, and left lists open (`Empty`
and `Link` were lone tags), so `xs = [1, "a"]` was rejected only later, inside
the function that walked it. This amendment closes both.

1. **A lone tag is a group of one.** `tag Ping` declares the closed group
   `[Ping]`. Two lone tags never mix: `if c then Ping else Pong done` is an
   error, and `tag Ping | Pong` is how to say they belong together.
2. **A tag written without parentheses has no payload.** `tag Light = Red |
   Green`. A payload is written in parentheses: `Hit(Int)`.
3. **`_` in a payload is an inferred slot.** It is allowed wherever a payload
   type is, including inside a record or list type: `Cons(_, Pile)`,
   `More(_, _, Pairs)`, `Node(Tree, _, Tree)`, `Hit(Int, _)`,
   `Cons({x: _, y: _}, Pile)`, `Bag([_])`. Each `_` is an independent implicit
   parameter of the group, instantiated with a fresh type variable at every
   construction. Writing the group's own name in a payload marks where the
   group holds itself, and that occurrence carries the same parameters, so
   the knot is tied where a value is built: `Cons(1, Cons("a", Nil))` is an
   error at the line that builds it ("a `Pile` holds one kind of thing; this
   is a String but the earlier items are Numbers"), and a payload of a
   different shape is still unified in full. A payload written with a type
   (`Hit(Int)`) stays concrete. No annotation syntax is added: `_` is not a
   type, only a slot the declaration leaves open, and letter case never
   decides what a name means.
4. **The list is an ordinary group in the prelude**, `tag List = Empty |
   Link(_, List)`. The compiler does not build it; the sugar `[..]` and the
   list patterns desugar to `Empty` and `Link`, and a program checked with no
   prelude says that lists come from that declaration. The built-in list keeps
   its wording, "a list holds one kind of thing", and its per-item spans.
5. **The host's families stay open, as the one named exception.** The host's
   event tags (`Tick`, `KeyDown`, ...) and shape tags (`Circle`, `Line`, ...)
   are not groups: a program may handle a subset of them (ADR 0015, ADR 0020).
   A program may not declare a tag the host already provides: the error is
   "`Circle` is a tag the host already provides" with a hint to use it or pick
   another name. No two declarations share a tag name.

A `match` pins the group of its arms: every arm's tag must belong to one
group, and the `match` must handle every tag of that group or end in `else`.
A host family is the exception, as above: a program may handle a subset of it.

Mono's layout families (ADR 0010) are unchanged: they remain for the host
families and for rows narrowed by a partial `match`. An `Int` and a `Float` in
one `_` slot of a group value widen as list items do (ADR 0040), through one
path for the built-in list and user groups; a slot written with a type does not
widen. A tag declared with a payload and written bare is an error ("`Just`
takes a value: write `Just(…)`"), as is a bare-declared tag given one.

2026-12-23: a tag whose one value is the `_` slot widens too, as a tag with several does, so
`[Box(w), Box(2.5)]` is a list of `Box`es of `Float`s. It also follows the other rules of a slot,
so a few programs that divide a parameter and also box it are now
refused, as with two values ([ADR 0012](0012-built-in-constraints-and-derived-functions.md)). A
parameter that is only an `Int` where it is used directly, and reaches a `Float` through a slot,
stays an `Int` and is converted there.

## Amendment (2026-12-22): a program's tags win over the prelude's

A program may declare a tag whose name the prelude also uses, `Empty` and `Link`
among them. Otherwise every name the prelude takes, now or later, is one a
program loses.

1. **Throughout the program the name means the program's tag.** The prelude's
   definitions keep their own, so a prelude function still answers the prelude's
   tag. The two are different constructors, and a program cannot name the
   prelude's one. Naming both waits for modules.
2. **List syntax is not a name.** `[..]`, list patterns and `for` mean the
   prelude's list, whatever the program calls its tags.
3. **Host tags stay reserved**, and one program still declares a name once.
4. **The program's tag carries a label no source can spell** inside the compiler.
   It never reaches `print`, a type, a completion or a message. A reload image
   keeps it, so a prelude tag in an old model is never taken for the program's.
5. **There is no warning.** Replacing a built-in function warns; declaring
   `tag Weapon = None | Sword` is ordinary. A `match` that mistakes one tag for
   the other says whose each is, and a prelude group whose name the program also
   uses is called goat's in messages.

The typing calculus identifies a tag by its group and position, so no typing rule
changes. The proved parser semantics resolves a written tag with the program's
declarations first, and list syntax with the prelude's first.

## Amendment (2026-12-24): an arm of a list `match` is lowered once

A `match` on list patterns is a tree of matches on `Empty` and `Link`, one level for each item a
pattern reads. An arm that fits lists of several lengths sits at several leaves of that tree.
Copying its body into each leaf multiplies the program's size at every level of nesting, which
took a program-wide limit on leaves to bound. Each body is instead lowered once:

1. **An arm the tree reaches once stays at its leaf** and uses the cells read on the way there. A
   `match` where that is every arm lowers as a plain tree.
2. **Otherwise the tree first chooses.** From the first level that reaches a repeated arm downward,
   the tree is walked to answer a number: each repeated arm's own, or one for "none of them".
   `@arm = tree` is followed by the repeated arm of that number, or by the same tree walked again,
   in which every other arm is at its leaf and the leaves of the repeated ones are traps that never
   run. Above that level the tree is unchanged.
3. **A repeated arm reads again only what it names.** It takes apart the cells below that level up
   to the last one its body mentions. The tree has already shown that the list fits, so the other
   branch of each of those reads never runs.

The calculus needs nothing new: the result is `let`, `if`, `==`, `<`, numbers and `match`, and the
denotation (`lmatch`) builds the same term. There is no tag, closure or allocation. The cost is in
a `match` that has a repeated arm, below the choice: the tree is written twice, and a list that an
unrepeated arm takes is walked twice. There is no limit on list patterns; only the nesting limit
counts them.

Running every arm after the tree was rejected: each arm then reads its cells again from the start,
so a `match` whose only repeated arm is its `else` grows with the sum of the pattern lengths several
times over, and a few hundred lines of source took gigabytes to compile. A generated local function
for each shared arm changes what a `?` in the arm returns from and how the arm's names generalize.
A join point would remove the second walk, and needs a new construct in every stage and in the
calculus.
