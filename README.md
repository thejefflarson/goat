# goat

A small, statically typed programming language that compiles to WebAssembly —
built to be simple enough for a kid to read, with a real type system underneath
so it can grow into something serious. The eventual goal is a turtle-graphics
language for making drawings.

```
# examples/fib.goat
fib = program(n) do
  if n < 2 then n
  else fib(n - 1) + fib(n - 2)
  done
done

fib(10)
```

```console
$ goat run examples/fib.goat
55
```

## The language today

- Numbers, booleans, strings, and the unit value.
- `name = value  rest` — bindings, which may be recursive.
- `program(a, b) do ... done` — first-class functions; `f(x, y)` calls them.
  `function` is an accepted synonym for `program`.
- `if c then a else b done` — conditionals.
- `{x: 1, y: 2}` — records, with field access `point.x`.
- `ball.moved()` calls a method; `tools::double(5)` borrows a plain function.
- Arithmetic `+ - * /` and comparisons `< <= > >=`, which order numbers, strings,
  bools, tags (in declaration order), lists and records; functions can't be
  compared (see `docs/adr/0036-structural-ordering.md`).
- `a and b`, `a or b`, `not a` — booleans; `and`/`or` skip the right side when the
  left decides.
- `a; b` — run `a`, drop its value, then run `b`.
- `repeat n times do ... done`, `for i from 1 to 10 do ... done` and
  `for x in xs do ... done` — loops, which are `Unit` expressions.

Types are inferred — you never write a type annotation. The checker is
Hindley-Milner with **row-polymorphic records** (scoped labels), so a function
like `program(p) do p.x done` works on *any* record that has an `x`.

To have a language model read or write goat, give it [`docs/llm.md`](docs/llm.md)
— the whole language as it runs today, written for a model with no training data
on goat.

A `(…)` immediately after an expression is a **call** — `f(x)` calls `f`. A
grouped expression therefore can't start a new statement right after another
one; `1 (2)` reads as "call `1` with `2`" (and `1` is not a function, so you get
a clear error saying so). Separate statements with `;` — `print(1); (2)` — which
is also how a bare call or a loop stands as a statement.

To embed goat in your own application, see [`docs/embedding.md`](docs/embedding.md).

## Toolchain

```console
$ goat check FILE        # parse and type-check; prints the program's type
$ goat build FILE -o OUT # compile to a native executable (needs clang)
$ goat build --wasm FILE -o OUT # compile to a WebAssembly module instead
$ goat run FILE          # compile to wasm and run
```

Wasm is for development and machine code is for release: `goat build` writes a native
executable (LLVM IR linked by clang), and `--wasm` writes a WebAssembly module instead. `goat run`
executes wasm under wasmtime with the turtle or the canvas as its host. It runs an interactive program with no
window: 60 frames and no key or pointer events, printing what the program prints, and `-o OUT.svg`
saves the last picture.

`check`, `build` and `run` read from the names a program uses whether it is written for the turtle or
the canvas, `--turtle` and `--canvas` choose instead, and all of them print the same warnings on
stderr. Boards have no canvas, so a canvas program cannot be built with `--target embedded`.
With `--board c3|c6|rp2040`, `check` and `build` also refuse a call to a `foreign` function that board
does not provide, such as the turtle's `forward`.

## Layout

| Crate | Role |
|---|---|
| `parser` | the grammar (a PEG interpreter) and the concrete syntax tree |
| `unify` | the type language and the unifier, verified with Verus |
| `cert` | the certificate checker for certified acceptance |
| `checker` | lowering, name resolution, and type inference |
| `mir` | monomorphization and the mid-level IR |
| `abi` | the contract between a compiled module and whatever runs it |
| `wasm`, `llvm` | the WebAssembly and LLVM IR backends, emitted from MIR |
| `goat` | the facade: compile, check and run for embedders |
| `interface` | the hosts goat ships: their declarations and vocabularies |
| `cli` | the `goat` command |
| `native`, `wamr`, `board`, `web`, `hosts/apple/engine` | hosts and runtimes: native LLVM, WAMR, boards, the browser, Apple |
| `testkit`, `conformance` | shared test helpers and the conformance suite |

[`docs/architecture.md`](docs/architecture.md) maps every crate and the pipeline; see
[`docs/plan.md`](docs/plan.md) for the roadmap.
