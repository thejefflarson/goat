# ADR 0009 — Strings are UTF-8 byte sequences, literals are immortal data-segment objects

- Status: accepted (2026-11-02)
- Context: Phase 5 (strings), ADR 0002, `docs/mir.md`, `docs/plan.md`

## Context

Phase 5 gives strings a runtime. Three choices are expensive to reverse once
programs, the host ABI, and later phases (concat, equality, lists of strings)
depend on them: how a literal is laid out in memory, how much string
functionality Phase 5 commits to, and what a string's bytes mean.

## Decision

1. **Layout.** A string is a heap object `[header][len: u32][bytes…]`
   (ADR 0002's header). A literal is an immortal object (`rc == u32::MAX`) that
   lives in the data segment, so it is never allocated, retained, or freed.
   Mono emits only the raw UTF-8 bytes of each distinct literal, one `DataId`
   per entry in `Program.data`; each backend builds the object and chooses the
   offsets. Identical literals share one entry.
2. **Phase 5 surface.** A string can be bound, passed, returned, and stored in
   a record, and the program can print it only as the program root, through the
   host import `goat.print_string(ptr)`. Printing mid-program, concatenation,
   and equality arrive in Phase 8. Mortal strings and host-provided strings
   (which need allocation and a drop path) arrive in Phase 8.5.
3. **Encoding.** A string is a sequence of UTF-8 bytes. `len` is the **byte**
   length. There is no codepoint indexing and no normalization; any later
   operation that needs code points iterates the bytes. This is the one-way
   door: it matches the WIT canonical ABI's UTF-8 `string`, so strings cross
   the component boundary without transcoding.

## Consequences

- Backends and the interpreter treat every string pointer as immortal in
  Phase 5, so reference counting never touches one and `live` allocations are
  unaffected by string literals.
- The interpreter surfaces the root string's bytes as `Outcome.root_string`;
  compiled backends call `goat.print_string` with the object pointer.
- Making a string mortal later changes only the allocation site and the drop
  path; the layout and the `Ptr(Str)` type stay.
- `char_at` makes the first string a program builds at run time: the backend
  allocates `12 + n` bytes through the runtime allocator (`rc = 1`, `len = n`,
  the code point's bytes copied from the source), and the normal drop path frees
  it like a host-supplied string. A code point is a non-continuation byte plus
  the continuation bytes after it; the scan and the copy are bounded by the
  header's `len`, so they stay inside the string even if it is not valid UTF-8.
  Code points are the unit for `char_count` and `char_at`; grapheme clusters are
  not provided.
- Because `len` counts bytes, a string with multi-byte characters has a `len`
  larger than its character count; user-facing length, if added, must say so.

## Amendment (2026-12-20): string building

The owner approved string building on 2026-12-20, for the goat-owned editor (#265,
[ADR 0047](0047-goat-owns-the-editor-document.md)). It arrives as two `text` built-ins, declared in
`prelude/prelude.goat` and listed in `goat_abi::INTRINSICS`:

- `join_text(a, b)` returns `a`'s bytes followed by `b`'s. If either string is empty, it returns
  the other without allocating.
- `byte_slice(s, start, count)` returns `count` bytes starting at byte position `start`. Positions
  count from 0, and a negative `start` counts from the end (−1 is the last byte), as in Python. The
  owner decided on 2026-12-20 that goat counts from 0; `byte_at`, `char_at` and `item` move to 0 in
  the same change.
  - It requires `count ≥ 0` and the range `start .. start + count` to lie within the string.
  - It traps outside that range, and when a cut falls inside a code point, so slicing valid UTF-8
    always gives valid UTF-8.
  - When several faults hold, every backend reports the first of: a negative `count`, a `start`
    still below 0 after the length is added, a range past the end (computed without overflow), a
    cut inside a code point. Both ends are cut points, so a `count` of 0 at a continuation byte
    traps too: a position inside a character is never a valid place to cut, empty or not.

Both results are fresh heap strings with a reference count of 1, built with one allocation each.
Their cost is linear in the output length, so appending in a loop is quadratic; appending in place
is deferred. The grammar, the type system and the calculus are unchanged: foreign declarations are
already covered by `T_Var` and `st_host`/`tr_host`. The proof gate is met by a worked example,
`proofs/Examples/Strings.v`.

Rejected alternatives:

- `+` on strings, which changes the `Numeric` sort (ADR 0012) and confuses `"1" + 2`;
- interpolation, which changes the grammar and needs to-text for every type;
- a polymorphic `join` over `appendable`, which has no model in the calculus (deferred);
- strings as lists of characters.
