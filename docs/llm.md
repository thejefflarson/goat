# goat for language models

goat is a new language, so a model has never seen it in training. This file is
the whole language as it runs **today** — paste it into context before asking a
model to read or write goat. It describes what actually compiles and runs on the
current build, and marks clearly what is not usable, so a model does not
generate code the compiler rejects.

If a feature is under "Not yet", the compiler will reject it with a clear error.
Prefer the forms under "What runs today".

A test (`cli/tests/llm_doc.rs`) type-checks every ```` ```goat ```` block in this
file, and checks that every ```` ```goat error ```` block is rejected, so the
examples cannot drift from the compiler. Plain ```` ``` ```` blocks are fragments
and are not checked.

## In one paragraph

goat is a typed, garbage-collector-free scripting language that compiles to
WebAssembly and runs under a wasm runtime (the CLI uses wasmtime). It is
functional and immutable: there are no variables to reassign — a program is one
expression, and its value is the program's output. Statements are expressions
joined with `;`, and loops are expressions of type `Unit`.
Types are inferred (Hindley-Milner), so you never write a type annotation.

## Running a program

```
goat run program.goat      # compile to wasm and run it, printing the result
goat build --wasm program.goat -o out.wasm   # just emit the wasm module
goat check program.goat    # type-check only
goat build program.goat -o out   # a standalone native executable
goat build game.goat -o Game.app # a signed macOS app bundle (interactive programs)
```

`check`, `build` and `run` work out from the names a program uses whether it is
written for the turtle or the canvas; `--turtle` and `--canvas` choose instead.
All of them print the same warnings on stderr, and a warning changes no exit
status. A canvas program cannot be built for a board (`--target embedded`).
With `--board c3|c6|rp2040`, `check` and `build` refuse a program that names a `foreign` function
the board does not provide: the turtle's `forward`, or a `foreign` line of your own for hardware the
board does not have ("this board has no `forward`"). Declaring one without naming it is fine. The
boards provide `gpio` `write` `(Int, Bool) -> Unit`, `timer` `delay` `(Int) -> Unit`, `timer`
`millis` `() -> Int` and `serial` `print` `(String) -> Unit`. The c3 also provides `strip` `set`
`(Int, Int, Int, Int) -> Unit` and `strip` `show` `(Int) -> Unit` for a WS2812 ("NeoPixel") strip:
`set(index, red, green, blue)` colours one light of 64, counting from 0, with colours from 0 to
255, and `show(pin)` sends them all to the strip on that pin. A value out of range changes nothing.

`goat build` emits LLVM IR and has clang link it with `libgoat_native.a`,
which the `goat` binary carries (`cargo build -p goat_cli` builds it in; a copy
beside the executable or at `$GOAT_NATIVE_LIB` takes precedence). `$GOAT_CLANG` picks the clang; otherwise
it tries `clang-23`, `clang-17`, then `clang`. The executable prints to stdout,
reports a trap on stderr as `goat run` does and exits non-zero, and takes
`-o OUT.svg` to save the turtle's drawing. An interactive program opens an
AppKit window on macOS. When `-o` ends in `.app`, the build writes a macOS app
bundle (`Contents/MacOS/<name>`, `Info.plist`, a default icon) and signs it ad
hoc with `/usr/bin/codesign`; a run-once program refuses `.app`, and so does any
non-macOS host.

The program's result is its **final expression**. The runtime prints that value
whatever its type, the same way `print` would: a number, boolean, string, tag,
record, list or function. A final `Unit` (a call to `print`, a loop) prints
nothing extra.

## What runs today

### Numbers, booleans, operators

```goat
print(1 + 2 * 3);   # 7   — usual precedence, left-associative
print(10 / 4)       # 2.5 — numbers are floating point
```

```goat
n = 4
print(-n);          # -4
print(1 < 2)        # true — comparisons: <  <=  >  >=  give a boolean
```

Arithmetic is `+ - * /`. `true` and `false` are booleans. `print` shows its
argument on a line of its own and returns `Unit`; it works on every type. It is
ordinary goat code in the prelude (see "Describing a value" below), so a
definition of your own named `print` replaces it, with a warning.

Whole numbers have their own type, `Int`. `a // b` divides and rounds down,
`a % b` is the remainder (it takes the sign of `b`), and `round`, `floor`,
`ceil` and `truncate` turn a decimal into an `Int`. `sqrt` takes a number;
`sin`, `cos` and `tan` take degrees. `//` and `%` work on decimals too: the
result is a decimal, `7.5 // 2` is `3`, and dividing a decimal by zero gives
`inf` or `nan`.

```goat
print(17 // 5);              # 3
print(17 % 5);               # 2
print(7.5 // 2);             # 3
print(round(2.5));           # 3
print(sqrt(16))              # 4
```

### Bindings: `name = value`

A binding names a value, then the rest of the program follows. Bindings are
expressions; the last expression is the result.

```goat
x = 10
y = x + 5
y                # 15
```

Value bindings are **sequential and shadow**: a later binding of the same name
replaces the earlier one for the code after it.

```goat
score = 1
score = score + 1   # the right-hand `score` is the old 1
score               # 2
```

### Sequencing: `a; b`

`a; b` runs `a`, drops its value, then runs `b`; it is `b`'s value. A trailing
`print(1);` is `Unit`. Bindings scope over the statements after them.

```goat
print(1); print(2); 3     # prints 1, 2; value 3
```

A statement ends only at `;`: `print(1) (2)` is a call of `print(1)` and
`print(1) -2` is a subtraction, so write `print(1); (2)`. A loop or a bare call
that is not the last thing in a block needs the `;`.

### Booleans and equality: `and`, `or`, `not`, `==`, `!=`

```goat
x = 7
print(x > 1 and x < 10 or x == 100);
print(not x == 8);
print(x != 3)
```

`==` and `!=` compare numbers, strings, booleans, records, tags and lists —
anything with no function inside. `and`/`or` skip the right side when the left
decides. Loosest first: `or`, `and`, `not`, `==`, comparisons, `+ -`, `* /` — so
`not a == b` is `not (a == b)`.

### Loops

```goat
repeat 3 times do print("hi") done;
for i from 1 to 5 do print(i * i) done;      # 1 to 5, both included
for x in [3, 1, 2] do print(x) done;
```

A loop is a `Unit` expression; the body's value is dropped. The counter is a
`Number`. `for` counts up only (`from 5 to 1` runs zero times). `from`, `to` and
`in` are words only in a `for` header; `for`, `and`, `or`, `not` are reserved.

### Conditionals: `if … then … else … done`

```goat
n = 5
if n < 2 then n else n - 1 done
```

`then` and `else` branches must have the same type. The whole `if` is an
expression. (An `if` with no `else` is allowed only when the `then` branch has
the unit type — rare today; prefer the full form.)

### Functions: `program(params) do body done` (or `function(...)`)

`program` and `function` are the same keyword — two spellings of one thing. Use
whichever reads better; `program` is the kid-facing default.

```goat
double = program(n) do n * 2 done
double(21)       # 42
```

```goat
fib = function(n) do
  if n < 2 then n
  else fib(n - 1) + fib(n - 2)
  done
done
fib(10)          # 55
```

A function's value is its body; there is no `return`.

Functions are **first-class values**: pass them as arguments, return them, store
them in record fields.

```goat
double = program(n) do n * 2 done
apply = program(f, x) do f(x) done
apply(double, 21)   # 42
```

Every function of a block is visible **from the top of the block**, so order
does not matter: functions call each other and themselves, and a line may call
one written below it. A function a value uses is typed before the value is, so
the value does not fix the types it can take.

```goat
x = twice(4)
twice = program(n) do n * 2 done
x                # 8
```

Running a function before a value it reads exists is refused:

```goat error
b();             # error: `b` uses `m` before it is defined
m = 5
b = program() do m done
b()
```

A function's name wins in its whole block over a built-in and over an enclosing
block or parameter: with your own `sum`, lines above it call yours. A value of
the same name shadows it from the line where the value is written, as any value
does, until the function's own line:

```goat
print(f());      # 2: the function
f = 1
print(f);        # 1: the value
f = program() do 2 done
f()              # 2: the function again
```

### Closures

A function can use a variable from the scope around it; it captures the value
when the function is made.

```goat
make_adder = program(a) do program(b) do a + b done done
add_ten = make_adder(10)
add_ten(5)       # 15
```

### Records: `{field: value, …}` and `record.field`

```goat
origin = {x: 0, y: 0}
spot = {x: 3, y: 4, z: 5}
spot.x           # 3
```

Field access is **row-polymorphic**: a function that reads `.x` and `.y` works
on any record that has at least those fields, whatever else it carries.

```goat
origin = {x: 0, y: 0}
spot = {x: 3, y: 4, z: 5}
add_up = program(p) do p.x + p.y done
add_up(origin) + add_up(spot)   # 0 + 7 = 7
```

Records nest, and field access chains: `{point: {x: 1}}.point.x` is `1`.

`+ - * /` work on records of numbers field by field. `{...p, x: 3}` copies `p`
with `x` replaced, and `{a, b} = p` or `program({a, b})` takes a record apart by
field name (`...rest` keeps whatever is left).

```goat
step = {x: 1, y: 2} + {x: 10, y: 20}
moved = {...step, x: 0}
distance_squared = program({x, y}) do x * x + y * y done
distance_squared(moved)   # 0 + 22 * 22 = 484
```

A spread **updates** a field `p` has and **extends** `p` with one it lacks, so a
misspelled name adds a field instead of changing one. It never changes a
field's type: `{...p, x: "hi"}` is an error when `x` is a number.

```goat
ball = {x: 1, y: 2}
moved = {...ball, x: 5}          # update: x is 5
tagged = {...ball, color: "red"} # extend: a new field
oops = {...ball, z: 5}           # a typo for x adds z; x is still 1
moved.x + tagged.y + oops.x
```

```goat error
ball = {x: 1, y: 2}
{...ball, x: "hi"}
```

### Methods: `self`, `.` and `::`

A function written inside a record can take `self` as its first parameter. That
makes it a *method*, and the record is handed to it as `self`.

`ball.moved()` calls `moved` and hands it `ball` as `self`. A method gives back
something new, and `ball` itself doesn't change, so keep the result:
`ball2 = ball.moved()`. Methods chain, and the receiver can be a parameter.

```goat
ball = {
  x: 1,
  moved: program(self) do {...self, x: self.x + 1} done,
  at: program(self, x) do {...self, x: x} done
}
ball2 = ball.moved()
step = program(b) do b.moved().x done
ball2.x + ball.moved().moved().x + step(ball)   # 2 + 3 + 2 = 7
```

A record can't hold its own constructor, because that would make the record
refer to itself and goat values are acyclic. To make another one, use any of:

- a prototype copy, `{...ball, x: 5}`, which has exactly `ball`'s type, so it
  goes in the same list;
- a method that returns a modified copy, like `at` above: `ball.at(5)`;
- a top-level function, `make_ball(5)`.

```goat
ball = {x: 1, moved: program(self) do {...self, x: self.x + 1} done}
make_ball = program(x) do {x: x, moved: program(self) do {...self, x: self.x + 1} done} done
balls = [ball, {...ball, x: 5}, make_ball(9)]
sum(change_each(balls, program(b) do b.moved().x done))   # 2 + 6 + 10 = 18
```

`::` takes a function out of a record without handing it the record. Use it for
plain functions, the ones without `self`: `tools::double(5)`. `.` means "record,
do this", and `::` means "borrow the record's tool".

```goat
math = {
  double: program(n) do n * 2 done,
  clamp: program(x, low, high) do
    if x < low then low else if x > high then high else x done done
  done
}
math::clamp(math::double(7), 0, 10)   # 10
```

The two do not mix. `.` on a function without `self` is an error, and so is `::`
on a method (`ball::moved()`; write `ball.moved()`).

```goat error
tools = {double: program(n) do n * 2 done}
tools.double(5)
```

The checker says: "`double` has no `self`, so `tools.double(5)` can't hand it
`tools`. Call it with `tools::double(5)`. If `double` is meant to work on
`tools`, make it a method by writing `self` first: `program(self, n)`." For the
other direction it says: "`moved` has `self`, so call it with a dot:
`ball.moved()`. `::` is for functions without `self`, like `math::double(5)`."

```goat error
ball = {x: 1, moved: program(self) do {...self, x: self.x + 1} done}
ball::moved()
```

Two other mistakes have their own messages. `self` only works in a function
written right inside a record, and it has to be the first parameter. Records in
one list must agree on which fields are methods: "`f` is a method in one record
and a plain function in the other, so they don't have the same shape. Start both
with `self`, or neither."

```goat error
add = program(self, n) do n done
1
```

### Tags and `match`

A tag is declared with `tag`. Written without parentheses it has no payload;
with them it builds a variant when it is called with one. `match` takes a value
apart by its tag. A `match` over numbers or strings needs an `else`, since they
can never be exhausted.

Every tag belongs to a group, and a group is closed: a `match` over it must
handle every tag, with no `else`. Tags that go together are declared together,
`tag Shape = Circle(Number) | Dot`, and a lone `tag Done` is a group of one. Two
groups never mix, so `if c then Done else Dot done` is an error.

A tag of yours may use a name the prelude uses, such as `Some`, `None`,
`Ok`, `Err`, `Empty` or `Link`. Throughout your program the name then means your tag, and you
cannot name the prelude's one. The prelude's functions still answer their own,
and `[..]`, list patterns and `for` still mean the built-in list. Within one
program a name is declared once.

A payload type is `Number`, `Int`, `Bool`, `Unit`, `String`, a record or list of
those, the group's own name, or `_`. Each `_` leaves a type to each use, so a
group with `_` is generic: `Disc(5)` and `Disc("big")` both work when `tag
Shape = Disc(_) | Square(_)`. The group's own name marks where it holds itself,
with the same `_`s, so one value never mixes the types in its slots. A payload
written with a type, like `Hit(Int)`, keeps it.

```goat
tag Shape = Disc(_) | Square(_)

area = program(shape) do
  match shape do
    Disc(r) then 3 * r * r
    Square(side) then side * side
  done
done

print(area(Disc(2)));
print(area(Square(3)));
match 5 do
  0 then "zero"
  else "other"
done
```

A list is a group in the prelude, `tag List = Empty | Link(_, List)`. You can
write your own.

```goat
tag Light = Red | Green | Amber
tag Tree = Leaf | Node({left: Tree, right: Tree})
tag Pile = Nil | Cons(_, Pile)

seconds = program(light) do
  match light do
    Red then 30
    Green then 25
    Amber then 5
  done
done

size = program(tree) do
  match tree do
    Leaf then 0
    Node(n) then 1 + size(n.left) + size(n.right)
  done
done

count = program(pile) do
  match pile do
    Nil then 0
    Cons(head, rest) then 1 + count(rest)
  done
done

print(seconds(Green));
print(size(Node({left: Leaf, right: Leaf})));
print(count(Cons(1, Cons(2, Nil))));
print(count(Cons("a", Nil)))
```

A pile of numbers and words together is an error where it is built:

```goat error
tag Pile = Nil | Cons(_, Pile)
xs = Cons(1, Cons("a", Nil))
```

The host (the turtle) provides tags of its own, like `Circle`, `Tick` and
`KeyDown`. You use them as they are, and declaring one again is an error. The
host's own families are the one place a program may handle only some of the tags.

A host can also own a type of its own, such as an image. Its prelude names the
type, `image = foreign type "canvas" "image"`, and writes it in the signatures
of its functions. A value of that type is a handle: you get one from the host,
pass it back, and compare two with `==` or `!=`, which asks whether they are
the host's same one. It is not a number, so you cannot add or order it, spread
it or look inside it, and a handle of one type never stands in for another, not
even in a comparison. `print` shows a handle as its type's name, `<image>`.
Naming `image` as a value is an error, because it names a type. The host is
told when your program has let go of a handle. A handle cannot be part of an
interactive program's model.

### Describing a value

`describe(x)` turns a value of any type into a `Value`, a group of tags the
prelude declares, so a goat program can show or walk a value however it likes.
`print` is goat code over it: it describes its argument, then writes the
`Value` with the write builtins.

| A value of this type | describes as |
| --- | --- |
| `Number` | `ValNumber(n)` |
| `Int` | `ValWhole(n)` |
| `String` | `ValText(s)` |
| `Bool` | `ValBool(b)` |
| `Unit` | `ValUnit` |
| a list | `ValItems(items)`, a list of `Value` |
| a record | `ValFields(fields)`, a list of `{label, value}` in sorted label order |
| a tag | `ValTag(name, args)`, a list of the payload's slots (`Hit(2)` is `ValTag("Hit", [ValWhole(2)])`) |
| a function | `ValFunction` |

Output goes through four builtins, each with one fixed type: `write_text(s)`
appends a string, `write_number(n)` a `Number`, `write_whole(n)` an `Int`, and
`end_line()` ends the line. Nothing is printed until one of them runs.

```goat
write_items = program(xs, first) do
  match xs do
    [x, ...rest] then
      if first then nothing() else write_text(", ") done;
      write_value(x);
      write_items(rest, false)
    [] then nothing()
  done
done

write_value = program(v) do
  match v do
    ValNumber(n) then write_number(n)
    ValWhole(n) then write_whole(n)
    ValText(s) then write_text(s)
    ValBool(b) then if b then write_text("yes") else write_text("no") done
    ValUnit then write_text("-")
    ValItems(xs) then
      write_text("<");
      write_items(xs, true);
      write_text(">")
    ValFields(fs) then write_text("<record>")
    ValTag(name, args) then write_text(name)
    ValFunction then write_text("<function>")
  done
done

write_value(describe([1, 2, 3]));
end_line()
```

Tags in `Value` start with `Val` so they do not collide with the tags a program
declares. A top-level string prints raw and a string inside a list, record or
tag prints quoted; `print` does that, a printer of your own does what it writes.

### Lists

`[1, 2, 3]` is a list; `[]` is the empty list. A list pattern takes one apart.

```goat
sum_all = program(xs) do
  match xs do
    [] then 0
    [first, ...rest] then first + sum_all(rest)
  done
done
sum_all([1, 2, 3, 4])    # 10
```

A pattern can also take a list apart in one step, on the left of `=` or as a
parameter: `[a, b] = xs`, `[first, ...rest] = xs`, `program([x, y]) do … done`.
It works on any list. If the list has a length the pattern doesn't fit, the
program stops at the pattern with a message such as "this list has 1 item but
the pattern takes 2", "this list is empty but the pattern takes at least 1" or
"this list has more than 2 items but the pattern takes 2". For a list written
out as `[1, 2, 3]`, the mismatch is an error before the program runs. Use
`match` when a wrong length is an ordinary case to handle.

```goat
swap = program([a, b]) do [b, a] done
[x, y] = swap([1, 2])
print(x);    # 2
print(y)     # 1
```

Lists come with a toolbox, no setup needed: `length`, `first`, `rest`, `item`
(counts from 0; a negative position counts from the end), `add`, `join`, `reverse`, `sort`, `sum`, `biggest`, `smallest`,
`has`, `each`, `change_each`, `keep` and `count`. `first`, `rest`, `item`, `biggest` and
`smallest` may find nothing, so they answer an [option](#options-something-or-nothing).

```goat
scores = [7, 1, 9, 4]
big = program(n) do n > 3 done
double = program(n) do n * 2 done
print(sort(scores));                          # [1, 4, 7, 9]
print(change_each(keep(scores, big), double)); # [14, 18, 8]
print(item(scores, 2));                       # Some(1)
print(join(scores, [5, 6]));                  # [7, 1, 9, 4, 5, 6]
print(has(scores, 4));                        # true
sum(scores)                                   # 21
```

### Comparing and sorting: `<`, `<=`, `>`, `>=`

`<`, `<=`, `>` and `>=` order any two values of the same type, as long as the
type holds no function. The rules, by kind of value:

- **Numbers** compare by value, and an `Int` compares with a `Float`.
- **Strings** compare in dictionary order by Unicode code point, so a shorter
  prefix is smaller: `"app" < "apple" < "apply"`. Capitals come before
  lowercase letters.
- **Bools**: `false < true`.
- **Tags** go in declaration order, leftmost lowest. `tag Level = Low | Medium
  | High` gives `Low < Medium < High`. Two values of the same tag compare by
  payload: `Hit(1) < Hit(2)`.
- **Lists** compare element by element from the left. The first difference
  decides, and a list that runs out first is smaller: `[1, 2] < [1, 3]`,
  `[1, 9] < [2]`, `[1, 2] < [1, 2, 0]`, `[] < [1]`.
- **Records** compare field by field in label order, which is alphabetical,
  not the order written, because `{x, y}` and `{y, x}` are the same type. The
  first unequal field decides. To rank by another field first, compare a list
  or a tag payload instead.
- **Functions** can't be compared; it is an error.

```goat
tag Level = Low | Medium | High
tag Shot = Miss | Hit(Int)
a = "app" < "apple"                  # true
b = false < true                     # true
c = Low < High                       # true
d = Hit(1) < Hit(2)                  # true
e = [1, 9] < [2]                     # true: 1 < 2 decides
f = [1, 2] < [1, 2, 0]               # true: the shorter list runs out first
g = {name: "Zed", age: 3} < {name: "Amy", age: 9}   # true: age is compared before name
h = [[2, 8], [1, 9], [2, 3]]
sort(h)                              # [[1, 9], [2, 3], [2, 8]]
```

`sort`, `biggest`, `smallest` and `insert_sorted` use the same order, so they
work on strings, records and lists too: `sort(["pear", "apple", "fig"])`. `None`
is below every `Some`.

```goat error
f = program(n) do n done
f < f
```

The checker says: "can't compare functions with `<`". Details are in
`docs/adr/0036-structural-ordering.md`; `examples/ordering.goat` walks through
every rule.

### Dictionaries: `dict()`

Use `dict()` where you would use an object as a map in JavaScript. It maps keys
to values and keeps them in key order. `set` and `remove` don't change the
dictionary; they give back a new one, so they chain and the old one stays as it
was. `get` gives back `Some(value)` or `None`, so a lookup never fails.

```goat
scores = dict().set("ana", 3).set("bo", 5)
more = scores.set("cy", 1)
points = match more.get("ana") do
  Some(n) then n
  None then 0
done
print(points);                 # 3
print(more.has("bo"));         # true
print(more.keys());            # ["ana", "bo", "cy"]
print(more.values());          # [3, 5, 1]
print(more.remove("bo").size()); # 2
print(scores.size());          # 2, still
more.each(program(name, score) do print(name) done)
```

All the keys of one dictionary share a type, and so do all its values. A key can
be anything `<` can order: numbers, strings, lists, records, tags. `dict_by`
takes the ordering as a function, `less(a, b)`, true when `a` goes first:

```goat
countdown = dict_by(program(a, b) do a > b done).set(1, "one").set(3, "three")
print(countdown.keys());       # [3, 1]
by_age = dict_by(program(a, b) do a.age < b.age done)
people = by_age.set({age: 9, name: "Zed"}, 1).set({age: 3, name: "Amy"}, 2)
change_each(people.keys(), program(p) do p.name done)   # ["Amy", "Zed"]
```

Each operation takes about log2(n) steps (`size` visits every entry).

### Options: something or nothing

Some lookups may find nothing: `item`, `first`, `rest`, `biggest`, `smallest`,
`char_at`, a dictionary's `get` and `try_receive`. They answer an option, which
is `Some(value)` when there is something and `None` when there isn't. An option
is a value of its own, not the thing inside it, so `item(xs, 0) + 1` is an error.

```goat
colors = ["red", "green", "blue"];
print(first(colors));                          # Some("red")
print(item(colors, 9));                        # None
match item(colors, 1) do
  Some(color) then print(color)                # green
  None then print("no such color")
done;
print(unwrap_or(item(colors, 9), "gray"));     # gray
print(expect(first(colors), "no colors"));     # red
print(first(colors) == Some("red"));           # true
half = program(n) do if n % 2 == 0 then Some(n // 2) else None done done;
print(and_then(half(12), half));               # Some(3)
print(and_then(half(6), half))                 # None
```

- `unwrap_or(option, fallback)` is what is inside, or `fallback` for `None`.
- `expect(option, why)` is what is inside, and stops the program with the text `why` for `None`.
- `and_then(option, next)` hands what is inside to `next`, which answers an option itself, and
  stays `None` for `None`.

A program may make options of its own with `Some` and `None`. Dropping an option as a statement
is fine. `byte_at` and `byte_slice` are not options: a bad position stops the program.

### Results: it worked, or why it didn't

A result is `Ok(value)` when something worked and `Err(why)` when it didn't.

```goat
prices = dict().set("tea", 3);
price = program(thing) do
  ok_or(prices.get(thing), join_text("no price for ", thing))
done;
match price("pie") do
  Ok(coins) then print(coins)
  Err(why) then print(why)                     # no price for pie
done;
print(unwrap(price("tea")));                   # 3
print(to_option(price("pie")));                # None
ignored = price("pie");                        # dropped on purpose
print(price("tea"))                            # Ok(3)
```

- `ok_or(option, why)` is `Ok` of what is inside, or `Err(why)` for `None`.
- `unwrap(result)` is what `Ok` holds. For `Err(why)` it stops the program with `why`, which
  has to be text.
- `to_option(result)` is `Some` of what `Ok` holds, or `None`; the reason is dropped.

`unwrap_or`, `expect` and `and_then` are for options, not results.

**You may not drop a result.** A result, or an option holding one, is refused when it is thrown
away: before a `;`, as a loop's body, or as the program's last value. `match` it, `unwrap` it, or
give it a name (`ignored = …`) to drop it on purpose. The checker cannot see this inside a general
function, where the value's type is not yet known, or when `each` is given a function that answers
a result.

```goat error
price = program(thing) do ok_or(dict().set("tea", 3).get(thing), "no price") done;
price("pie");
print("done")
```

### `?`: hand a failure back

Inside a `program`, `e?` takes the value out of `Ok` or `Some`. For `Err(why)` or `None` the
`program` stops there and answers that failure, so the `program` must answer a result or an option
itself.

```goat
prices = dict().set("tea", 3).set("cake", 5);
price = program(thing) do ok_or(prices.get(thing), join_text("no price for ", thing)) done;
total = program(a, b) do Ok(price(a)? + price(b)?) done;   # not: price(a)? + price(b)?
print(total("tea", "cake"));                  # Ok(8)
print(total("pie", "cake"))                   # Err("no price for pie")
```

- Wrap the answer yourself, in `Ok(…)` or `Some(…)`.
- `?` returns from the nearest `program` only, and works in an `if` and a `match` arm.
- Both sides are results, holding the same kind of `Err`, or both are options. To cross over
  write `ok_or(option, why)?` in a result and `to_option(result)?` in an option.
- `?` is refused at the top level, inside a loop's body, and in `update` and `draw`: use `match`.
- goat has to be able to tell which of the two it is. When nothing says, use `match`.

### Turtle drawing

`forward`, `back`, `left`, `right` take a number (degrees for turns), `pen_up`
and `pen_down` take nothing, and `color` takes a name or a `"#rrggbb"` code. The
turtle starts in the middle facing up. `goat run` needs `-o FILE.svg` to save
the drawing.

```goat
color("purple");
for side from 1 to 60 do
  forward(side * 3);
  right(89)
done
```

### Interactive programs: `init`, `update`, `draw`

A program that defines `init`, `update` and `draw` is run by its host, not once
through. The host calls `update(model, event)` for each event, which returns the
new model, and `draw(model)`, which returns a list of shapes. Only the events
`update` names are sent. See `examples/interactive.goat`, `examples/shapes.goat`
and `examples/canvas/` for the events and shapes each host knows.

An interactive program has no turtle: `forward`, `color` and the other turtle
commands are errors in it, even in a function nothing calls. Return shapes from
`draw` instead.

`goat run` runs an interactive program with no window, to check what it prints and draws: it calls
`draw`, then sends 60 frame events (`Tick` or `Frame`, 16 milliseconds each) and calls `draw` after
each, with no key or pointer events. What the program prints goes to stdout, `goat: ran 60 frames`
goes to stderr, and `-o OUT.svg` saves the last picture. A program whose `update` names no frame
event is drawn once. `--interpret` does not run interactive programs.

```goat
init = {ticks: 0}

update = program(model, event) do
  match event do
    Tick(dt) then {...model, ticks: model.ticks + 1}
    else model
  done
done

draw = program(model) do
  [Line({x1: 0, y1: 0, x2: model.ticks, y2: 10, color: "red"})]
done
```

### Reading a string: `byte_length` and `byte_at`

A string is UTF-8, and these two builtins count **bytes**, not characters.

```goat
print(byte_length("goat"));     # 4
print(byte_length("é"));        # 2: one character, two bytes
print(byte_at("goat", 0));      # 103, the byte for "g"
print(byte_at("goat", -1))      # 116, the byte for "t": -1 is the last
```

`byte_at(s, i)` counts from 0, like `item(xs, 0)`, and gives an `Int` from 0 to
255. A negative position counts from the end: -1 is the last byte. A position
before the first byte or past the last one stops the program with a trap
pointing at the call. Neither builtin allocates. See
`examples/vowels.goat`.

### Reading a string by character: `char_count` and `char_at`

These two count Unicode **code points**, which is not always what you see as
one character.

```goat
print(char_count("goat"));       # 4
print(char_count("é"));          # 1 (byte_length says 2)
print(char_count("日本"));        # 2
print(char_at("goat", 0));       # Some("g")
print(expect(char_at("日本", 1), "two characters"));    # 本
print(unwrap_or(char_at("日本", -1), "?"));            # 本: -1 is the last character
print(char_at("日本", 2));        # None
print(char_at("goat", 0) == Some("g")) # true
```

`char_at(s, i)` counts from 0, like `item(xs, 0)`, and a negative position
counts from the end. It answers `Some(character)`, or `None` for a position
before the first character or past the last one, so take the character out as
below. `char_count` and `char_at` read
the whole string up to the position, so use them for short words, not in a hot
loop over a long text.

Some emoji and accented letters are several code points: a thumbs-up with a skin
tone (`"👍🏽"`) is 2, and a family emoji joined with zero-width joiners is 5.
`char_count` says 2 and 5, and `char_at` hands back the pieces. Grapheme
clusters (what a reader sees as one character) are not supported. `char_count`
does not allocate; `char_at` allocates the new string, which the program frees
when it is no longer used. See `examples/letters.goat`.

### Building a string: `join_text` and `byte_slice`

```goat
greeting = join_text("hello, ", "goat");
print(greeting);                       # hello, goat
print(byte_slice(greeting, 7, 4));     # goat
print(byte_slice(greeting, -4, 4))     # goat: a negative start counts from the end
```

`join_text(a, b)` is a new string holding `a`'s bytes and then `b`'s. If either
one is empty it gives back the other without copying. `byte_slice(s, start,
count)` is `count` bytes of `s` from byte position `start`. It counts from 0
like `byte_at`, and a negative `start` counts from the end (-1 is the last
byte). `count` is never negative. Both results are new strings the program frees
when it is done with them.

`byte_slice` stops the program, with a trap pointing at the call, if `count` is
below 0, if `start` is before the first byte, if the slice goes past the end, or
if either end falls inside a multi-byte character (cutting `"é"` after its first
byte). Slicing valid text always gives valid text.

Each call copies its whole result, so building a long string by adding to the
end in a loop takes time that grows with the square of the number of additions.
That is fine for a line or a label and slow for a large document.

`+` does not join strings: write `join_text(a, b)`. There is no built-in way to
turn a number into text; `examples/building_text.goat` writes a whole number out
digit by digit with `byte_slice("0123456789", d, 1)`.

### Stopping on purpose: `trap`

`trap` stops the program with a message. It fits wherever a value is expected, and the
message is any text, written out or built while the program runs:

```goat
half = program(n) do
  if n % 2 == 0 then n // 2 else trap(join_text("not even: ", "odd")) done
done
print(half(4))
```

This prints `2`. The message must be text (`trap(3)` is an error), and there is exactly one.

### Working together: `change_together`

```goat
square = program(n) do n * n done
print(change_together([1, 2, 3, 4], square))   # [1, 4, 9, 16]
```

`change_together(xs, f)` is `change_each(xs, f)` with the work shared among tasks: it cuts `xs`
into at most 8 parts in order, gives each part to a task, and joins the results back in the order
of `xs`. Use it when `f` takes long and does not depend on the other items. `f` should only
compute: what several tasks print can come out in any order. A trap in `f` stops the program as it
would in `change_each`. It is written in goat on top of `spawn`; see `prelude/prelude.goat`.

`agent(inbox, state, update)` is the other helper: a task that owns `state` and changes it one
message at a time. Messages go to `inbox`, a `channel()`. For each one the task asks
`update(state, message)`, which answers `Some(new_state)` to go on or `None` to stop; the
handle's `receive()` is then `Ok` of the state it stopped with. A message can carry a reply channel for the
agent to answer on. See `examples/creatures.goat`, and `examples/canvas/mandelbrot.goat` for
`change_together`.

### Tasks: `spawn`

```goat
job = spawn(program() do 6 * 7 done);
print(job.receive());                  # Ok(42)
print(unwrap(job.receive()) + 1)       # 43
```

`spawn(task)` runs `task`, a program with no parameters, and gives back a handle whose
`receive()` waits for the task to finish and answers a `Result`: `Ok(answer)` for a task that
finished. `unwrap(job.receive())` takes the answer out, or `match` it. As with any result, a
program that drops `job.receive()` is refused; to wait for a task and ignore its answer, write
`ignored = job.receive()`. `spawn(work())` is rejected: `spawn` takes the program to run,
`spawn(program() do work() done)`.

A task that fails answers `Err` with the words the program would have stopped with, and the
program carries on:

```goat
divide = program(n) do spawn(program() do 12 // n done) done;
match divide(0).receive() do
  Ok(x) then print(x)
  Err(why) then print(why)             # division by zero
done
```

That covers a `trap`, a call to the host that fails, an arithmetic stop such as `1 // 0`, and a list
pattern that doesn't fit. `unwrap(job.receive())` stops the program with those words. Running out of
memory, calling yourself too deeply, Stop, and waiting for a message nobody can send still stop the
program. So does a failure nobody listens to: at once when no handle is left, when the last handle
is dropped, or at the latest when the program ends.

This holds everywhere except on a board, where a failed task still stops the program at its
`spawn`; `--target embedded` builds and runs behave like a board. A window never ends, so a task's
handle kept in the model is checked for a failure nobody heard when the model lets go of it, or when
the window closes.

A task is a thread of the computer, so tasks can run at the same time and what they print can come
out in any order; a program whose channels each have one sender, whose tasks wait only in
`receive` and where only one task prints gives the same output every run. Set `GOAT_DETERMINISTIC=1`
when running a program built with `goat build` to run one task at a time, in the order they were
spawned, for output that repeats exactly: the next task starts only when the running one waits in
`receive`, looks with `try_receive`, or ends.

### Channels: `channel` and `bounded_channel`

```goat
talk = channel();
talk.send("hello");
talk.send("goat");
print(talk.receive())                  # hello: the oldest message comes out first
```

`channel()` makes a channel: `send(x)` puts a message on it and `receive()` takes the oldest one
off, waiting for one if none has arrived. `bounded_channel(n)` is a channel that holds at most `n`
messages, and `send` waits while it is full. A handle is a record of functions that each take the
handle first, so these are dot calls (`talk.send(3)`), and a function can take a handle as a
parameter, and a channel can be sent on a channel to say where to reply. One channel carries one
type of message, and `c = channel()` fixes it at the first `send`.

### Looking without waiting: `try_receive`

```goat
talk = channel();
print(talk.try_receive());             # None: nothing has arrived
talk.send(7);
print(talk.try_receive())              # Some(7)
```

`try_receive()` on a channel is `Some(message)` when one is waiting, taking it off, and `None`
when none is; it never waits. On a task's handle it is `Some(Ok(answer))` once the task is done and
`None` before (`match` the `Some`, then `match` what it holds), so a program that must not stand still, such as an interactive one, can start a
task in `init` and ask on every frame. See `examples/canvas/background.goat`.

On the hosts that run a task to the end when it is spawned (the interpreter, wasm, the editor's
and the web's windows and the boards) a `receive` that finds nothing waiting, or a `send` on a full bounded
channel, would wait for a task that cannot run, so the program stops with "waiting for a message
nobody can send", pointing at the call; on a board (`--target embedded`) the message is "tasks
can't wait for messages on this device yet". Send a task's messages before it starts if it must run
there. See `examples/channels.goat` and
[ADR 0048](adr/0048-concurrency-primitives-on-platform-threads.md).

### Comments

```goat
# everything after a # to the end of the line is a comment
1
```

## Types, in brief

Types are fully inferred; you never annotate. The inferencer is Hindley-Milner
with row-polymorphic records. A binding made with `=` whose value is a function,
a literal, a name, or a record or spread (`{...r, k: v}`) of such values is generalized, so a generic
function bound with `=` can be used at several types. A *computed* binding (a
call, a `match`, an `if`, a field access) has one type; use it at two types and
the checker suggests writing it as a function so it re-specializes per use:

```goat
id = program(x) do x done
print(id(1));            # OK
print(id(true))          # OK — id is generic
```

One sharp edge to know (standard HM): a function **passed as a parameter** is
monomorphic inside the body — it cannot be used at two different types there.

```goat error
both = program(f) do a = f(1)  f(true) done   # ERROR: Number vs Bool
1
```

Bind the generic function with `=` and call it directly, or pass it once per
type, instead.

## Not yet (the compiler will reject these)

Do not generate these; each one fails on the current build.

- **`+` on strings.** `+` adds numbers. To join two strings write
  `join_text(a, b)`.

```goat error
greeting = "hello, " + "goat"
print(greeting)
```

- **`::` as a namespace.** `::` only takes a function out of a record you
  have: no `math::sqrt` from a module, no `Shape::Circle`.

```goat error
tools = {double: program(n) do n * 2 done}
math::double(5)
```

- **Assigning a field.** Fields are never assigned; `self.x = 5` doesn't exist.
  Write `{...self, x: 5}` and keep the result.
- **Methods on strings or lists.** `"hi".length()` and `[1, 2].sum()` don't
  exist; call `length("hi")` or `sum([1, 2])`.
- **`return`.** A reserved word with no syntax; a function's value is its body.

```goat error
f = program(n) do return n done
f(1)
```

- **Named types** (`type Point = {x: Number}`). Only `tag` declares a type.

```goat error
type Point = {x: Number}
1
```

- **Type annotations of any kind.** goat will not get them.

## Complete worked examples

Each of these runs today with `goat run`.

```goat
# Recursion — the tenth Fibonacci number. Prints 55.
fib = program(n) do
  if n < 2 then n
  else fib(n - 1) + fib(n - 2)
  done
done
fib(10)
```

```goat
# Functions as values. Prints 42.
apply = program(f, x) do f(x) done
double = function(n) do n * 2 done
apply(double, 21)
```

```goat
# Records and row-polymorphic field access. Prints 7.
origin = {x: 0, y: 0}
spot = {x: 3, y: 4, z: 5}
add_up = program(p) do p.x + p.y done
add_up(origin) + add_up(spot)
```

```goat
# A closure and a list. Prints 6.
scale = program(k) do program(n) do n * k done done
triple = scale(3)
sum(change_each([1, 2, 3], triple)) / 3
```

## Checklist before handing goat back

- The program's **final expression** prints, whatever its type; use `print`
  for anything shown along the way. `print` returns `Unit`, not its argument.
- Repeat with `repeat`, `for` or recursion; there is no `while`.
- Take a variant or list apart with `match`; a `match` over numbers or strings
  needs an `else`.
- Compare with `==` and `!=`; combine with `and`, `or`, `not`.
- No string concatenation, no `return`, no named types.
- Call a method with `.` (`ball.moved()`) and a plain function from a record
  with `::` (`tools::double(5)`); never `ball::moved()` or `tools.double(5)`.
- Keep the result of a method: `ball2 = ball.moved()`. A method never changes
  `ball`.
- Use `dict()` for a map (`dict().set(k, v)`, `.get(k)` is `Some(v)` or
  `None`), not a record with computed keys.
- `item`, `first`, `rest`, `biggest`, `smallest` and `char_at` answer an option:
  `match` it, or use `unwrap_or`, `expect` or `and_then`.
- Never drop a result: `match` it, `unwrap` it, or name it (`ignored = price("pie")`).
- `?` only works inside a `program` that itself answers a result or an option.
- No field assignment, no `::` namespaces, no methods on strings or lists.
- No type annotations anywhere.
