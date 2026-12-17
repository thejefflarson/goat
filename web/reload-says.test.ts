import assert from "node:assert/strict";
import test from "node:test";
import { reloadSays } from "./reload-says.ts";
import { compiler } from "./test-compiler.ts";

const reset = (kind: string, ...args: string[]) => reloadSays(compiler, { outcome: "reset", reason: { kind, args } });

// The sentences are goat's (`goat::Reloaded::says`, with its own tests); this
// checks only that the browser reads them through the compiler.
test("a refresh and a reset say what goat says", () => {
  assert.equal(
    reloadSays(compiler, { outcome: "refreshed" }),
    "Updated: the ball kept going with your new `update`.",
  );
  assert.equal(
    reset("method_lost", "grow"),
    "Your sketch started over because the ball got a new method, `grow`.",
  );
  assert.equal(
    reset("type_changed", "x", "Number", "String"),
    "Your sketch started over because `x` changed from a `Number` to a `String`.",
  );
});

test("a reset without a reason falls back", () => {
  assert.equal(
    reloadSays(compiler, { outcome: "reset" }),
    "Your sketch started over because your change reshaped what it remembers.",
  );
});
