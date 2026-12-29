import assert from "node:assert/strict";
import test from "node:test";
import { type Completions, createCompleter } from "./compile.ts";
import { AsyncCompleter, type CompleterPort, type Question, type ToCompleter, answering } from "./completer.ts";
import { compiler } from "./test-compiler.ts";

// The worker, run when the test says so.
class Port implements CompleterPort {
  onmessage: CompleterPort["onmessage"] = null;
  onerror: CompleterPort["onerror"] = null;
  terminated = false;
  queue: ToCompleter[] = [];
  asked: Question[] = [];
  #worker = answering((found) => this.onmessage?.({ data: structuredClone(found) }));

  postMessage(message: ToCompleter) {
    this.queue.push(message);
    if ("source" in message) this.asked.push(message);
  }

  terminate() {
    this.terminated = true;
  }

  run() {
    while (this.queue.length > 0) this.#worker(this.queue.shift()!);
  }
}

const at = (source: string, host: Question["host"] = "turtle"): Question => ({ source, caret: source.length, host });

function setup() {
  const ports: Port[] = [];
  const widget: { now: Question | null } = { now: null };
  const answers: Array<[string, Completions | null]> = [];
  const completer = new AsyncCompleter(
    compiler,
    () => (ports.push(new Port()), ports.at(-1)!),
    () => widget.now,
  );
  const type = (source: string, host?: Question["host"]) => {
    widget.now = at(source, host);
    completer.ask(widget.now, (found) => answers.push([source, found]));
  };
  return { ports, widget, answers, type };
}

test("the worker answers what asking on the page would, for each host", () => {
  const { ports, answers, type } = setup();
  const source = 'p = {x: 1, name: "é😀"}\nfor v in p.';
  for (const host of ["turtle", "canvas"] as const) {
    const direct = createCompleter(compiler, () => host);
    for (let end = 1; end <= source.length; end++) {
      type(source.slice(0, end), host);
      ports[0]!.run();
      assert.deepEqual(answers.at(-1), [source.slice(0, end), direct(source.slice(0, end), end)]);
    }
  }
});

test("typing ahead of the worker asks only for the latest text, and answers only that", () => {
  const { ports, answers, type } = setup();
  for (const source of ["f", "fo", "for", "forw"]) type(source);
  assert.deepEqual(ports[0]!.asked.map((q) => q.source), ["f"]);
  ports[0]!.run();
  assert.deepEqual(ports[0]!.asked.map((q) => q.source), ["f", "forw"]);
  assert.deepEqual(answers.map(([source]) => source), ["forw"]);
});

test("no answer arrives for text, a caret or a host that has moved on", () => {
  const moves: Array<Question | null> = [at("fox"), { ...at("fo"), caret: 1 }, at("fo", "canvas"), null];
  for (const moved of moves) {
    const { ports, widget, answers, type } = setup();
    type("fo");
    widget.now = moved;
    ports[0]!.run();
    assert.deepEqual(answers, [], JSON.stringify(moved));
  }
});

test("a worker that fails answers nothing and is replaced", () => {
  const { ports, answers, type } = setup();
  type("fo");
  ports[0]!.onerror!(undefined);
  assert.ok(ports[0]!.terminated);
  assert.deepEqual(answers, [["fo", null]]);
  type("for");
  ports[1]!.run();
  assert.equal(answers.at(-1)![1]!.options[0]!.label, "forward");
});

test("a browser that will not start a worker still answers, on the page", () => {
  const found: Array<string | undefined> = [];
  const widget = at("forw");
  const refuse = () => {
    throw new Error("no workers here");
  };
  new AsyncCompleter(compiler, refuse, () => widget).ask(widget, (got) => found.push(got?.options[0]?.label));
  assert.deepEqual(found, ["forward"]);
});
