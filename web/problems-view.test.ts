import assert from "node:assert/strict";
import test from "node:test";
import type { LintDiagnostic } from "./lint.ts";
import { ProblemsView } from "./problems-view.ts";

// The little of the DOM the renderer touches.
class Node {
  tag: string;
  children: Node[] = [];
  attributes: Record<string, string> = {};
  #text = "";
  click = () => {};
  constructor(tag: string) {
    this.tag = tag;
  }
  get textContent(): string {
    return this.#text + this.children.map((child) => child.textContent).join("");
  }
  set textContent(value: string) {
    this.#text = value;
    this.children = [];
  }
  append(...nodes: Node[]) {
    this.children.push(...nodes);
  }
  replaceChildren(...nodes: Node[]) {
    this.children = nodes;
  }
  setAttribute(name: string, value: string) {
    this.attributes[name] = value;
  }
  addEventListener(_type: "click", listener: () => void) {
    this.click = listener;
  }
}

globalThis.document = { createElement: (tag: string) => new Node(tag) } as unknown as Document;

const spoke = () => new Promise((wake) => setTimeout(wake, 80));

function view() {
  const ui = { list: new Node("ol"), summary: new Node("p"), announce: new Node("p"), bar: new Node("div") };
  const went: number[] = [];
  const made = new ProblemsView(ui as unknown as ConstructorParameters<typeof ProblemsView>[0], (at) => went.push(at));
  return { ui, went, made };
}

const TEXT = "a = 1\nb = c\n";
const FOUND: LintDiagnostic[] = [
  { from: 10, to: 11, message: "no c", severity: "error" },
  { from: 0, to: 1, message: "note: here", severity: "info" },
];

test("each problem is listed with its place, its notes nested, and its place jumps there", () => {
  const { ui, went, made } = view();
  made.render(TEXT, FOUND);
  const [item] = ui.list.children;
  const [where, words, notes] = item!.children;
  assert.equal(where!.tag, "button");
  assert.equal(where!.attributes.type, "button");
  assert.equal(where!.textContent, "Line 2, column 5");
  assert.equal(words!.textContent, " no c");
  assert.equal(notes!.tag, "ul");
  assert.equal(notes!.textContent, "Line 1, column 1 note: here");
  where!.click();
  assert.deepEqual(went, [10]);
});

test("a problem with the whole program has nowhere to jump to", () => {
  const { ui, made } = view();
  made.render(TEXT, [{ from: 0, to: 0, message: "too big", severity: "error", wholeProgram: true }]);
  assert.equal(ui.list.children[0]!.children[0]!.tag, "span");
  assert.equal(ui.list.textContent, "Whole program: too big");
});

test("the summary is written only when it changes, and clearing the last problem is announced", async () => {
  const { ui, made } = view();
  made.render(TEXT, FOUND);
  assert.equal(ui.summary.textContent, "1 problem. F8 goes to it.");
  ui.summary.textContent = "untouched";
  made.render(TEXT, FOUND);
  assert.equal(ui.summary.textContent, "untouched");
  made.render(TEXT, []);
  assert.equal(ui.list.children.length, 0);
  await spoke();
  assert.equal(ui.announce.textContent, "No problems now");
});

test("the bar holds the problem under the caret and empties away from it", () => {
  const { ui, made } = view();
  made.renderBar(TEXT, FOUND, 10);
  assert.equal(ui.bar.textContent, "Line 2, column 5: no c");
  made.renderBar(TEXT, FOUND, 4);
  assert.equal(ui.bar.textContent, "");
});
