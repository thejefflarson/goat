import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import type { Token } from "./compile.ts";
import type { LintDiagnostic } from "./lint.ts";
import {
  CODE_METRICS,
  SURFACE_CSS,
  applyEdits,
  changedLines,
  drawnLines,
  editBetween,
  gutterLines,
  inComment,
  lineAt,
  lineStarts,
  linesToDraw,
  mapDiagnostics,
  mapOffset,
  mapTokens,
  overlayLines,
  overlaySegments,
} from "./surface.ts";

const joined = (text: string, tokens: Token[] = [], found: LintDiagnostic[] = []) =>
  overlaySegments(text, tokens, found).map((segment) => segment.text).join("");

test("the overlay's glyphs are the text, byte for byte", () => {
  const text = "say(\"héllo 日本 😀\")\n# 😀\t end\r\n";
  const tokens: Token[] = [
    { kind: "keyword", from: 0, to: 3 },
    { kind: "string", from: 4, to: 17 },
    { kind: "comment", from: 19, to: 24 },
  ];
  assert.equal(joined(text, tokens), text);
  assert.equal(joined(text), text);
});

test("a trailing newline survives, and so does an empty text", () => {
  assert.equal(joined("a\n", [{ kind: "tag", from: 0, to: 1 }]), "a\n");
  assert.equal(joined("\n\n"), "\n\n");
  assert.deepEqual(overlaySegments("", [], []), []);
});

test("tokens and underlines colour their own runs only", () => {
  const found: LintDiagnostic[] = [
    { from: 2, to: 5, message: "bad", severity: "error" },
    { from: 4, to: 7, message: "note", severity: "info" },
  ];
  const segments = overlaySegments("ab cd ef", [{ kind: "keyword", from: 0, to: 2 }], found);
  assert.deepEqual(segments, [
    { text: "ab", token: "keyword" },
    { text: " c", problem: "error" },
    { text: "d", problem: "error" },
    { text: " e", problem: "note" },
    { text: "f" },
  ]);
});

test("spans from older text are clipped to the text there is now", () => {
  const stale: Token[] = [{ kind: "number", from: 1, to: 40 }];
  assert.equal(joined("abc", stale, [{ from: 9, to: 12, message: "x", severity: "error" }]), "abc");
  assert.deepEqual(overlaySegments("abc", stale, []), [{ text: "a" }, { text: "bc", token: "number" }]);
});

test("editBetween finds the one changed stretch", () => {
  assert.deepEqual(editBetween("hello world", "hello brave world"), { from: 6, to: 6, length: 6 });
  assert.deepEqual(editBetween("abcd", "ad"), { from: 1, to: 3, length: 0 });
  assert.deepEqual(editBetween("same", "same"), { from: 4, to: 4, length: 0 });
  assert.deepEqual(editBetween("aaa", "aaaa"), { from: 3, to: 3, length: 1 });
});

test("old colours and underlines ride along with an edit", () => {
  const edit = editBetween("let x = 1", "let xy = 1");
  assert.deepEqual(mapTokens([{ kind: "keyword", from: 0, to: 3 }, { kind: "number", from: 8, to: 9 }], edit), [
    { kind: "keyword", from: 0, to: 3 },
    { kind: "number", from: 9, to: 10 },
  ]);
  const grown = mapTokens([{ kind: "tag", from: 4, to: 6 }], { from: 5, to: 5, length: 3 });
  assert.deepEqual(grown, [{ kind: "tag", from: 4, to: 9 }]);
  const deleted: LintDiagnostic[] = [{ from: 2, to: 4, message: "m", severity: "error" }];
  assert.deepEqual(mapDiagnostics(deleted, { from: 1, to: 5, length: 0 }), []);
});

test("mapOffset sends a position inside replaced text to either end", () => {
  const edit = { from: 2, to: 6, length: 1 };
  assert.equal(mapOffset(4, edit, false), 2);
  assert.equal(mapOffset(4, edit, true), 3);
  assert.equal(mapOffset(9, edit, false), 6);
  assert.equal(mapOffset(1, edit, true), 1);
});

test("the gutter numbers every line, including the empty one after a trailing newline", () => {
  assert.deepEqual(lineStarts("a\nbc\n"), [0, 2, 5]);
  const lines = gutterLines(lineStarts("a\nbc\n"), { first: 0, end: 3 }, [{ from: 3, to: 4, message: "m", severity: "error" }]);
  assert.deepEqual(lines, [
    { number: 1, problem: false },
    { number: 2, problem: true },
    { number: 3, problem: false },
  ]);
  assert.deepEqual(gutterLines(lineStarts(""), { first: 0, end: 1 }, []), [{ number: 1, problem: false }]);
  assert.deepEqual(gutterLines(lineStarts("a\nb\nc"), { first: 2, end: 3 }, []), [{ number: 3, problem: false }]);
});

test("formatter edits apply from the back, leaving earlier offsets valid", () => {
  const text = "a  b\nc";
  assert.equal(applyEdits(text, [{ from: 1, to: 3, insert: " " }, { from: 4, to: 5, insert: "\n\n" }]), "a b\n\nc");
});

// The properties that decide where a glyph lands. Both the textarea and the overlay
// must take all of them from `.code-metrics`, so no other rule may set one.
const METRICS = [
  "font", "font-family", "font-size", "font-weight", "font-style", "font-stretch", "font-kerning",
  "font-variant-ligatures", "font-feature-settings", "line-height", "letter-spacing", "word-spacing",
  "tab-size", "white-space", "text-indent", "text-transform", "overflow-wrap", "word-break",
  "padding", "padding-top", "padding-right", "padding-bottom", "padding-left", "border", "border-width",
  "margin", "text-size-adjust", "-webkit-text-size-adjust",
];

interface Rule {
  selector: string;
  properties: string[];
}

// Flat list of style rules; an at-rule's body is read as rules of its own.
function rulesOf(css: string): Rule[] {
  const found: Rule[] = [];
  const walk = (source: string) => {
    let rest = source.replace(/\/\*[\s\S]*?\*\//g, "");
    for (;;) {
      const open = rest.indexOf("{");
      if (open < 0) return;
      let depth = 1;
      let close = open + 1;
      while (depth > 0 && close < rest.length) depth += rest[close++] === "{" ? 1 : rest[close - 1] === "}" ? -1 : 0;
      const head = rest.slice(0, open).trim();
      const body = rest.slice(open + 1, close - 1);
      if (head.startsWith("@")) walk(body);
      else {
        const properties = body.split(";").map((d) => d.split(":")[0]!.trim()).filter(Boolean);
        for (const selector of head.split(",")) found.push({ selector: selector.trim(), properties });
      }
      rest = rest.slice(close);
    }
  };
  walk(css);
  return found;
}

const setsMetric = ({ properties }: Rule) => properties.some((p) => METRICS.includes(p));
const owner = `.${CODE_METRICS}`;

test("only the .code-metrics rule sets a metric in the surface's own CSS", () => {
  const rules = rulesOf(SURFACE_CSS);
  const offenders = rules.filter((rule) => rule.selector !== owner && setsMetric(rule));
  assert.deepEqual(offenders, []);
  assert.ok(rules.some((rule) => rule.selector === owner && setsMetric(rule)));
});

test("the page's CSS leaves the surface's elements their .code-metrics", () => {
  const html = readFileSync(new URL("./index.html", import.meta.url), "utf8");
  const page = [...html.matchAll(/<style>([\s\S]*?)<\/style>/g)].map((m) => m[1]).join("\n");
  // A selector reaches the textarea or the overlay unless it excludes .code-metrics,
  // names another element's id, or ends in something other than `pre`, `textarea`, `*`
  // or the class itself.
  const reaches = ({ selector }: Rule) =>
    !selector.includes(`:not(${owner})`) && !/#(?!source\b)/.test(selector) && /(^|[\s>+~])(pre|textarea|\*)$|\.code-metrics$/.test(selector);
  assert.deepEqual(rulesOf(page).filter((rule) => reaches(rule) && setsMetric(rule)), []);
});

test("the line height is a whole number of pixels, 20px or 16px type on 22px lines on coarse pointers", () => {
  const css = SURFACE_CSS.replace(/\s+/g, " ");
  const heights = [...css.matchAll(/line-height: (\S+?);/g)].map((m) => m[1]);
  assert.deepEqual(heights, ["20px", "22px"]);
  assert.match(css, /@media \(pointer: coarse\) \{ \.code-metrics \{ font-size: 16px; line-height: 22px; \} \}/);
});

test("forced colours keep the textarea's own text and draw underlines only", () => {
  const forced = SURFACE_CSS.slice(SURFACE_CSS.indexOf("@media (forced-colors: active)"));
  assert.match(forced, /\.goat-code textarea \{[^}]*color: CanvasText/);
  assert.match(forced, /\.goat-overlay \{[^}]*color: transparent/);
  assert.match(forced, /\.problem-error, \.problem-note \{ text-decoration-color: CanvasText/);
});

test("text with no tokens is one plain run", () => {
  assert.deepEqual(overlaySegments("x = 1", [], []), [{ text: "x = 1" }]);
});

test("the overlay's lines join back into the text, each line keeping its break", () => {
  const text = "ab\n\ncd 😀\n";
  const lines = overlayLines(overlaySegments(text, [{ kind: "string", from: 1, to: 6 }], []));
  assert.deepEqual(
    lines.map((line) => line.map((segment) => segment.text).join("")),
    ["ab\n", "\n", "cd 😀\n", ""],
  );
  assert.ok(lines[1]![0]!.token === "string", "a token across lines colours each of them");
});

test("only the lines between the unchanged start and end are painted again", () => {
  assert.deepEqual(changedLines([], ["a"]), { from: 0, kept: 0 });
  assert.deepEqual(changedLines(["a", "b", "c"], ["a", "B", "c"]), { from: 1, kept: 1 });
  assert.deepEqual(changedLines(["a", "b"], ["a", "new", "b"]), { from: 1, kept: 1 });
  assert.deepEqual(changedLines(["a", "a"], ["a"]), { from: 1, kept: 0 });
  assert.deepEqual(changedLines(["a", "b"], ["a", "b"]), { from: 2, kept: 0 });
});

test("many tokens colour their own runs, in order", () => {
  const text = "1 2 3 4";
  const tokens: Token[] = [0, 2, 4, 6].map((from) => ({ kind: "number", from, to: from + 1 }));
  const numbers = overlaySegments(text, tokens, []).filter((segment) => segment.token === "number");
  assert.deepEqual(numbers.map((segment) => segment.text), ["1", "2", "3", "4"]);
});

test("a position is on the last line that starts at or before it", () => {
  const starts = lineStarts("ab\n\ncd");
  assert.deepEqual([0, 2, 3, 4, 6].map((position) => lineAt(starts, position)), [0, 0, 1, 2, 2]);
});

const program = (count: number) => Array.from({ length: count }, (_, i) => `x_${i} = ${i}`).join("\n");

test("the lines drawn are those that show and some either side, however long the program", () => {
  const short = linesToDraw(0, 320, 20, 500);
  assert.deepEqual(linesToDraw(0, 320, 20, 100_000), short);
  const middle = linesToDraw(20 * 5000, 320, 20, 10_000);
  assert.ok(middle.first < 5000 && middle.end > 5016 && middle.end - middle.first < 100, JSON.stringify(middle));
  assert.deepEqual(linesToDraw(1e9, 320, 20, 10).end, 10);
  assert.deepEqual(linesToDraw(0, 0, 20, 1), { first: 0, end: 1 });
});

test("a short scroll draws nothing new, and a long one does", () => {
  const drawn = linesToDraw(20 * 100, 320, 20, 1000);
  assert.equal(linesToDraw(20 * 110, 320, 20, 1000, drawn), drawn);
  assert.notEqual(linesToDraw(20 * 500, 320, 20, 1000, drawn), drawn);
  assert.equal(linesToDraw(0, 320, 20, 40, drawn).end <= 40, true, "a text that shrank");
  const short = linesToDraw(0, 320, 20, 1);
  assert.equal(linesToDraw(0, 320, 20, 2, short).end, 2, "a text that grew");
});

test("the drawn lines are the same runs as the whole text's, for those lines", () => {
  const text = 'a = 1\ns = "two\nlines" # c\n\nb = 2\n';
  const tokens: Token[] = [
    { kind: "number", from: 4, to: 5 },
    { kind: "string", from: 10, to: 21 },
    { kind: "comment", from: 22, to: 25 },
  ];
  const found: LintDiagnostic[] = [{ from: 12, to: 18, message: "m", severity: "error" }];
  const starts = lineStarts(text);
  const whole = overlayLines(overlaySegments(text, tokens, found));
  for (let first = 0; first < starts.length; first++) {
    for (let end = first + 1; end <= starts.length; end++) {
      assert.deepEqual(drawnLines(text, starts, { first, end }, tokens, found), whole.slice(first, end), `${first}..${end}`);
    }
  }
});

test("a keystroke in a long program rebuilds one line", () => {
  const before = program(10_000);
  const at = before.indexOf("x_5000 = ");
  const after = `${before.slice(0, at)}y${before.slice(at)}`;
  const keys = (text: string) => {
    const starts = lineStarts(text);
    const range = linesToDraw(20 * 4990, 320, 20, starts.length);
    return drawnLines(text, starts, range, [], []).map((line) => line.map((segment) => segment.text).join(""));
  };
  const [old, now] = [keys(before), keys(after)];
  assert.ok(now.length < 100, `${now.length} lines drawn`);
  const { from, kept } = changedLines(old, now);
  assert.equal(now.length - kept - from, 1);
});

test("a caret types a comment from just past its # to its end", () => {
  const tokens: Token[] = [{ kind: "comment", from: 4, to: 9 }];
  assert.deepEqual([3, 4, 5, 9, 10].map((at) => inComment(tokens, at)), [false, false, true, true, false]);
});
