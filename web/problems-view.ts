// Diagnostics in the editor: underlines (wavy for errors, dotted for notes, so
// the difference is a shape and not only a colour), a bold line number, the
// problems list, the bar for the problem at the caret, and F8 / Shift-F8.

import { type Extension, RangeSet, StateEffect, StateField } from "@codemirror/state";
import { Decoration, EditorView, GutterMarker, ViewPlugin, type ViewUpdate, keymap, lineNumberMarkers } from "@codemirror/view";
import type { LintDiagnostic } from "./lint.ts";
import { type Problem, type ProblemsUi, cleared, diagnosticAt, groupProblems, stepProblem, summary, whereIs } from "./problems.ts";

const CHECK_DELAY_MS = 200;
const ANNOUNCE_GAP_MS = 50;

export type { ProblemsUi };

const setDiagnostics = StateEffect.define<LintDiagnostic[]>();

const diagnosticsField = StateField.define<LintDiagnostic[]>({
  create: () => [],
  update(found, transaction) {
    for (const effect of transaction.effects) if (effect.is(setDiagnostics)) return effect.value;
    if (!transaction.docChanged) return found;
    const { changes } = transaction;
    return found.map((d) => {
      const from = changes.mapPos(d.from, 1);
      return { ...d, from, to: Math.max(from, changes.mapPos(d.to, -1)) };
    });
  },
  provide: (field) => [
    EditorView.decorations.from(field, (found) =>
      Decoration.set(
        found
          .filter(({ from, to }) => from < to)
          .map(({ from, to, severity }) =>
            Decoration.mark({ class: severity === "error" ? "cm-problem-error" : "cm-problem-note" }).range(from, to),
          ),
        true,
      ),
    ),
    lineNumberMarkers.compute([field], (state) => {
      const lines = new Set(
        state
          .field(field)
          .flatMap(({ from, severity, wholeProgram }) =>
            severity === "error" && !wholeProgram ? [state.doc.lineAt(from).from] : [],
          ),
      );
      return RangeSet.of([...lines].map((line) => problemLine.range(line)), true);
    }),
  ],
});

class ProblemLine extends GutterMarker {
  elementClass = "cm-problem-line";
}
const problemLine = new ProblemLine();

function problemsOf(view: EditorView): Problem[] {
  return groupProblems(view.state.field(diagnosticsField));
}

function goTo(view: EditorView, position: number) {
  view.dispatch({ selection: { anchor: position }, scrollIntoView: true });
  view.focus();
}

function entry(view: EditorView, diagnostic: LintDiagnostic): HTMLLIElement {
  const { from, message, wholeProgram } = diagnostic;
  const item = document.createElement("li");
  const where = document.createElement(wholeProgram ? "span" : "button");
  where.textContent = whereIs(view.state.doc.toString(), diagnostic);
  if (!wholeProgram) {
    where.setAttribute("type", "button");
    where.addEventListener("click", () => goTo(view, from));
  }
  const text = document.createElement("span");
  text.textContent = `${wholeProgram ? ":" : ""} ${message}`;
  item.append(where, text);
  return item;
}

function renderList(view: EditorView, list: HTMLElement) {
  list.replaceChildren(
    ...problemsOf(view).map(({ error, notes }) => {
      const item = entry(view, error);
      if (notes.length > 0) {
        const nested = document.createElement("ul");
        nested.append(...notes.map((note) => entry(view, note)));
        item.append(nested);
      }
      return item;
    }),
  );
}

function renderBar(view: EditorView, bar: HTMLElement) {
  const found = diagnosticAt(problemsOf(view), view.state.selection.main.head);
  bar.textContent = found ? `${whereIs(view.state.doc.toString(), found)}: ${found.message}` : "";
}

// Runs `check` on the text 200 ms after it stops changing and shows what it finds.
export function diagnosing(check: (text: string) => Promise<LintDiagnostic[]>, ui?: ProblemsUi): Extension {
  const announce = (message: string) => {
    if (!ui) return;
    ui.announce.textContent = "";
    setTimeout(() => (ui.announce.textContent = message), ANNOUNCE_GAP_MS);
  };
  const step = (forward: boolean) => (view: EditorView) => {
    const found = stepProblem(problemsOf(view), view.state.selection.main.head, forward);
    if (!found) return false;
    goTo(view, found.problem.error.from);
    if (found.wrapped) announce(found.wrapped);
    return true;
  };
  const plugin = ViewPlugin.fromClass(
    class {
      #timer: ReturnType<typeof setTimeout> | undefined;
      #count = 0;
      #said = "";
      view: EditorView;
      constructor(view: EditorView) {
        this.view = view;
        this.#schedule(0);
      }
      update(update: ViewUpdate) {
        if (update.docChanged) this.#schedule(CHECK_DELAY_MS);
        const fresh = update.transactions.some((t) => t.effects.some((e) => e.is(setDiagnostics)));
        if (!ui) return;
        if (fresh) this.#renderProblems(ui);
        if (fresh || update.docChanged || update.selectionSet) renderBar(update.view, ui.bar);
      }
      destroy() {
        clearTimeout(this.#timer);
      }
      #schedule(delay: number) {
        clearTimeout(this.#timer);
        this.#timer = setTimeout(async () => {
          const text = this.view.state.doc.toString();
          const found = await check(text);
          if (this.view.state.doc.toString() === text) this.view.dispatch({ effects: setDiagnostics.of(found) });
        }, delay);
      }
      // The summary is written only when it changes, so the live region stays
      // quiet while a kid types and the checker keeps finding the same thing.
      #renderProblems({ list, summary: region }: ProblemsUi) {
        renderList(this.view, list);
        const problems = problemsOf(this.view);
        const said = summary(problems);
        if (said !== this.#said) {
          region.textContent = said;
          const message = cleared(this.#count, problems.length);
          if (message) announce(message);
        }
        this.#said = said;
        this.#count = problems.length;
      }
    },
  );
  return [
    diagnosticsField,
    plugin,
    keymap.of([
      { key: "F8", run: step(true), preventDefault: true },
      { key: "Shift-F8", run: step(false), preventDefault: true },
    ]),
  ];
}
