// The DOM for what the checker finds: the problems list, its summary, the bar for the
// problem at the caret, and the polite announcements. The words and the order come from
// problems.ts.

import type { LintDiagnostic } from "./lint.ts";
import { type ProblemsUi, cleared, diagnosticAt, groupProblems, summary, whereIs } from "./problems.ts";

const ANNOUNCE_GAP_MS = 50;

// A live region speaks only what changes, so it is emptied first and filled a moment later.
export function speakIn(region: HTMLElement, message: string): void {
  region.textContent = "";
  setTimeout(() => (region.textContent = message), ANNOUNCE_GAP_MS);
}

export class ProblemsView {
  #ui: ProblemsUi;
  #goTo: (position: number) => void;
  #count = 0;
  #said = "";

  constructor(ui: ProblemsUi, goTo: (position: number) => void) {
    this.#ui = ui;
    this.#goTo = goTo;
  }

  // The summary is written only when it changes, so the live region stays quiet
  // while a kid types and the checker keeps finding the same thing.
  render(text: string, found: LintDiagnostic[]): void {
    const problems = groupProblems(found);
    this.#ui.list.replaceChildren(
      ...problems.map(({ error, notes }) => {
        const item = this.#entry(text, error);
        if (notes.length > 0) {
          const nested = document.createElement("ul");
          nested.append(...notes.map((note) => this.#entry(text, note)));
          item.append(nested);
        }
        return item;
      }),
    );
    const said = summary(problems);
    if (said !== this.#said) {
      this.#ui.summary.textContent = said;
      const message = cleared(this.#count, problems.length);
      if (message) this.announce(message);
    }
    this.#said = said;
    this.#count = problems.length;
  }

  renderBar(text: string, found: LintDiagnostic[], caret: number): void {
    const at = diagnosticAt(groupProblems(found), caret);
    this.#ui.bar.textContent = at ? `${whereIs(text, at)}: ${at.message}` : "";
  }

  announce(message: string): void {
    speakIn(this.#ui.announce, message);
  }

  #entry(text: string, diagnostic: LintDiagnostic): HTMLLIElement {
    const { from, message, wholeProgram } = diagnostic;
    const item = document.createElement("li");
    const where = document.createElement(wholeProgram ? "span" : "button");
    where.textContent = whereIs(text, diagnostic);
    if (!wholeProgram) {
      where.setAttribute("type", "button");
      where.addEventListener("click", () => this.#goTo(from));
    }
    const words = document.createElement("span");
    words.textContent = `${wholeProgram ? ":" : ""} ${message}`;
    item.append(where, words);
    return item;
  }
}
