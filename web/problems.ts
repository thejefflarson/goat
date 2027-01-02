import type { LintDiagnostic } from "./lint.ts";

// The page's elements the editor fills in. `summary` and `announce` are polite
// live regions; nothing else on the page speaks.
export interface ProblemsUi {
  summary: HTMLElement;
  announce: HTMLElement;
  list: HTMLElement;
  bar: HTMLElement;
}

// An error with the notes that point at its other places.
export interface Problem {
  error: LintDiagnostic;
  notes: LintDiagnostic[];
}

// `lintDiagnostics` lists each error followed by its notes; problems come back
// in document order.
export function groupProblems(found: LintDiagnostic[]): Problem[] {
  const problems: Problem[] = [];
  for (const diagnostic of found) {
    if (diagnostic.severity === "error") problems.push({ error: diagnostic, notes: [] });
    else problems.at(-1)?.notes.push(diagnostic);
  }
  return problems.sort((a, b) => a.error.from - b.error.from);
}

export function place(text: string, position: number): string {
  const before = text.slice(0, position);
  const line = before.split("\n").length;
  const column = position - (before.lastIndexOf("\n") + 1) + 1;
  return `Line ${line}, column ${column}`;
}

export function whereIs(text: string, { from, wholeProgram }: LintDiagnostic): string {
  return wholeProgram ? "Whole program" : place(text, from);
}

export function summary(problems: Problem[]): string {
  const count = problems.length;
  if (count === 0) return "";
  if (count > 1) return `${count} problems. F8 goes to the next one.`;
  return problems[0]!.error.wholeProgram ? "1 problem." : "1 problem. F8 goes to it.";
}

// What to say when the count falls to zero; the section hides then, so its own
// summary cannot be heard.
export function cleared(before: number, after: number): string | null {
  return before > 0 && after === 0 ? "No problems now" : null;
}

// The diagnostic whose underline holds the caret, error or note. A problem with
// the whole program holds it wherever it is.
export function diagnosticAt(problems: Problem[], caret: number): LintDiagnostic | undefined {
  return problems
    .flatMap(({ error, notes }) => [error, ...notes])
    .find(({ from, to, wholeProgram }) => wholeProgram || (from <= caret && caret <= to));
}

export interface Step {
  problem: Problem;
  // What to say when the move wrapped around the ends, else nothing.
  wrapped: string | null;
}

// The problem after (or, with `forward` false, before) the caret, wrapping.
export function stepProblem(all: Problem[], caret: number, forward: boolean): Step | null {
  const problems = all.filter(({ error }) => !error.wholeProgram);
  const first = problems[0];
  const last = problems.at(-1);
  if (!first || !last) return null;
  if (forward) {
    const next = problems.find(({ error }) => error.from > caret);
    return next ? { problem: next, wrapped: null } : { problem: first, wrapped: "Back to the first problem" };
  }
  const before = problems.filter(({ error }) => error.from < caret).at(-1);
  return before ? { problem: before, wrapped: null } : { problem: last, wrapped: "Back to the last problem" };
}
