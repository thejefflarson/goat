// The playground's code editor: CodeMirror 6 with goat's own lexer driving the
// colors and goat's own checker driving the underlines. Bundled for the
// browser by build-editor.ts; the pieces worth testing live in lint.ts and
// compile.ts, and the decorations in `tokenDecorations`.

import { defaultKeymap, history, historyKeymap } from "@codemirror/commands";
import { Compartment, RangeSetBuilder, StateEffect, type Extension, type TransactionSpec } from "@codemirror/state";
import {
  Decoration,
  type DecorationSet,
  EditorView,
  ViewPlugin,
  type ViewUpdate,
  drawSelection,
  keymap,
  lineNumbers,
} from "@codemirror/view";
import { autocompletion } from "@codemirror/autocomplete";
import { check, createCompleter, createTokenizer, type Host, type Token } from "./compile.ts";
import { goatCompletions } from "./completion.ts";
import type { Formatter, TextEdit } from "./formatter.ts";
import type { TokenSource } from "./highlighter.ts";
import { lintDiagnostics } from "./lint.ts";
import { type ProblemsUi, diagnosing } from "./problems-view.ts";

export function tokenDecorations(tokens: Token[]): DecorationSet {
  const builder = new RangeSetBuilder<Decoration>();
  for (const { kind, from, to } of tokens) builder.add(from, to, Decoration.mark({ class: `tok-${kind}` }));
  return builder.finish();
}

function highlighting(tokenize: (source: string) => Token[]): Extension {
  return ViewPlugin.fromClass(
    class {
      decorations: DecorationSet;
      constructor(view: EditorView) {
        this.decorations = tokenDecorations(tokenize(view.state.doc.toString()));
      }
      update(update: ViewUpdate) {
        if (update.docChanged) this.decorations = tokenDecorations(tokenize(update.state.doc.toString()));
      }
    },
    { decorations: (plugin) => plugin.decorations },
  );
}

const setTokens = StateEffect.define<DecorationSet>();

// Decorations from a `TokenSource` that may answer later (the goat highlighter,
// in a worker). Until it does, the old decorations ride along with the edit.
function sourcedHighlighting(source: TokenSource): Extension {
  return ViewPlugin.fromClass(
    class {
      decorations: DecorationSet = Decoration.none;
      #unsubscribe: () => void;
      constructor(view: EditorView) {
        this.#unsubscribe = source.onTokens((tokens) =>
          view.dispatch({ effects: setTokens.of(tokenDecorations(tokens)) }),
        );
        this.#adopt(source.request(view.state.doc.toString()));
      }
      update(update: ViewUpdate) {
        if (update.docChanged) {
          this.decorations = this.decorations.map(update.changes);
          this.#adopt(source.request(update.state.doc.toString()));
        }
        for (const transaction of update.transactions) {
          for (const effect of transaction.effects) if (effect.is(setTokens)) this.decorations = effect.value;
        }
      }
      destroy() {
        this.#unsubscribe();
      }
      #adopt(tokens: Token[] | null) {
        if (tokens) this.decorations = tokenDecorations(tokens);
      }
    },
    { decorations: (plugin) => plugin.decorations },
  );
}

// The formatter's edits as one transaction, so one undo takes the whole
// formatting back and the cursor rides along with the text it was in.
export function formatTransaction(edits: TextEdit[]): TransactionSpec {
  return { changes: edits, userEvent: "input.format" };
}

// Formats the document, unless there is nothing to change or the text moved on
// while the formatter was working. True if it changed the text.
export async function formatDocument(view: EditorView, formatter: Formatter): Promise<boolean> {
  const text = view.state.doc.toString();
  let edits: TextEdit[];
  try {
    edits = await formatter.format(text);
  } catch {
    return false;
  }
  if (edits.length === 0 || view.state.doc.toString() !== text) return false;
  view.dispatch(formatTransaction(edits));
  return true;
}

function formatting(formatter: Formatter): Extension {
  return keymap.of([
    {
      key: "Shift-Alt-f",
      preventDefault: true,
      run: (view) => {
        void formatDocument(view, formatter);
        return true;
      },
    },
  ]);
}

function liveChecking(compiler: WebAssembly.Module, host: () => Host, ui?: ProblemsUi): Extension {
  const source = async (text: string) => {
    try {
      return lintDiagnostics(await check(compiler, text, host()), text.length);
    } catch {
      return [];
    }
  };
  return diagnosing(source, ui);
}

function completing(compiler: WebAssembly.Module, host: () => Host): Extension {
  return autocompletion({ override: [goatCompletions(createCompleter(compiler, host))] });
}

function withCompiler(compiler: WebAssembly.Module, host: () => Host, tokens?: TokenSource, ui?: ProblemsUi): Extension[] {
  const colors = tokens ? sourcedHighlighting(tokens) : highlighting(createTokenizer(compiler, host));
  return [colors, liveChecking(compiler, host, ui), completing(compiler, host)];
}

// Colors come from the page's custom properties, so light and dark follow the
// page; the token colors fall back to values readable on a white panel.
const theme = EditorView.theme({
  "&": {
    height: "100%",
    color: "var(--fg)",
    backgroundColor: "var(--panel)",
    border: "1px solid var(--line)",
    borderRadius: "6px",
    fontSize: "14px",
  },
  "&.cm-focused": { outline: "2px solid var(--accent)" },
  ".cm-scroller": { fontFamily: "ui-monospace, Menlo, Consolas, monospace", lineHeight: "1.4" },
  ".cm-content": { caretColor: "var(--fg)" },
  ".cm-cursor": { borderLeftColor: "var(--fg)" },
  ".cm-gutters": { backgroundColor: "var(--panel)", color: "var(--tok-comment, #505058)", border: "none" },
  "&.cm-focused .cm-selectionBackground, .cm-selectionBackground": { backgroundColor: "var(--selection, #c9c9ce)" },
  ".cm-problem-error": { textDecoration: "underline wavy var(--error)", textUnderlineOffset: "3px" },
  ".cm-problem-note": { textDecoration: "underline dotted var(--fg)", textUnderlineOffset: "3px" },
  ".cm-gutterElement.cm-problem-line": { fontWeight: "bold", color: "var(--error)" },
  ".tok-keyword": { color: "var(--tok-keyword, #4a2fb8)" },
  ".tok-literal": { color: "var(--tok-literal, #095a80)" },
  ".tok-number": { color: "var(--tok-number, #095a80)" },
  ".tok-string": { color: "var(--tok-string, #14602b)" },
  ".tok-comment": { color: "var(--tok-comment, #505058)" },
  ".tok-tag": { color: "var(--tok-tag, #80400a)" },
});

export interface GoatEditor {
  text(): string;
  setText(text: string): void;
  onChange(listener: () => void): void;
  // Lays the text out in the house style, as one undoable change. False if
  // there was nothing to change or no formatter could answer.
  format(): Promise<boolean>;
}

// Without a `compiler` the editor still edits; it just neither colors, checks nor completes.
// `host` names the vocabulary the buffer is colored, checked and completed against, asked each time.
// `tokens` replaces the built-in tokenizer as the source of the colors.
// `formatter` answers the Format command and its shortcut, Shift-Alt-F.
// `problems` names the page's elements for the problems list; the editor's
// `aria-describedby` points at its bar.
export function mountEditor(
  parent: HTMLElement,
  doc: string,
  compiler?: WebAssembly.Module,
  host: () => Host = () => "turtle",
  tokens?: TokenSource,
  formatter?: Formatter,
  problems?: ProblemsUi,
): GoatEditor {
  const scheme = matchMedia("(prefers-color-scheme: dark)");
  const darkness = new Compartment();
  const listeners: Array<() => void> = [];
  const view = new EditorView({
    parent,
    doc,
    extensions: [
      lineNumbers(),
      history(),
      drawSelection(),
      keymap.of([...defaultKeymap, ...historyKeymap]),
      theme,
      EditorView.updateListener.of((update) => {
        if (update.docChanged) listeners.forEach((listener) => listener());
      }),
      darkness.of(EditorView.darkTheme.of(scheme.matches)),
      // goat strings use straight quotes; stop mobile keyboards from curling them.
      EditorView.contentAttributes.of({
        "aria-label": "goat code",
        spellcheck: "false",
        autocorrect: "off",
        autocapitalize: "off",
        ...(problems?.bar.id ? { "aria-describedby": problems.bar.id } : {}),
      }),
      ...(formatter ? [formatting(formatter)] : []),
      ...(compiler ? withCompiler(compiler, host, tokens, problems) : []),
    ],
  });
  scheme.addEventListener("change", () =>
    view.dispatch({ effects: darkness.reconfigure(EditorView.darkTheme.of(scheme.matches)) }),
  );
  return {
    text: () => view.state.doc.toString(),
    onChange: (listener) => void listeners.push(listener),
    setText: (text) => view.dispatch({ changes: { from: 0, to: view.state.doc.length, insert: text } }),
    format: () => (formatter ? formatDocument(view, formatter) : Promise.resolve(false)),
  };
}
