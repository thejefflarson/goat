// Drives goat_web.wasm; the record layout is documented in src/lib.rs.
import { utf16Offsets } from "./offsets.ts";

const OK = 0;
const DIAGNOSTIC_HEADER = 12;
const TOKEN_SIZE = 9;

// The codes `src/lib.rs` takes for a host's vocabulary and a compile target.
const HOST_TURTLE = 0;
const HOST_CANVAS = 1;
const HOST_EDITOR = 2;
const HOST_THEME = 3;
const HOST_DOCUMENT = 4;
const TARGET_PLAIN = 0;
const TARGET_LIVE = 1;
const TARGET_THREADS = 2;
const TARGET_PAGE = 3;

// The vocabulary a program is written against: the turtle's, the canvas host's
// (`Frame`, `MousePress`, `Dot`, ...), or the theme's (`Swatch`), which
// `editor/theme.goat` is written in. The theme compiles and checks against its
// own vocabulary, never live; its text is lexed and completed as the turtle's.
export type Host = "turtle" | "canvas" | "theme";

const CHECKED: Record<Host, number> = { turtle: HOST_TURTLE, canvas: HOST_CANVAS, theme: HOST_THEME };
const LEXED: Record<Host, number> = { turtle: HOST_TURTLE, canvas: HOST_CANVAS, theme: HOST_TURTLE };

export interface CompilerExports {
  memory: WebAssembly.Memory;
  gw_alloc(len: number): number;
  gw_free(ptr: number, len: number): void;
  gw_free_result(rec: number): void;
  gw_compile(host: number, target: number, ptr: number, len: number): number;
  gw_check(host: number, ptr: number, len: number): number;
  gw_tokenize(host: number, ptr: number, len: number): number;
  gw_host_tags(host: number): number;
  gw_complete(host: number, ptr: number, len: number, cursor: number): number;
  gw_reload_says(ptr: number, len: number): number;
  gw_task_policy(): number;
  gw_clamp_step(elapsedMs: number): number;
}

export type CompileResult =
  | { ok: true; module: Uint8Array<ArrayBuffer> }
  | { ok: false; diagnostics: string };

// A problem the checker found, positioned in UTF-16 code units of the source.
export interface Diagnostic {
  from: number;
  to: number;
  message: string;
  // Other places that explain the problem, each saying what it shows there.
  labels?: DiagnosticLabel[];
  // The problem has no place in the source, and `from` and `to` are both 0.
  wholeProgram?: true;
}

export interface DiagnosticLabel {
  from: number;
  to: number;
  message: string;
}

export type TokenKind = "comment" | "keyword" | "literal" | "number" | "string" | "tag" | "operator";

export const TOKEN_KINDS: readonly TokenKind[] = ["comment", "keyword", "literal", "number", "string", "tag", "operator"];

export interface Token {
  kind: TokenKind;
  from: number;
  to: number;
}

export async function loadCompiler(url: string | URL): Promise<WebAssembly.Module> {
  const response = await fetch(url);
  if (!response.ok) throw new Error(`could not load compiler: HTTP ${response.status}`);
  return WebAssembly.compile(await response.arrayBuffer());
}

// Calls `entry` with the source's address and length, which it reads before it
// returns its record.
export function invoke(
  instance: WebAssembly.Instance,
  entry: (exports: CompilerExports, ptr: number, len: number) => number,
  source: string,
): { ok: boolean; payload: Uint8Array } {
  const exports = instance.exports as unknown as CompilerExports;
  const { memory, gw_alloc, gw_free } = exports;
  const text = new TextEncoder().encode(source);
  const src = gw_alloc(text.length);
  new Uint8Array(memory.buffer, src, text.length).set(text);
  const rec = entry(exports, src, text.length);
  gw_free(src, text.length);
  return takeRecord(exports, rec);
}

export function takeRecord(exports: CompilerExports, rec: number): { ok: boolean; payload: Uint8Array } {
  const { memory, gw_free_result } = exports;
  const view = new DataView(memory.buffer);
  const tag = view.getUint8(rec);
  const payload = new Uint8Array(memory.buffer, rec + 5, view.getUint32(rec + 1, true)).slice();
  gw_free_result(rec);
  return { ok: tag === OK, payload };
}

export const TOO_LARGE =
  "This program is too big or too deeply nested for the browser to compile. The page is fine. " +
  "Try making the program smaller, or putting fewer things inside each other. " +
  "If it is already short, you may have found a bug in goat.";

// What Chrome, Safari and Firefox say when the compiler runs out of stack: first the engine's
// own, then the module's, which traps as an out-of-bounds access. A compiler bug can trap the
// same way, which is why `TOO_LARGE` allows for one.
const ENGINE_STACK = /Maximum call stack size exceeded|too much recursion/;
const MODULE_STACK = /memory access out of bounds|index out of bounds|Out of bounds memory access/;

function ranOutOfStack(error: unknown): boolean {
  if (!(error instanceof Error)) return false;
  if (error instanceof WebAssembly.RuntimeError) return MODULE_STACK.test(error.message);
  return (error.name === "RangeError" || error.name === "InternalError") && ENGINE_STACK.test(error.message);
}

// Runs a call into the compiler, answering `tooLarge` if the program is more than it has stack
// for. The engine's own words go to the console, for a bug report.
export function orTooLarge<T>(call: () => T, tooLarge: T): T {
  try {
    return call();
  } catch (error) {
    if (!ranOutOfStack(error)) throw error;
    console.warn(TOO_LARGE, error);
    return tooLarge;
  }
}

export async function compileFor(
  compiler: WebAssembly.Module,
  source: string,
  host: number,
  target: number,
): Promise<CompileResult> {
  const instance = await WebAssembly.instantiate(compiler, {});
  return orTooLarge<CompileResult>(
    () => {
      const { ok, payload } = invoke(instance, (exports, ptr, len) => exports.gw_compile(host, target, ptr, len), source);
      return ok
        ? { ok, module: payload as Uint8Array<ArrayBuffer> }
        : { ok, diagnostics: new TextDecoder().decode(payload) };
    },
    { ok: false, diagnostics: TOO_LARGE },
  );
}

// How a run-once program's tasks run (ADR 0048). `threads` is for a page that is cross-origin
// isolated: each task gets a worker over one shared memory. `page` is for one that is not (an
// embed): each task runs to the end at `spawn`, and one that would wait stops the program with
// "tasks can't wait for messages here". An interactive program compiles the same either way.
export type Tasking = "plain" | "threads" | "page";

const TASKING: Record<Tasking, number> = { plain: TARGET_PLAIN, threads: TARGET_THREADS, page: TARGET_PAGE };

export const compile = (
  compiler: WebAssembly.Module,
  source: string,
  host: Host = "turtle",
  live = false,
  tasks: Tasking = "plain",
): Promise<CompileResult> =>
  compileFor(
    compiler,
    source,
    CHECKED[host],
    live && host !== "theme" ? TARGET_LIVE : TASKING[tasks],
  );

// Like `compile`, but an interactive program comes out as a module that imports
// its heap, so `Loop.reload` can swap it in over a running one.
export const compileLive = (compiler: WebAssembly.Module, source: string, host: Host = "turtle"): Promise<CompileResult> =>
  compile(compiler, source, host, true);

// The problems `compile` would fail with, as the checker's own spans and messages.
export async function check(compiler: WebAssembly.Module, source: string, host: Host = "turtle"): Promise<Diagnostic[]> {
  const instance = await WebAssembly.instantiate(compiler, {});
  return orTooLarge<Diagnostic[]>(
    () => {
      const { ok, payload } = invoke(instance, (exports, ptr, len) => exports.gw_check(CHECKED[host], ptr, len), source);
      return ok ? [] : decodeDiagnostics(payload, source);
    },
    [{ from: 0, to: 0, message: TOO_LARGE, wholeProgram: true }],
  );
}

// A program over the editor vocabulary (`Edited`, `HostTags`, `Span`), like
// `editor/highlight.goat`, as a module that draws style spans.
export const compileEditor = (compiler: WebAssembly.Module, source: string): Promise<CompileResult> =>
  compileFor(compiler, source, HOST_EDITOR, TARGET_PLAIN);

// A program over the theme vocabulary (`Swatch`), like `editor/theme.goat`, as
// a module that draws one swatch per style role.
export const compileTheme = (compiler: WebAssembly.Module, source: string): Promise<CompileResult> =>
  compileFor(compiler, source, HOST_THEME, TARGET_PLAIN);

// The names `host` declares as tags, space separated: what a highlighter must
// be told, since the text of a program does not declare them.
export function hostTags(compiler: WebAssembly.Module, host: Host): string {
  if (host === "theme") return "";
  const instance = new WebAssembly.Instance(compiler, {});
  const exports = instance.exports as unknown as CompilerExports;
  const { ok, payload } = takeRecord(exports, exports.gw_host_tags(CHECKED[host]));
  if (!ok) throw new Error("could not read the host's tags");
  return new TextDecoder().decode(payload);
}

// A program over the document vocabulary (`Loaded`, `Changed`, `Doc`), like
// `editor/document.goat`, as a module that owns the editor's text.
export const compileDocument = (compiler: WebAssembly.Module, source: string): Promise<CompileResult> =>
  compileFor(compiler, source, HOST_DOCUMENT, TARGET_PLAIN);

export function decodeDiagnostics(payload: Uint8Array, source: string): Diagnostic[] {
  const view = new DataView(payload.buffer, payload.byteOffset, payload.byteLength);
  const index = utf16Offsets(source);
  const found: Diagnostic[] = [];
  let at = 0;
  const located = (): DiagnosticLabel => {
    const length = view.getUint32(at + 8, true);
    const start = at + DIAGNOSTIC_HEADER;
    const message = new TextDecoder().decode(payload.subarray(start, start + length));
    const place = { from: index(view.getUint32(at, true)), to: index(view.getUint32(at + 4, true)), message };
    at = start + length;
    return place;
  };
  const fits = (bytes: number) => at + bytes <= payload.length;
  while (fits(DIAGNOSTIC_HEADER)) {
    const diagnostic: Diagnostic = located();
    // A count or a label past the end of the payload is dropped, not read, so
    // a malformed payload cannot throw or allocate by the count it claims.
    const count = fits(4) ? view.getUint32(at, true) : 0;
    at += 4;
    const labels: DiagnosticLabel[] = [];
    while (labels.length < count && fits(DIAGNOSTIC_HEADER)) labels.push(located());
    found.push(labels.length > 0 ? { ...diagnostic, labels } : diagnostic);
  }
  return found;
}

// A tokenizer that keeps one compiler instance alive: it runs on every
// keystroke, so it must not pay for instantiation. It colors against the
// vocabulary `host` names at each call. It never traps on any input; if one
// ever did, the next call starts from a fresh instance.
export function createTokenizer(compiler: WebAssembly.Module, host: () => Host = () => "turtle"): (source: string) => Token[] {
  let instance: WebAssembly.Instance | undefined;
  return (source) => {
    try {
      instance ??= new WebAssembly.Instance(compiler, {});
      const code = LEXED[host()];
      const { ok, payload } = invoke(instance, (exports, ptr, len) => exports.gw_tokenize(code, ptr, len), source);
      return ok ? decodeTokens(payload, source) : [];
    } catch {
      instance = undefined;
      return [];
    }
  };
}

export function decodeTokens(payload: Uint8Array, source: string): Token[] {
  const view = new DataView(payload.buffer, payload.byteOffset, payload.byteLength);
  const index = utf16Offsets(source);
  const tokens: Token[] = [];
  for (let at = 0; at + TOKEN_SIZE <= payload.length; at += TOKEN_SIZE) {
    const kind = TOKEN_KINDS[payload[at]];
    if (kind) tokens.push({ kind, from: index(view.getUint32(at + 1, true)), to: index(view.getUint32(at + 5, true)) });
  }
  return tokens;
}

export type OptionKind = "variable" | "function" | "keyword" | "tag" | "field";

const OPTION_KINDS: readonly OptionKind[] = ["variable", "function", "keyword", "tag", "field"];

// One thing the editor can offer. `detail` is a signature or a type, or empty.
export interface CompletionOption {
  kind: OptionKind;
  label: string;
  detail: string;
}

// What can be typed at the cursor, best first; `from` is where the word being
// typed starts, in UTF-16 code units of the source.
export interface Completions {
  from: number;
  options: CompletionOption[];
}

export type Completer = (source: string, cursor: number) => Completions | null;

// A completer that keeps one compiler instance alive, as `createTokenizer`
// does. It asks the checker, so it works on source that does not parse; it
// returns null where nothing completes.
export function createCompleter(compiler: WebAssembly.Module, host: () => Host = () => "turtle"): Completer {
  let instance: WebAssembly.Instance | undefined;
  return (source, cursor) => {
    try {
      instance ??= new WebAssembly.Instance(compiler, {});
      const exports = instance.exports as unknown as CompilerExports;
      const { memory, gw_alloc, gw_free } = exports;
      const encoder = new TextEncoder();
      const text = encoder.encode(source);
      const at = encoder.encode(source.slice(0, cursor)).length;
      const src = gw_alloc(text.length);
      new Uint8Array(memory.buffer, src, text.length).set(text);
      const record = exports.gw_complete(LEXED[host()], src, text.length, at);
      gw_free(src, text.length);
      const { ok, payload } = takeRecord(exports, record);
      return ok ? decodeCompletions(payload, source) : null;
    } catch {
      instance = undefined;
      return null;
    }
  };
}

export function decodeCompletions(payload: Uint8Array, source: string): Completions | null {
  if (payload.length === 0) return null;
  const view = new DataView(payload.buffer, payload.byteOffset, payload.byteLength);
  const decoder = new TextDecoder();
  let at = 4;
  const text = () => {
    const length = view.getUint32(at, true);
    const value = decoder.decode(payload.subarray(at + 4, at + 4 + length));
    at += 4 + length;
    return value;
  };
  const options: CompletionOption[] = [];
  while (at < payload.length) {
    const kind = OPTION_KINDS[payload[at++]];
    const label = text();
    const detail = text();
    if (kind) options.push({ kind, label, detail });
  }
  return { from: utf16Offsets(source)(view.getUint32(0, true)), options };
}
