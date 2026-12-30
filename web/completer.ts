// Suggestions are asked of a worker, because answering parses and checks the whole program.

import { type Completer, type Completions, type Host, createCompleter } from "./compile.ts";

export interface Question {
  source: string;
  caret: number;
  host: Host;
}

export type ToCompleter = { compiler: WebAssembly.Module } | Question;

export interface CompleterPort {
  postMessage(message: ToCompleter): void;
  onmessage: ((event: { data: Completions | null }) => void) | null;
  onerror: ((event: unknown) => void) | null;
  terminate(): void;
}

// The worker's side: the compiler first, then one answer for each question.
export function answering(post: (found: Completions | null) => void): (message: ToCompleter) => void {
  let complete: Completer | undefined;
  let host: Host = "turtle";
  return (message) => {
    if ("compiler" in message) {
      complete = createCompleter(message.compiler, () => host);
    } else {
      host = message.host;
      post(complete?.(message.source, message.caret) ?? null);
    }
  };
}

// A browser that will not start a worker answers on the page instead.
function onPage(): CompleterPort {
  const port: CompleterPort = { onmessage: null, onerror: null, terminate: () => {}, postMessage: (message) => answer(message) };
  const answer = answering((found) => port.onmessage?.({ data: found }));
  return port;
}

interface Wanted {
  question: Question;
  answer: (found: Completions | null) => void;
}

// The page's side. One question is with the worker at a time and only the latest waits
// behind it, so that typing faster than the worker answers leaves no backlog. An answer is
// passed on only while `current` still is what was asked about.
export class AsyncCompleter {
  #compiler: WebAssembly.Module;
  #spawn: () => CompleterPort;
  #current: () => Question | null;
  #port: CompleterPort | undefined;
  #sent: Wanted | undefined;
  #next: Wanted | undefined;

  constructor(compiler: WebAssembly.Module, spawn: () => CompleterPort, current: () => Question | null) {
    this.#compiler = compiler;
    this.#spawn = spawn;
    this.#current = current;
    this.#port = this.#start();
  }

  ask(question: Question, answer: Wanted["answer"]): void {
    if (this.#sent) this.#next = { question, answer };
    else this.#send({ question, answer });
  }

  #start(): CompleterPort {
    let port: CompleterPort;
    try {
      port = this.#spawn();
    } catch {
      port = onPage();
    }
    port.onmessage = ({ data }) => this.#answered(data);
    // A worker that cannot go on is replaced at the next question.
    port.onerror = () => {
      port.terminate();
      this.#port = undefined;
      this.#answered(null);
    };
    port.postMessage({ compiler: this.#compiler });
    return port;
  }

  #send(wanted: Wanted): void {
    this.#sent = wanted;
    this.#port ??= this.#start();
    this.#port.postMessage(wanted.question);
  }

  #answered(found: Completions | null): void {
    const sent = this.#sent;
    const next = this.#next;
    this.#sent = this.#next = undefined;
    if (next) this.#send(next);
    else if (sent && same(sent.question, this.#current())) sent.answer(found);
  }
}

function same(asked: Question, now: Question | null): boolean {
  return now !== null && now.caret === asked.caret && now.host === asked.host && now.source === asked.source;
}
