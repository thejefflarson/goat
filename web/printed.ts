// What a window program prints: batched by the worker on its way to the page, and bounded in
// both places. Only what is kept for display is bounded; the program prints what it likes.

import type { Reloaded } from "./loop.ts";
import type { Moved } from "./output-box.ts";
import { Printer } from "./runtime.ts";

// As many as the Goat app keeps (hosts/apple/GoatKit's Engine.swift).
export const KEPT_LINES = 2000;
// A call that is still printing this long after lines were last sent doesn't wait for the frame.
export const LONG_CALL_MS = 100;

export interface Printed {
  lines: string[];
  // How many lines came before these and are no longer kept.
  dropped: number;
}

// The last KEPT_LINES lines pushed.
export class Tail {
  #lines: string[] = [];
  #dropped = 0;

  push(line: string): void {
    this.#lines.push(line);
    if (this.#lines.length >= 2 * KEPT_LINES) this.#trim();
  }

  drop(count: number): void {
    this.#dropped += count;
  }

  read(): Printed {
    this.#trim();
    return { lines: this.#lines, dropped: this.#dropped };
  }

  take(): Printed {
    const taken = this.read();
    this.#lines = [];
    this.#dropped = 0;
    return taken;
  }

  #trim(): void {
    const extra = this.#lines.length - KEPT_LINES;
    if (extra <= 0) return;
    this.#lines.splice(0, extra);
    this.#dropped += extra;
  }
}

// The worker's side. The first line of a frame is sent at once, so that it shows even if the
// program never returns from the call, and the rest go together when the frame ends.
export class Outbox {
  readonly printer = new Printer((line) => this.#add(line));
  #post: (printed: Printed) => void;
  #now: () => number;
  #tail = new Tail();
  #sentThisFrame = false;
  #sentAt = 0;
  #held = false;

  constructor(post: (printed: Printed) => void, now: () => number = () => performance.now()) {
    this.#post = post;
    this.#now = now;
  }

  #add(line: string): void {
    this.#tail.push(line);
    if (this.#held || (this.#sentThisFrame && this.#now() - this.#sentAt < LONG_CALL_MS)) return;
    this.#send();
    this.#sentThisFrame = true;
  }

  #send(): void {
    const printed = this.#tail.take();
    if (printed.lines.length === 0) return;
    this.#sentAt = this.#now();
    this.#post(printed);
  }

  // Ends a frame.
  flush(): void {
    this.#send();
    this.#sentThisFrame = false;
  }

  // Keeps lines back until `release`, so that they arrive after what is said in between.
  hold(): void {
    this.flush();
    this.#held = true;
  }

  release(): void {
    this.#held = false;
    this.flush();
  }

  // The program stopped short: a line it was still printing is a line.
  end(): void {
    this.printer.end();
    this.release();
  }

  // `raf`, ending a frame after each callback.
  framed(raf: (callback: (time: number) => void) => number): (callback: (time: number) => void) => number {
    return (callback) =>
      raf((time) => {
        callback(time);
        this.flush();
      });
  }
}

// The page's side: what the output area shows, redrawn at most once per frame of the page's.
export class PrintLog {
  #show: (text: string, moved?: Moved) => void;
  #frame: (draw: () => void) => void;
  #tail = new Tail();
  #stale = false;
  // How many lines had been dropped when the output was last drawn.
  #drawnDropped = 0;

  constructor(show: (text: string, moved?: Moved) => void, frame: (draw: () => void) => void) {
    this.#show = show;
    this.#frame = frame;
  }

  // A window program printed more.
  append({ lines, dropped }: Printed): void {
    this.#tail.drop(dropped);
    for (const line of lines) this.#tail.push(line);
    if (this.#stale) return;
    this.#stale = true;
    this.#frame(() => this.#draw());
  }

  // A run-once program's lines, all of them.
  replace(lines: string[]): void {
    this.#tail = new Tail();
    this.#stale = false;
    this.#drawnDropped = 0;
    this.#show(lines.join("\n"));
  }

  clear(): void {
    this.replace([]);
  }

  // A reload that started the program over starts its lines over too.
  reloaded(outcome: Reloaded["outcome"]): void {
    if (outcome === "reset") this.clear();
  }

  #draw(): void {
    if (!this.#stale) return;
    this.#stale = false;
    const { lines, dropped } = this.#tail.read();
    const notice = dropped === 1 ? "(1 older line not shown)" : `(${dropped} older lines not shown)`;
    // The notice is a line of its own above the lines it counts.
    const above = (count: number) => (count > 0 ? 1 : 0);
    const moved = { was: above(this.#drawnDropped) + dropped - this.#drawnDropped, is: above(dropped) };
    this.#drawnDropped = dropped;
    this.#show((dropped > 0 ? [notice, ...lines] : lines).join("\n"), moved);
  }
}
