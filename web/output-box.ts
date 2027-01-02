// The page's output box: it stays on the newest line until the reader scrolls up, and holds
// what they are reading in place while older lines are trimmed above it.

export interface View {
  scrollTop: number;
  readonly scrollHeight: number;
  readonly clientHeight: number;
  write(text: string): void;
  // How far down the text line `line` starts, in pixels; undefined past the last line.
  lineTop(line: number): number | undefined;
}

// The line numbered `was` before a write is numbered `is` after it.
export interface Moved {
  was: number;
  is: number;
}

export class OutputBox {
  #view: View;
  // Where the box was last put on the newest line: still there, or below, is still following,
  // however the box has been resized since.
  #pinned = 0;
  // The browser rounds a position it is given. Until the reader moves from `read`, the next
  // shift starts from the `asked` one, or the lines creep a little with every trim.
  #held = { asked: 0, read: -1 };

  constructor(view: View) {
    this.#view = view;
  }

  // Without `moved` the text is all there is to show, and is read from the top.
  show(text: string, moved?: Moved): void {
    const view = this.#view;
    if (!moved) {
      view.write(text);
      view.scrollTop = 0;
      this.#pinned = 0;
    } else if (this.#following()) {
      view.write(text);
      this.#scrollTo(view.scrollHeight - view.clientHeight);
      this.#pinned = view.scrollTop;
    } else {
      this.#pinned = Infinity;
      this.#hold(text, moved);
    }
  }

  #following(): boolean {
    const { scrollTop, scrollHeight, clientHeight } = this.#view;
    return scrollTop >= this.#pinned - 1 || scrollHeight - clientHeight - scrollTop <= 1;
  }

  // Setting the position cuts short a reader's smooth scroll, even to where it already is.
  #scrollTo(top: number): void {
    if (top !== this.#view.scrollTop) this.#view.scrollTop = top;
  }

  #hold(text: string, { was, is }: Moved): void {
    const view = this.#view;
    if (was === is) return view.write(text);
    const top = view.scrollTop === this.#held.read ? this.#held.asked : view.scrollTop;
    const before = view.lineTop(was);
    view.write(text);
    if (before === undefined) return;
    const asked = Math.max(0, top - before + view.lineTop(is)!);
    this.#scrollTo(asked);
    this.#held = { asked, read: view.scrollTop };
  }
}

export function elementView(element: HTMLElement): View {
  // The browser's own smooth scroll to the end stops short of lines printed while it runs.
  element.addEventListener("keydown", (event) => {
    const toEnd = event.key === "End" || (event.metaKey && event.key === "ArrowDown");
    if (!toEnd || event.shiftKey) return;
    event.preventDefault();
    element.scrollTop = element.scrollHeight;
  });
  return {
    get scrollTop() {
      return element.scrollTop;
    },
    set scrollTop(value) {
      element.scrollTop = value;
    },
    get scrollHeight() {
      return element.scrollHeight;
    },
    get clientHeight() {
      return element.clientHeight;
    },
    write(text) {
      element.textContent = text;
      element.hidden = text === "";
    },
    lineTop(line) {
      const text = element.textContent ?? "";
      let start = 0;
      for (let i = 0; i < line; i++) {
        start = text.indexOf("\n", start) + 1;
        if (start === 0) return undefined;
      }
      if (start >= text.length) return undefined;
      const range = document.createRange();
      range.setStart(element.firstChild!, start);
      range.setEnd(element.firstChild!, start + 1);
      return range.getBoundingClientRect().top - element.getBoundingClientRect().top + element.scrollTop;
    },
  };
}
