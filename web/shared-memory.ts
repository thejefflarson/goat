// The shared memory a threaded module imports (ADR 0048), and how much of it a tab will give.

export const PAGE_BYTES = 65536;

// 256 MiB. A shared memory reserves its whole maximum as address space when it is made, so
// the page declares a ceiling a kid's tab can always get rather than the module's own 4 GiB.
// A program that needs more stops with the heap-exhausted trap, as any runtime with a heap
// limit does; the programs the examples hold stay under a few megabytes.
export const MAX_PAGES = 4096;

export interface MemoryLimits {
  minimum: number;
  shared: boolean;
}

class Reader {
  at = 0;
  bytes: Uint8Array;

  constructor(bytes: Uint8Array, at: number) {
    this.bytes = bytes;
    this.at = at;
  }

  byte(): number {
    const value = this.bytes[this.at++];
    if (value === undefined) throw new Error("the module ends inside a section");
    return value;
  }

  leb(): number {
    let result = 0;
    for (let shift = 0; ; shift += 7) {
      const byte = this.byte();
      result += (byte & 0x7f) * 2 ** shift;
      if ((byte & 0x80) === 0) return result;
    }
  }

  skip(count: number): void {
    this.at += count;
  }

  name(): string {
    const length = this.leb();
    const text = new TextDecoder().decode(this.bytes.subarray(this.at, this.at + length));
    this.at += length;
    return text;
  }

  // Limits: a flag (bit 0 has a maximum, bit 1 shared), the minimum, then the maximum.
  limits(): MemoryLimits {
    const flag = this.byte();
    const minimum = this.leb();
    if (flag & 1) this.leb();
    return { minimum, shared: (flag & 2) !== 0 };
  }
}

const IMPORT_SECTION = 2;
const KIND_FUNCTION = 0;
const KIND_TABLE = 1;
const KIND_MEMORY = 2;
const KIND_GLOBAL = 3;
const KIND_TAG = 4;

// The memory a module imports from `goat`, or null if it imports none. Reading it from the
// bytes is how the page knows how many pages to start the memory with: the JavaScript API
// does not report an import's limits.
export function importedMemory(bytes: Uint8Array): MemoryLimits | null {
  const reader = new Reader(bytes, 8);
  while (reader.at < bytes.length) {
    const id = reader.byte();
    const size = reader.leb();
    const end = reader.at + size;
    if (id !== IMPORT_SECTION) {
      reader.at = end;
      continue;
    }
    for (let count = reader.leb(); count > 0; count--) {
      const module = reader.name();
      reader.name();
      const kind = reader.byte();
      if (kind === KIND_MEMORY) {
        const limits = reader.limits();
        if (module === "goat") return limits;
      } else if (kind === KIND_FUNCTION) reader.leb();
      else if (kind === KIND_TABLE) {
        reader.byte();
        reader.limits();
      } else if (kind === KIND_GLOBAL) reader.skip(2);
      else if (kind === KIND_TAG) {
        reader.byte();
        reader.leb();
      } else throw new Error(`unknown import kind ${kind}`);
    }
    return null;
  }
  return null;
}

// Whether `bytes` is a module `Target::WasmThreads` emitted: it imports a shared memory.
export function isThreadedModule(bytes: Uint8Array): boolean {
  return importedMemory(bytes)?.shared === true;
}

// A shared memory for `bytes`, which declares at most `MAX_PAGES` of it.
export function newSharedMemory(bytes: Uint8Array): WebAssembly.Memory {
  const limits = importedMemory(bytes);
  if (!limits?.shared) throw new Error("this module does not import a shared memory");
  return new WebAssembly.Memory({ initial: limits.minimum, maximum: Math.max(MAX_PAGES, limits.minimum), shared: true });
}
