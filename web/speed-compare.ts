// The editor speed check's verdict (ADR 0047), from the runs of `document.bench.ts`.

export interface Timing {
  label: string;
  p50: number;
  p95: number;
}

// One run of the bench: a timing per file size.
export type Run = Timing[];

export interface Verdict {
  pass: boolean;
  reason: string;
}

export const median = (values: number[]) => {
  const sorted = [...values].sort((a, b) => a - b);
  const half = sorted.length >> 1;
  return sorted.length % 2 ? sorted[half]! : (sorted[half - 1]! + sorted[half]!) / 2;
};

export const best = (runs: Run[], size: number) => Math.min(...runs.map((run) => run[size]!.p95));

export const underLimit = (run: Run, limitMs: number) => run.every((timing) => timing.p95 <= limitMs);

// Other load on a runner only ever adds time, so each side is judged by its best run's p95. A file
// size fails when the branch's best is over the limit and over 1 + margin times the base's best.
export function judge(branch: Run[], base: Run[] | undefined, limitMs: number, margin: number): Verdict {
  const over = branch[0]!
    .map((timing, size) => ({ label: timing.label, size, p95: best(branch, size) }))
    .filter((timing) => timing.p95 > limitMs);
  if (over.length === 0) return { pass: true, reason: `the 95th percentile is within ${limitMs} ms` };
  if (!base?.length) {
    return { pass: false, reason: `over ${limitMs} ms, and there is no base measurement to compare with` };
  }
  const compared = over.map(({ label, size, p95 }) => ({ label, ratio: p95 / best(base, size) }));
  const pass = compared.every(({ ratio }) => ratio <= 1 + margin);
  const ratios = compared.map(({ label, ratio }) => `${label}: ${ratio.toFixed(2)}x the base's best p95`).join(", ");
  const allowed = `the limit is ${(1 + margin).toFixed(2)}x`;
  return {
    pass,
    reason: `over ${limitMs} ms, ${pass ? "but not clearly slower" : "and clearly slower"} than the base (${ratios}; ${allowed})`,
  };
}
