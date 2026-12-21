// Kahn-shaped programs (a fixed set of channels, each with one sender, tasks that block only on
// `receive`) print the same lines however their tasks interleave (ADR 0048). Only the root
// prints, so a run-to-the-end-at-spawn module and a threaded one must agree.

import { readFileSync } from "node:fs";

const example = (name: string): string => readFileSync(new URL(`../examples/${name}`, import.meta.url), "utf8");

const before = (source: string, marker: string): string => source.slice(0, source.indexOf(marker));

// The prime counter every busy worker runs.
const counting = before(example("canvas/background.goat"), "init = ");

const incrementPipeline = `stage = program(inbox, outbox) do
  n = inbox.receive();
  if n == 0 then outbox.send(0) else
    outbox.send(n + 1);
    stage(inbox, outbox)
  done
done
feed = program(outbox, n) do
  if n > 40 then outbox.send(0) else
    outbox.send(n);
    feed(outbox, n + 1)
  done
done
drain = program(inbox, total) do
  n = inbox.receive();
  if n == 0 then total else drain(inbox, total + n) done
done
a = channel();
b = channel();
c = channel();
d = channel();
e = channel();
feed(a, 1);
spawn(program() do stage(a, b) done);
spawn(program() do stage(b, c) done);
spawn(program() do stage(c, d) done);
spawn(program() do stage(d, e) done);
print(drain(e, 0))`;

const sieve = `filter = program(prime, inbox, outbox) do
  n = inbox.receive();
  if n == 0 then outbox.send(0) else
    if n % prime == 0 and n != prime then filter(prime, inbox, outbox) else
      outbox.send(n);
      filter(prime, inbox, outbox)
    done
  done
done
feed = program(outbox, n) do
  if n > 150 then outbox.send(0) else
    outbox.send(n);
    feed(outbox, n + 1)
  done
done
drain = program(inbox, kept) do
  n = inbox.receive();
  if n == 0 then kept else drain(inbox, kept + 1) done
done
c0 = channel();
c1 = channel();
c2 = channel();
c3 = channel();
c4 = channel();
c5 = channel();
c6 = channel();
feed(c0, 2);
spawn(program() do filter(2, c0, c1) done);
spawn(program() do filter(3, c1, c2) done);
spawn(program() do filter(5, c2, c3) done);
spawn(program() do filter(7, c3, c4) done);
spawn(program() do filter(11, c4, c5) done);
spawn(program() do filter(13, c5, c6) done);
print(drain(c6, 0))`;

const workers = `${counting}
worker = program(inbox, outbox) do
  n = inbox.receive();
  if n == 0 then outbox.send(0) else
    outbox.send(primes_to(n * 50, 2, 0));
    worker(inbox, outbox)
  done
done
lane = program() do {inbox: channel(), outbox: channel()} done
deal = program(inbox, n) do
  if n > 60 then inbox.send(0) else
    inbox.send(n);
    deal(inbox, n + 6)
  done
done
feed = program(lanes, first) do
  match lanes do
    [one, ...rest] then deal(one.inbox, first); feed(rest, first + 1)
    [] then 0
  done
done
start = program(lanes) do
  match lanes do
    [one, ...rest] then spawn(program() do worker(one.inbox, one.outbox) done); start(rest)
    [] then 0
  done
done
collect = program(outbox, total) do
  n = outbox.receive();
  if n == 0 then total else collect(outbox, total + n) done
done
collect_all = program(lanes, total) do
  match lanes do
    [one, ...rest] then collect_all(rest, collect(one.outbox, total))
    [] then total
  done
done
lanes = [lane(), lane(), lane(), lane(), lane(), lane()];
feed(lanes, 1);
start(lanes);
print(collect_all(lanes, 0))`;

export interface Kahn {
  name: string;
  source: string;
}

export const KAHN: Kahn[] = [
  { name: "increment pipeline", source: incrementPipeline },
  { name: "sieve", source: sieve },
  { name: "workers", source: workers },
  { name: "creatures", source: example("creatures.goat") },
];
