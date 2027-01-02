// A task that fails, on the hosts that run `spawn` to the end inside the call (ADR 0050): the
// page's run-once runner and its frame loop.

import assert from "node:assert/strict";
import test from "node:test";
import { type Tasking, compile, compileLive } from "./compile.ts";
import { type InteractiveExports, createHosted, instantiateCompiled, resetHosted, startLoop } from "./loop.ts";
import { STACK_OVERFLOW, run, stopMessage } from "./runtime.ts";
import { RecordingScene } from "./scene.ts";
import { compiler, policy } from "./test-compiler.ts";

async function build(source: string, tasks: Tasking = "plain") {
  const result = await compile(compiler, source, "turtle", false, tasks);
  if (!result.ok) assert.fail(result.diagnostics);
  return result.module;
}

const HELPERS = `fail = program(why) do if 1 > 0 then trap(why) else 0 done done;
say = program(job) do
  match job.receive() do
    Ok(n) then print("ok")
    Err(why) then print(why)
  done
done;
`;

const stopsWith = (message: string) => (e: unknown) => stopMessage(e) === message;

test("the oven example carries on, on the plain page and the page without threads", async () => {
  const source = `oven = program(heat) do
  if heat > 200 then trap("the oven is too hot") else "a cake" done
done;
hot = spawn(program() do oven(300) done);
match hot.receive() do
  Ok(food) then print(food)
  Err(why) then print(why)
done;
print("still baking")`;
  for (const tasks of ["plain", "page"] as const) {
    const { output } = await run(await build(source, tasks));
    assert.deepEqual(output, ["the oven is too hot", "still baking"], tasks);
  }
});

test("a task that fails leaves the line, a nested task's caller and the next task alone", async () => {
  const { output } = await run(
    await build(`${HELPERS}
outer = spawn(program() do say(spawn(program() do fail("inner") done)); 1 done);
say(outer);
say(spawn(program() do forward(1); color("no such color!"); 1 done));
say(spawn(program() do 7 done))`),
  );
  assert.deepEqual(output.slice(0, 2), ["inner", "ok"]);
  assert.match(output[2]!, /^color wants a name/);
  assert.equal(output[3], "ok");
});

test("what a task cannot keep still stops the program", async () => {
  const cases: Array<[string, string]> = [
    [`${HELPERS} job = spawn(program() do fail("unheard") done); print("on")`, "unheard"],
    [`${HELPERS} spawn(program() do fail("unheld") done); print("on")`, "unheld"],
    [
      `${HELPERS} say(spawn(program() do spawn(program() do fail("inside") done); 1 done))`,
      "inside",
    ],
    [`${HELPERS} talk = channel(); say(spawn(program() do talk.receive() done))`, "waiting for a message nobody can send"],
    [
      `${HELPERS} talk = bounded_channel(1); say(spawn(program() do talk.send(1); talk.send(2); 1 done))`,
      "waiting for a message nobody can send",
    ],
    [`${HELPERS} deep = program(n) do 1 + deep(n + 1) done; say(spawn(program() do deep(0) done))`, STACK_OVERFLOW],
    [
      `deep = program(n) do
  match spawn(program() do deep(n + 1) done).receive() do
    Ok(m) then m
    Err(why) then 0
  done
done
print(deep(0))`,
      STACK_OVERFLOW,
    ],
  ];
  for (const [source, message] of cases) {
    await assert.rejects(run(await build(source)), stopsWith(message), source);
  }
});

test("ten thousand failed tasks in a row are each answered", async () => {
  const module = await build(`${HELPERS}
for i from 1 to 10000 do
  job = spawn(program() do fail("no") done);
  match job.receive() do
    Ok(n) then print("ok")
    Err(why) then if i == 10000 then print(why) done
  done
done`);
  const { output, liveAllocs } = await run(module);
  assert.deepEqual(output, ["no"]);
  // What a failed task's unfinished calls held stays allocated (ADR 0050): a few blocks a task.
  assert.ok(liveAllocs! <= 10 * 10000, String(liveAllocs));
});

// A window that spawns a failing task in every `update` and `draw`, and draws a circle whose
// radius counts the failures it has heard.
const WINDOW = `fail = program(why) do if 1 > 0 then trap(why) else 0 done done;
heard = program() do
  match spawn(program() do fail("no") done).receive() do
    Ok(n) then 0
    Err(why) then 1
  done
done
init = {n: 0}
update = program(model, event) do
  match event do
    KeyDown(key) then {n: model.n + heard()}
    else model
  done
done
draw = program(model) do
  [Circle({x: 0, y: 0, r: model.n + heard(), color: "red"})]
done
`;

async function windowOf(source: string) {
  const result = await compileLive(compiler, source, "turtle");
  if (!result.ok) assert.fail(result.diagnostics);
  return WebAssembly.compile(result.module);
}

function frames() {
  let pending: Array<(time: number) => void> = [];
  const errors: string[] = [];
  const target = { addEventListener: () => {}, removeEventListener: () => {} };
  const env = {
    canvas: { ...target, width: 1, height: 1, getBoundingClientRect: () => ({ left: 0, top: 0, width: 1, height: 1 }) },
    keys: target,
    raf: (callback: (time: number) => void) => pending.push(callback),
    cancelRaf: () => {
      pending = [];
    },
    onError: (message: string) => errors.push(message),
    policy,
  };
  const frame = () => {
    const callbacks = pending;
    pending = [];
    callbacks.forEach((callback) => callback(0));
  };
  return { env, errors, frame };
}

const radii = (scene: RecordingScene) =>
  scene.commands.flatMap((command) => (command.kind === "circle" ? [command.r] : []));

test("a window keeps drawing after a task fails in update and in draw, and across a reload", async () => {
  const hosted = createHosted();
  const scene = new RecordingScene();
  const instantiate = (module: WebAssembly.Module) => instantiateCompiled(module, scene, hosted);
  const module = await windowOf(WINDOW);
  const page = frames();
  const loop = startLoop(instantiate(module), page.env);
  loop.send({ kind: "KeyDown", key: "a" });
  page.frame();
  loop.send({ kind: "KeyDown", key: "a" });
  page.frame();
  assert.deepEqual(radii(scene), [2, 3]);
  const next = await windowOf(WINDOW.replace('"red"', '"blue"'));
  const restart = (): InteractiveExports => {
    resetHosted(hosted);
    return instantiate(next);
  };
  assert.equal(loop.reload(instantiate(next), restart).outcome, "refreshed");
  page.frame();
  assert.deepEqual(radii(scene), [2, 3, 3]);
  loop.stop();
  assert.deepEqual(page.errors, []);
});

test("a failed task nobody hears stops a window when its handle is let go", async () => {
  const module = await windowOf(`fail = program(why) do if 1 > 0 then trap(why) else 0 done done;
init = {n: 0}
update = program(model, event) do
  match event do
    KeyDown(key) then spawn(program() do fail("lost") done); model
    else model
  done
done
draw = program(model) do [Circle({x: 0, y: 0, r: 1, color: "red"})] done
`);
  const page = frames();
  const loop = startLoop(instantiateCompiled(module, new RecordingScene(), createHosted()), page.env);
  loop.send({ kind: "KeyDown", key: "a" });
  assert.equal(loop.running, false);
  assert.deepEqual(page.errors, ["your program stopped: lost"]);
});

test("a task that stops the program at spawn leaves out its line, and what came before is heard", async () => {
  const source = `tag Pile = Nil | Cons(_, Pile)
build = program(n, pile) do if n == 0 then pile else build(n - 1, Cons(1, pile)) done done
print("first");
job = spawn(program() do print(build(1000000, Nil)) done)`;
  const heard: string[] = [];
  await assert.rejects(run(await build(source, "page"), { onOutput: (line) => heard.push(line) }), RangeError);
  assert.deepEqual(heard, ["first"]);
});
