import assert from "node:assert/strict";
import { existsSync, mkdtempSync, readFileSync, readdirSync, rmSync } from "node:fs";
import type { AddressInfo } from "node:net";
import { tmpdir } from "node:os";
import { resolve } from "node:path";
import test from "node:test";
import { assemble } from "./bundle.ts";
import { compile, loadCompiler } from "./compile.ts";
import { ISOLATION_HEADERS, createSiteServer } from "./serve.ts";

const outDir = mkdtempSync(`${tmpdir()}/goat-site-`);
const build = assemble(outDir);
const versionDir = `./v/${build}/`;

const server = createSiteServer(outDir);
await new Promise<void>((done) => server.listen(0, "127.0.0.1", done));
const origin = `http://127.0.0.1:${(server.address() as AddressInfo).port}`;
const page = new URL("/", origin);

test.after(() => {
  server.close();
  rmSync(outDir, { recursive: true, force: true });
});

const html = readFileSync(`${outDir}/index.html`, "utf8");

function relativeSpecifiers(source: string): string[] {
  return [...source.matchAll(/(?:from\s+|import\s*\(\s*)["']([^"']+)["']/g)].map((m) => m[1]);
}

const compilerUrl = html.match(/COMPILER_URL = "([^"]+)"/)![1]!;

test("the build id is a content hash and no placeholder survives", () => {
  assert.match(build, /^[0-9a-f]{12}$/);
  assert.doesNotMatch(html, /__BUILD__/);
});

test("every import, the wasm and the fetched sources in the page resolve inside the version directory", () => {
  const fetched = [...html.matchAll(/fetch\("([^"]+)"\)/g)].map((m) => m[1]!);
  assert.ok(fetched.length >= 2);
  for (const spec of [...relativeSpecifiers(html), compilerUrl, ...fetched]) {
    assert.ok(spec.startsWith(versionDir), `${spec} is outside ${versionDir}`);
  }
  assert.deepEqual(readdirSync(`${outDir}/v`), [build]);
  assert.deepEqual(readdirSync(outDir).sort(), ["index.html", "v"]);
});

test("every import in a built module stays inside its own version directory", () => {
  const dist = `${outDir}/v/${build}/dist`;
  const root = `${outDir}/v/${build}`;
  for (const name of readdirSync(dist).filter((n) => n.endsWith(".js"))) {
    for (const spec of relativeSpecifiers(readFileSync(`${dist}/${name}`, "utf8"))) {
      assert.match(spec, /^\.\.?\//, `${name} imports ${spec}`);
      const target = resolve(dist, spec);
      assert.ok(target.startsWith(`${root}/`), `${name} imports ${spec} outside the version directory`);
      assert.ok(existsSync(target), `${name} imports missing ${spec}`);
    }
  }
});

test("the build id is deterministic for the same inputs", () => {
  const other = mkdtempSync(`${tmpdir()}/goat-site-`);
  try {
    assert.equal(assemble(other), build);
  } finally {
    rmSync(other, { recursive: true, force: true });
  }
});

test("a given build id names the version directory, so every architecture's image agrees", () => {
  const other = mkdtempSync(`${tmpdir()}/goat-site-`);
  try {
    assert.equal(assemble(other, undefined, undefined, "0123456789ab"), "0123456789ab");
    assert.deepEqual(readdirSync(`${other}/v`), ["0123456789ab"]);
    assert.match(readFileSync(`${other}/index.html`, "utf8"), /\.\/v\/0123456789ab\//);
  } finally {
    rmSync(other, { recursive: true, force: true });
  }
});

test("a build id that is not 12 hex digits is refused", () => {
  const other = mkdtempSync(`${tmpdir()}/goat-site-`);
  try {
    for (const bad of ["../escape", "0123456789AB", "abc", "0123456789abc"]) {
      assert.throws(() => assemble(other, undefined, undefined, bad), /12 lowercase hex/);
    }
  } finally {
    rmSync(other, { recursive: true, force: true });
  }
});

// The board flasher is run from a checkout and never deployed with the editor (ADR 0053).
test("the deployed image holds nothing of the board flasher", () => {
  const read = (path: string) => readFileSync(new URL(path, import.meta.url), "utf8");
  const served = readdirSync(outDir, { recursive: true }) as string[];
  assert.deepEqual(served.filter((file) => file.includes("flash") || file.endsWith(".bin")), []);
  assert.match(read("Dockerfile.dockerignore"), /^web\/flash$/m);
  assert.doesNotMatch(read("Dockerfile"), /--features|flash/);
  assert.doesNotMatch(read("tsconfig.json"), /flash/);
});

test("the page references only relative paths", () => {
  assert.equal(compilerUrl, `${versionDir}goat_web.wasm`);
  for (const spec of [...relativeSpecifiers(html), compilerUrl]) {
    assert.match(spec, /^\.\/[^.]/, spec);
  }
  assert.doesNotMatch(html, /\b(?:src|href)\s*=\s*["'](?:[a-z]+:)?\/\//i);
});

async function servedClosure(entries: URL[]): Promise<Set<string>> {
  const seen = new Set<string>();
  const queue = [...entries];
  while (queue.length > 0) {
    const url = queue.pop()!;
    if (seen.has(url.href)) continue;
    seen.add(url.href);
    assert.equal(url.origin, origin);
    const response = await fetch(url);
    assert.equal(response.status, 200, url.href);
    for (const spec of relativeSpecifiers(await response.text())) {
      assert.match(spec, /^\.\.?\//, `${url.pathname} imports ${spec}`);
      queue.push(new URL(spec, url));
    }
  }
  return seen;
}

test("every module the page imports is served, transitively", async () => {
  const seen = await servedClosure(relativeSpecifiers(html).map((spec) => new URL(spec, page)));
  assert.ok([...seen].some((href) => href.endsWith("/dist/runtime.js")));
});

test("the editor is served as modules that import nothing by package name", async () => {
  const entry = new URL(`${versionDir}dist/surface.js`, page);
  assert.ok(relativeSpecifiers(html).includes(`${versionDir}dist/surface.js`));
  const seen = await servedClosure([entry, new URL(`${versionDir}dist/document.js`, page)]);
  assert.ok([...seen].some((href) => href.endsWith("/dist/problems-view.js")));
});

test("the page has one editor, whatever its address says", () => {
  assert.doesNotMatch(html, /get\("editor"\)/);
  assert.match(html, /mountSurface\(sourceHost/);
});

test("the worker the supervisor spawns is served with all it imports", async () => {
  const workerUrl = new URL(`${versionDir}dist/worker.js`, page);
  const seen = await servedClosure([workerUrl]);
  assert.ok(seen.has(workerUrl.href));
  assert.ok([...seen].some((href) => href.endsWith("/dist/worker-core.js")));
  assert.ok(readFileSync(`${outDir}/v/${build}/dist/browser.js`, "utf8").includes('"./worker.js"'));
});

test("the completer's worker is served with all it imports", async () => {
  const workerUrl = new URL(`${versionDir}dist/complete-worker.js`, page);
  const seen = await servedClosure([workerUrl]);
  assert.ok(seen.has(workerUrl.href));
  assert.ok([...seen].some((href) => href.endsWith("/dist/completer.js")));
  assert.ok(readFileSync(`${outDir}/v/${build}/dist/surface.js`, "utf8").includes('"./complete-worker.js"'));
});

test("every response carries the headers that cross-origin isolate the page", async () => {
  for (const path of ["/", `${versionDir.slice(1)}dist/worker.js`, `${versionDir.slice(1)}goat_web.wasm`, "/missing"]) {
    const response = await fetch(new URL(path, origin));
    for (const [name, value] of Object.entries(ISOLATION_HEADERS)) {
      assert.equal(response.headers.get(name), value, `${path} ${name}`);
    }
  }
});

test("a stale page recovers from a missing build by reloading once past the cache", () => {
  assert.match(html, /querySelector\('script\[type="module"\]'\)\.addEventListener\("error"/);
  assert.match(html, /cache: "reload"/);
  assert.match(html, /sessionStorage\.getItem\("goat-stale-reload"\)/);
});

test("nginx revalidates everything but a found versioned asset, which is immutable", () => {
  const conf = readFileSync(new URL("nginx.conf", import.meta.url), "utf8");
  assert.match(conf, /add_header Cache-Control \$goat_cache_control always;/);
  assert.match(conf, /default "no-cache";/);
  assert.match(conf, /"~\^200:\/v\/\[0-9a-f\]\+\/" "public, max-age=31536000, immutable";/);
});

test("nginx sends the same isolation headers", () => {
  const conf = readFileSync(new URL("nginx.conf", import.meta.url), "utf8");
  for (const [name, value] of Object.entries(ISOLATION_HEADERS)) {
    assert.match(conf, new RegExp(`add_header ${name} ${value} always;`, "i"));
  }
});

test("the default theme is served, and the page fetches it from a relative path", async () => {
  assert.ok(html.includes(`fetch("${versionDir}theme.goat")`));
  const served = await (await fetch(new URL(`${versionDir}theme.goat`, page))).text();
  assert.equal(served, readFileSync(new URL("../editor/theme.goat", import.meta.url), "utf8"));
});

test("the document program is served, and the page fetches it from a relative path", async () => {
  assert.ok(html.includes(`fetch("${versionDir}document.goat")`));
  const served = await (await fetch(new URL(`${versionDir}document.goat`, page))).text();
  assert.equal(served, readFileSync(new URL("../editor/document.goat", import.meta.url), "utf8"));
});

test("the compiler loads from the page's relative URL and compiles", async () => {
  const compiler = await loadCompiler(new URL(compilerUrl, page));
  const result = await compile(compiler, "forward(10)");
  assert.ok(result.ok);
});
