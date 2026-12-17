// The compiler module the tests build against: `cargo build -p goat_web
// --target wasm32-unknown-unknown --release`.

import { readFileSync } from "node:fs";
import { createPolicy } from "./policy.ts";

export const compiler = await WebAssembly.compile(
  readFileSync(new URL("../target/wasm32-unknown-unknown/release/goat_web.wasm", import.meta.url)),
);

export const policy = createPolicy(compiler);
