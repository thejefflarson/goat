//! A module that declares a shared memory runs atomic operations under the
//! interpreter's shared-memory lock (`WASM_ENABLE_SHARED_MEMORY`, from
//! `firmware/wamr-defines.txt`, which every board build reads too). The module is
//! `firmware/esp32/tests/atomics.wasm`, which the C3 runs under QEMU.

use goat_wamr::{NoHost, run_to_end};
use std::fs;

const WAT: &str = "../firmware/esp32/tests/atomics.wat";
const WASM: &str = "../firmware/esp32/tests/atomics.wasm";

#[test]
fn atomic_operations_on_a_shared_memory_run() {
    let wasm = fs::read(WASM).expect("atomics.wasm exists");
    let finished = run_to_end(&wasm, NoHost).expect("a shared memory loads");
    assert_eq!(finished.result.map_err(|s| s.message), Ok(0));
    assert_eq!(finished.printed.join(" "), "3 3 2 1 0 5 13 4 7 7 7 9");
}

/// Set `GOAT_BLESS=1` to rewrite `atomics.wasm` from `atomics.wat`.
#[test]
fn atomics_wasm_is_the_assembled_wat() {
    let assembled = wat::parse_file(WAT).expect("atomics.wat assembles");
    if std::env::var_os("GOAT_BLESS").is_some() {
        fs::write(WASM, &assembled).expect("atomics.wasm written");
    }
    assert!(
        assembled == fs::read(WASM).expect("atomics.wasm exists"),
        "atomics.wasm is stale: rerun with GOAT_BLESS=1 to reassemble it from atomics.wat"
    );
}
