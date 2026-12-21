use std::path::PathBuf;
use std::{env, fs};

fn main() {
    let manifest = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    println!("cargo:rustc-link-search={}", manifest.display());
    println!("cargo:rerun-if-changed=memory.x");

    goat_wamr_build::build(&goat_wamr_build::Target {
        compiler: "arm-none-eabi-gcc",
        // Cortex-M0+ has no atomic instructions, so WAMR counts a shared memory's
        // users under its lock instead of calling `__atomic_fetch_add_2`.
        cpu_flags: &[
            "-mcpu=cortex-m0plus",
            "-mthumb",
            "-DWASM_UINT16_IS_ATOMIC=0",
        ],
        wamr_target: "THUMB",
    });

    let wasm = env::var("GOAT_WASM").expect("set GOAT_WASM to a module built with --board rp2040");
    let wasm = fs::canonicalize(wasm).expect("GOAT_WASM exists");
    println!("cargo:rerun-if-env-changed=GOAT_WASM");
    println!("cargo:rerun-if-changed={}", wasm.display());
    println!("cargo:rustc-env=GOAT_WASM_PATH={}", wasm.display());
}
