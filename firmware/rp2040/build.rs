//! Compiles the vendored WAMR fast interpreter for the RP2040 with the same
//! flags as `firmware/build.sh`, links it against newlib, and hands the goat
//! module to `main.rs`.

use std::path::PathBuf;
use std::process::Command;
use std::{env, fs};

const CPU: [&str; 2] = ["-mcpu=cortex-m0plus", "-mthumb"];

fn main() {
    let manifest = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let firmware = manifest.parent().unwrap().to_path_buf();
    let root = firmware.parent().unwrap().to_path_buf();
    let core = root.join("wamr/vendor/wasm-micro-runtime/core");

    println!("cargo:rustc-link-search={}", manifest.display());
    println!("cargo:rerun-if-changed=memory.x");

    let mut build = cc::Build::new();
    build
        .compiler(env::var("ARM_NONE_EABI_GCC").unwrap_or_else(|_| "arm-none-eabi-gcc".into()))
        .flag("-Os")
        .flag("-ffunction-sections")
        .flag("-fdata-sections")
        .flag("-w")
        .warnings(false)
        .define("BUILD_TARGET_THUMB", None)
        .define("BUILD_TARGET", "\"THUMB\"")
        .define("BH_MALLOC", "wasm_runtime_malloc")
        .define("BH_FREE", "wasm_runtime_free");
    for flag in CPU {
        build.flag(flag);
    }
    for (name, value) in [
        ("WASM_ENABLE_INTERP", "1"),
        ("WASM_ENABLE_FAST_INTERP", "1"),
        ("WASM_ENABLE_MINI_LOADER", "0"),
        ("WASM_ENABLE_AOT", "0"),
        ("WASM_ENABLE_JIT", "0"),
        ("WASM_ENABLE_FAST_JIT", "0"),
        ("WASM_ENABLE_TAIL_CALL", "1"),
        ("WASM_ENABLE_BULK_MEMORY", "1"),
        ("WASM_ENABLE_REF_TYPES", "1"),
        ("WASM_ENABLE_SIMD", "0"),
        ("WASM_ENABLE_SHARED_MEMORY", "0"),
        ("WASM_ENABLE_MULTI_MODULE", "0"),
        ("WASM_ENABLE_LIBC_BUILTIN", "0"),
        ("WASM_ENABLE_LIBC_WASI", "0"),
        ("WASM_DISABLE_HW_BOUND_CHECK", "1"),
        ("WASM_DISABLE_STACK_HW_BOUND_CHECK", "1"),
    ] {
        build.define(name, value);
    }
    for dir in [
        firmware.join("platform"),
        core.clone(),
        core.join("iwasm/include"),
        core.join("iwasm/common"),
        core.join("iwasm/interpreter"),
        core.join("shared/utils"),
        core.join("shared/mem-alloc"),
        core.join("shared/platform/include"),
    ] {
        build.include(dir);
    }

    let listed = fs::read_to_string(firmware.join("wamr-sources.txt")).unwrap();
    for source in listed.lines().filter(|l| !l.is_empty()) {
        build.file(core.join(source));
    }
    build.file(firmware.join("platform/platform.c"));
    build.file(root.join("wamr/csrc/floor.c"));
    build.file(firmware.join("runtime_init.c"));
    build.compile("wamr");
    println!("cargo:rerun-if-changed={}", firmware.display());

    link_newlib(&build.get_compiler().path().to_path_buf());

    let wasm = env::var("GOAT_WASM").expect("set GOAT_WASM to a module built with --board rp2040");
    let wasm = fs::canonicalize(wasm).expect("GOAT_WASM exists");
    println!("cargo:rerun-if-env-changed=GOAT_WASM");
    println!("cargo:rerun-if-changed={}", wasm.display());
    println!("cargo:rustc-env=GOAT_WASM_PATH={}", wasm.display());
}

/// Links the C library the interpreter calls, for the same CPU as the compile.
fn link_newlib(gcc: &PathBuf) {
    let file = |name: &str| {
        let out = Command::new(gcc)
            .args(CPU)
            .arg(format!("-print-file-name={name}"))
            .output()
            .expect("run arm-none-eabi-gcc");
        PathBuf::from(String::from_utf8(out.stdout).unwrap().trim())
    };
    for name in ["libc.a", "libm.a", "libgcc.a"] {
        let path = file(name);
        let dir = path.parent().expect("library directory");
        println!("cargo:rustc-link-search=native={}", dir.display());
        println!("cargo:rustc-link-lib=static={}", &name[3..name.len() - 2]);
    }
}
