//! Compiles the vendored WAMR fast interpreter for a board, with the same
//! flags as `firmware/build.sh` (tail calls and bulk memory on; the floor check
//! in `wamr/csrc/floor.c` rejects a build without them), and links the C library
//! it calls. Firmware crates call [`build`] from their `build.rs`.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::{env, fs};

/// What differs between boards: the C compiler, the CPU flags, and the target
/// name WAMR is told it is built for.
pub struct Target<'a> {
    pub compiler: &'a str,
    pub cpu_flags: &'a [&'a str],
    /// WAMR's `BUILD_TARGET_*` macro, such as `THUMB` or `RISCV32_ILP32`.
    pub wamr_target: &'a str,
}

/// Builds `libwamr.a` into the crate's output and tells cargo to link it and the
/// C library. `firmware` is the directory holding `wamr-sources.txt`, `platform`
/// and `runtime_init.c`.
pub fn build(target: &Target) {
    let firmware = firmware_dir();
    let root = firmware.parent().unwrap().to_path_buf();
    let core = root.join("wamr/vendor/wasm-micro-runtime/core");

    let mut build = cc::Build::new();
    build
        .compiler(target.compiler)
        .archiver(target.compiler.replace("gcc", "ar"))
        .flag("-Os")
        .flag("-fno-stack-protector")
        .flag("-ffunction-sections")
        .flag("-fdata-sections")
        .flag("-w")
        .warnings(false)
        .define(&format!("BUILD_TARGET_{}", target.wamr_target), None)
        .define(
            "BUILD_TARGET",
            format!("\"{}\"", target.wamr_target).as_str(),
        )
        .define("BH_MALLOC", "wasm_runtime_malloc")
        .define("BH_FREE", "wasm_runtime_free");
    for flag in target.cpu_flags {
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
        ("WASM_ENABLE_MULTI_MODULE", "0"),
        ("WASM_ENABLE_LIBC_BUILTIN", "0"),
        ("WASM_ENABLE_LIBC_WASI", "0"),
        ("WASM_DISABLE_HW_BOUND_CHECK", "1"),
        ("WASM_DISABLE_STACK_HW_BOUND_CHECK", "1"),
    ] {
        build.define(name, value);
    }
    let shared = fs::read_to_string(firmware.join("wamr-defines.txt")).unwrap();
    for line in shared.lines().filter(|l| !l.is_empty()) {
        let (name, value) = line.split_once('=').unwrap();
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
    println!(
        "cargo:rerun-if-changed={}",
        root.join("wamr/csrc").display()
    );

    link_c_library(&build.get_compiler().path().to_path_buf(), target.cpu_flags);
}

/// The `firmware/` directory, which holds the crate being built.
fn firmware_dir() -> PathBuf {
    let manifest = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    manifest.parent().unwrap().to_path_buf()
}

/// Links newlib and libgcc for the same CPU flags as the compile.
fn link_c_library(gcc: &Path, cpu_flags: &[&str]) {
    for name in ["libc.a", "libm.a", "libgcc.a"] {
        let out = Command::new(gcc)
            .args(cpu_flags)
            .arg(format!("-print-file-name={name}"))
            .output()
            .expect("run the C compiler");
        let path = PathBuf::from(String::from_utf8(out.stdout).unwrap().trim());
        let dir = path.parent().expect("library directory");
        println!("cargo:rustc-link-search=native={}", dir.display());
        println!("cargo:rustc-link-lib=static={}", &name[3..name.len() - 2]);
    }
}
