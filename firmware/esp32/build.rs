use std::path::PathBuf;
use std::{env, fs};

fn main() {
    // Both chips are RV32 with the integer multiply; the C6 adds atomics.
    let cpu = if env::var("CARGO_FEATURE_C6").is_ok() {
        "-march=rv32imac_zicsr_zifencei"
    } else if env::var("CARGO_FEATURE_C3").is_ok() {
        "-march=rv32imc_zicsr_zifencei"
    } else {
        panic!("enable the c3 or c6 feature");
    };

    goat_wamr_build::build(&goat_wamr_build::Target {
        compiler: "riscv32-esp-elf-gcc",
        cpu_flags: &[cpu, "-mabi=ilp32"],
        wamr_target: "RISCV32_ILP32",
    });

    // newlib's own stack protector and esp-hal both define `__stack_chk_fail`;
    // esp-hal's, which comes first, is the one wanted.
    println!("cargo:rustc-link-arg=-zmuldefs");

    // The pool is a static array, so a bigger one shrinks the stack that RAM
    // has left; the link fails rather than ship a stack WAMR could overrun.
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    fs::write(
        out.join("stack_floor.x"),
        "ASSERT(_stack_start - _stack_end >= 0x4000, \"stack under 16 KiB: shrink POOL_BYTES\");\n",
    )
    .unwrap();
    println!(
        "cargo:rustc-link-arg=-T{}",
        out.join("stack_floor.x").display()
    );

    let wasm = env::var("GOAT_WASM").expect("set GOAT_WASM to a module built with --board c3|c6");
    let wasm = fs::canonicalize(wasm).expect("GOAT_WASM exists");
    println!("cargo:rerun-if-env-changed=GOAT_WASM");
    println!("cargo:rerun-if-changed={}", wasm.display());
    println!("cargo:rustc-env=GOAT_WASM_PATH={}", wasm.display());
}
