use std::path::PathBuf;
use std::{env, fs};

fn main() {
    println!("cargo:rustc-check-cfg=cfg(goat_events)");
    // Both chips are RV32 with the integer multiply; the C6 adds atomics.
    let cpu = if env::var("CARGO_FEATURE_C6").is_ok() {
        "-march=rv32imac_zicsr_zifencei"
    } else if env::var("CARGO_FEATURE_C3").is_ok() {
        "-march=rv32imc_zicsr_zifencei"
    } else {
        panic!("enable the c3 or c6 feature");
    };

    let native = env::var("CARGO_FEATURE_NATIVE").is_ok();
    if native {
        link_program_object();
    } else {
        goat_wamr_build::build(&goat_wamr_build::Target {
            compiler: "riscv32-esp-elf-gcc",
            cpu_flags: &[cpu, "-mabi=ilp32"],
            wamr_target: "RISCV32_ILP32",
        });

        // newlib's own stack protector and esp-hal both define `__stack_chk_fail`;
        // esp-hal's, which comes first, is the one wanted.
        println!("cargo:rustc-link-arg=-zmuldefs");
        if env::var("CARGO_FEATURE_LOADER").is_err() {
            link_module();
        }
    }

    // The pool or heap is a static array, so a bigger one shrinks the stack that
    // RAM has left; the link fails rather than ship a stack the program could
    // overrun. Native code nests as deep as the board's call-depth bound
    // (1024) allows, which takes more stack than WAMR's interpreter loop.
    let (floor, name, what) = if native {
        (0x1_0000, "64 KiB", "HEAP_BYTES")
    } else {
        (0x4000, "16 KiB", "POOL_BYTES")
    };
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    fs::write(
        out.join("stack_floor.x"),
        format!(
            "ASSERT(_stack_start - _stack_end >= {floor:#x}, \"stack under {name}: shrink {what}\");\n"
        ),
    )
    .unwrap();
    println!(
        "cargo:rustc-link-arg=-T{}",
        out.join("stack_floor.x").display()
    );
}

/// Embeds the module that WAMR runs.
fn link_module() {
    let wasm = env::var("GOAT_WASM").expect("set GOAT_WASM to a module built with --board c3|c6");
    let wasm = fs::canonicalize(wasm).expect("GOAT_WASM exists");
    println!("cargo:rerun-if-env-changed=GOAT_WASM");
    println!("cargo:rerun-if-changed={}", wasm.display());
    println!("cargo:rustc-env=GOAT_WASM_PATH={}", wasm.display());
}

/// Links the object `goat build --target embedded --board c3|c6` wrote, which
/// defines `goat_main`.
fn link_program_object() {
    let object = env::var("GOAT_OBJECT")
        .expect("set GOAT_OBJECT to an object built with `goat build --target embedded --board`");
    let object = fs::canonicalize(object).expect("GOAT_OBJECT exists");
    println!("cargo:rerun-if-env-changed=GOAT_OBJECT");
    println!("cargo:rerun-if-changed={}", object.display());
    println!("cargo:rustc-link-arg={}", object.display());
    // A program with `init`, `update` and `draw` exports a table of them in
    // place of `goat_main`, which the object's symbol names tell.
    let bytes = fs::read(&object).expect("GOAT_OBJECT reads");
    let name = b"\0goat_board_app\0";
    if bytes.windows(name.len()).any(|window| window == name) {
        println!("cargo:rustc-cfg=goat_events");
    }
}
