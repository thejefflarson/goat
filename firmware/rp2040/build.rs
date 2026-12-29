use std::path::PathBuf;
use std::{env, fs};

fn main() {
    println!("cargo:rustc-check-cfg=cfg(goat_events)");
    let manifest = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    println!("cargo:rustc-link-search={}", manifest.display());
    println!("cargo:rerun-if-changed=memory.x");

    if env::var("CARGO_FEATURE_NATIVE").is_ok() {
        link_program_object();
        require_stack(NATIVE_STACK_FLOOR);
    } else {
        link_wamr_module();
    }
}

/// The least stack, in bytes, the native build must leave: the call-depth bound
/// (256 on this board) times a generous frame, with room for the USB stack.
const NATIVE_STACK_FLOOR: u32 = 0x8000;

/// Embeds the module that WAMR runs, and builds the interpreter.
fn link_wamr_module() {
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

/// Links the object `goat build --target embedded --board rp2040` wrote, which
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

/// The heap is a static array, so a bigger one shrinks the stack that RAM has
/// left; the link fails rather than ship a stack the program could overrun.
fn require_stack(floor: u32) {
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    fs::write(
        out.join("stack_floor.x"),
        format!(
            "ASSERT(_stack_start - __sheap >= {floor:#x}, \"stack under {} KiB: shrink HEAP_BYTES\");\n",
            floor / 1024
        ),
    )
    .unwrap();
    println!(
        "cargo:rustc-link-arg=-T{}",
        out.join("stack_floor.x").display()
    );
}
