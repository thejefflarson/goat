/// The linker's default is 1 MiB, which about 400 objects with a method exhaust. With 4 MiB the
/// engine's own call stack runs out first, so more gains nothing (Node and Chrome, 2026-12-25).
const STACK_BYTES: usize = 4 << 20;

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    if std::env::var("CARGO_CFG_TARGET_ARCH").is_ok_and(|arch| arch == "wasm32") {
        println!("cargo::rustc-link-arg-cdylib=-zstack-size={STACK_BYTES}");
    }
}
