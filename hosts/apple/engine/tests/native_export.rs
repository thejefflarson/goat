//! Export App as machine code: the interactive example becomes a signed `.app`
//! whose executable runs it; a run-once program is refused so the editor can
//! fall back to the player. Skips where there is no clang or `swiftc`.
#![cfg(target_os = "macos")]

use goat_apple::{NativeExportError, Toolchain, export_native};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Once;

const BOUNCE: &str = include_str!("../../../../examples/canvas/bounce.goat");
const SPIRAL: &str = include_str!("../../../../examples/spiral.goat");

fn runs(tool: &str) -> bool {
    Command::new(tool)
        .arg("--version")
        .output()
        .is_ok_and(|out| out.status.success())
}

/// Builds `libgoat_native.a` once and puts it beside the test executable, where
/// `toolchain()` names it.
fn stage_runtime() {
    static STAGED: Once = Once::new();
    STAGED.call_once(|| {
        let target = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("native-runtime");
        let built = Command::new(std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into()))
            .args(["build", "--package", "goat_native", "--target-dir"])
            .arg(&target)
            .env_remove("RUSTC_WORKSPACE_WRAPPER")
            .status()
            .expect("run cargo");
        assert!(built.success(), "cargo build -p goat_native failed");
        let beside = std::env::current_exe()
            .unwrap()
            .with_file_name("libgoat_native.a");
        std::fs::copy(target.join("debug/libgoat_native.a"), beside).unwrap();
    });
}

fn toolchain_present() -> bool {
    runs("clang") && runs("swiftc")
}

/// The toolchain named outright, as the sandboxed editor passes it.
fn toolchain() -> Toolchain {
    Toolchain {
        clang: Some("clang".into()),
        swiftc: Some("swiftc".into()),
        sdk: None,
        native_lib: Some(
            std::env::current_exe()
                .unwrap()
                .with_file_name("libgoat_native.a"),
        ),
        target_lib: None,
        clang_extra: Vec::new(),
    }
}

fn headless(exe: &Path) -> std::process::Output {
    Command::new(exe)
        .args(["--headless", "3"])
        .output()
        .expect("run the exported app")
}

#[test]
fn an_interactive_program_exports_as_a_signed_app_that_runs() {
    if !toolchain_present() {
        eprintln!("skipped: clang and swiftc are not installed");
        return;
    }
    stage_runtime();
    let dir = tempfile::tempdir().unwrap();
    let app = dir.path().join("Bounce Ball.app");
    export_native(BOUNCE, &app, &toolchain()).unwrap_or_else(|e| panic!("{e:?}"));
    let exe = app.join("Contents/MacOS/Bounce Ball");
    assert!(exe.is_file());
    let verified = Command::new("/usr/bin/codesign")
        .args(["--verify", "--strict"])
        .arg(&app)
        .status()
        .unwrap();
    assert!(verified.success());
    let ran = headless(&exe);
    assert!(
        ran.status.success(),
        "{}",
        String::from_utf8_lossy(&ran.stderr)
    );
    assert!(String::from_utf8_lossy(&ran.stdout).contains("circle"));
}

#[test]
fn a_run_once_program_is_refused_for_the_player_to_take() {
    if !toolchain_present() {
        eprintln!("skipped: clang and swiftc are not installed");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let app = dir.path().join("Spiral.app");
    assert_eq!(
        export_native(SPIRAL, &app, &toolchain()),
        Err(NativeExportError::NotInteractive)
    );
    assert!(!app.exists());
}

#[test]
fn a_program_with_errors_fails_with_the_checker_message() {
    let dir = tempfile::tempdir().unwrap();
    let app = dir.path().join("Broken.app");
    let Err(NativeExportError::Failed(message)) = export_native("forward(", &app, &toolchain())
    else {
        panic!("a program that does not compile cannot export");
    };
    assert!(!message.is_empty());
    assert!(!app.exists());
}
