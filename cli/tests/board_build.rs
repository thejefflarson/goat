//! `goat build --target embedded --board c3|c6|rp2040`: a program becomes a
//! RISC-V or Thumb-1 object a board's firmware links (ADR 0042). The build needs
//! `llc` with the RISC-V and ARM targets (`rustup component add llvm-tools`); the tests that run it skip
//! when none is installed.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const GOAT: &str = env!("CARGO_BIN_EXE_goat");
const EM_RISCV: u16 = 243;
const EM_ARM: u16 = 40;
const ELFCLASS32: u8 = 1;

fn goat(args: &[&str]) -> Output {
    Command::new(GOAT).args(args).output().expect("run goat")
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn llc_present() -> bool {
    goat_cli::board_build::find_llc().is_ok()
}

fn build(dir: &Path, board: &str, source: &str) -> Result<Vec<u8>, String> {
    let program = dir.join("program.goat");
    std::fs::write(&program, source).unwrap();
    let object: PathBuf = dir.join(format!("program_{board}.o"));
    let out = goat(&[
        "build",
        "--target",
        "embedded",
        "--board",
        board,
        program.to_str().unwrap(),
        "-o",
        object.to_str().unwrap(),
    ]);
    if !out.status.success() {
        return Err(stderr(&out));
    }
    Ok(std::fs::read(object).unwrap())
}

fn assert_riscv32_object(bytes: &[u8]) {
    assert_eq!(&bytes[..4], b"\x7fELF");
    assert_eq!(bytes[4], ELFCLASS32);
    assert_eq!(u16::from_le_bytes([bytes[18], bytes[19]]), EM_RISCV);
    assert!(
        bytes.windows(9).any(|w| w == b"goat_main"),
        "the object exports goat_main"
    );
}

const BLINK: &str = include_str!("../../examples/blink.goat");

#[test]
fn blink_builds_to_a_riscv32_object_for_both_esp32_chips() {
    if !llc_present() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    for board in ["c3", "c6"] {
        assert_riscv32_object(&build(dir.path(), board, BLINK).unwrap());
    }
}

#[test]
fn every_embedded_example_builds_natively_for_the_c3() {
    if !llc_present() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let mut built = 0;
    let examples = std::fs::read_dir("../examples").unwrap();
    for path in examples.map(|e| e.unwrap().path()) {
        if path.extension().is_none_or(|x| x != "goat") {
            continue;
        }
        let source = std::fs::read_to_string(&path).unwrap();
        let wasm = goat(&[
            "build",
            "--wasm",
            "--target",
            "embedded",
            "--board",
            "c3",
            path.to_str().unwrap(),
            "-o",
            dir.path().join("x.wasm").to_str().unwrap(),
        ]);
        if !wasm.status.success() {
            continue;
        }
        let object = build(dir.path(), "c3", &source)
            .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        assert_riscv32_object(&object);
        built += 1;
    }
    assert!(built >= 20, "{built} examples built");
}

#[test]
fn a_tail_call_that_is_not_a_loop_still_builds() {
    if !llc_present() {
        return;
    }
    let source = "bounce = program(f, n) do if n < 1 then 0 else f(n - 1) done done\n\
                  go = program(n) do bounce(program(m) do go(m) done, n) done\n\
                  go(10)";
    let dir = tempfile::tempdir().unwrap();
    assert_riscv32_object(&build(dir.path(), "c3", source).unwrap());
}

#[test]
fn blink_builds_to_a_thumb_object_for_the_rp2040() {
    if !llc_present() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let object = build(dir.path(), "rp2040", BLINK).unwrap();
    assert_eq!(&object[..4], b"\x7fELF");
    assert_eq!(object[4], ELFCLASS32);
    assert_eq!(u16::from_le_bytes([object[18], object[19]]), EM_ARM);
    assert!(object.windows(9).any(|w| w == b"goat_main"));
}

#[test]
fn a_closure_tail_call_builds_for_the_rp2040() {
    if !llc_present() {
        return;
    }
    let source = "bounce = program(f, n) do if n < 1 then 0 else f(n - 1) done done\n\
                  go = program(n) do bounce(program(m) do go(m) done, n) done\n\
                  go(10)";
    let dir = tempfile::tempdir().unwrap();
    build(dir.path(), "rp2040", source).unwrap();
}

#[test]
fn an_embedded_build_needs_a_board_or_wasm() {
    let out = goat(&["build", "--target", "embedded", "/dev/null"]);
    assert!(!out.status.success());
    assert!(stderr(&out).contains("--board"), "{}", stderr(&out));
}

#[test]
fn a_type_error_is_reported_before_llc_runs() {
    let dir = tempfile::tempdir().unwrap();
    let error = build(dir.path(), "c3", "1 + true").unwrap_err();
    assert!(error.contains("error(s)"), "{error}");
}

#[test]
fn an_event_program_exports_a_table_in_place_of_goat_main() {
    if !llc_present() {
        return;
    }
    let source = include_str!("../../examples/board/button_counter.goat");
    let dir = tempfile::tempdir().unwrap();
    for board in ["c3", "c6", "rp2040"] {
        let object = build(dir.path(), board, source).unwrap();
        let names = |name: &str| object.windows(name.len()).any(|w| w == name.as_bytes());
        assert!(names("\0goat_board_app\0"), "{board}");
        assert!(!names("\0goat_main\0"), "{board}");
    }
}
