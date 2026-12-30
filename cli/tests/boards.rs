//! Per-board embedded builds (ADR 0029): every example compiled for each board
//! validates host-side, and its memory is a fixed arena of whole 64 KiB pages
//! that fits the board's budget. No board is involved.

use goat::{EmbeddedLimits, HostInterface};
use goat_abi::imports::Val;
use goat_cli::board_build::BoardTarget;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use wasmtime::{Engine, ExternType, Module, ValType};

const PAGE: u64 = 65536;

const BOARDS: [(&str, EmbeddedLimits); 3] = [
    ("c6", EmbeddedLimits::C6),
    ("c3", EmbeddedLimits::C3),
    ("rp2040", EmbeddedLimits::RP2040),
];

fn examples() -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples");
    let mut files: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "goat"))
        .collect();
    files.sort();
    files
}

fn example(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../examples")
        .join(name)
}

/// The module's (minimum, maximum) memory pages, after validating it.
fn memory_pages(wasm: &[u8]) -> (u64, Option<u64>) {
    let module = Module::new(&Engine::default(), wasm).expect("module validates");
    let export = module.exports().find(|e| e.name() == "memory").unwrap();
    let ExternType::Memory(ty) = export.ty() else {
        panic!("memory is a memory");
    };
    (ty.minimum(), ty.maximum())
}

fn budget_pages(limits: EmbeddedLimits) -> u64 {
    u64::from(limits.heap_bytes).div_ceil(PAGE)
}

#[test]
fn presets_are_whole_pages_of_arena() {
    for (name, limits) in BOARDS {
        let total = u64::from(limits.heap_bytes) + (8 << 10);
        assert_eq!(total % PAGE, 0, "{name}");
    }
    assert_eq!(budget_pages(EmbeddedLimits::C6), 4);
    assert_eq!(budget_pages(EmbeddedLimits::C3), 2);
    assert_eq!(budget_pages(EmbeddedLimits::RP2040), 2);
}

#[test]
fn every_example_builds_for_every_board_within_its_budget() {
    let mut built = 0;
    for path in examples() {
        let source = fs::read_to_string(&path).unwrap();
        let host = HostInterface::of(goat::HostKind::Turtle);
        if goat::compile(&source, goat::Target::Wasm(goat::Profile::Embedded), &host)
            .map(|c| (c.code, c.warnings))
            .is_err()
        {
            continue;
        }
        for (name, limits) in BOARDS {
            let (wasm, _) = goat::compile(&source, goat::Target::Embedded(limits), &host)
                .map(|c| (c.code, c.warnings))
                .unwrap_or_else(|e| panic!("{} for {name}: {e:?}", path.display()));
            let (min, max) = memory_pages(&wasm);
            assert_eq!(max, Some(min), "{} for {name}", path.display());
            assert!(
                min <= budget_pages(limits),
                "{} for {name}: {min} pages",
                path.display()
            );
        }
        built += 1;
    }
    assert!(built >= 10, "only {built} examples build for embedded");
}

#[test]
fn the_board_flag_sizes_the_module() {
    let dir = tempfile::tempdir().unwrap();
    let src = dir.path().join("p.goat");
    fs::write(&src, "print(1 + 2)").unwrap();
    for (name, limits) in BOARDS {
        let out = dir.path().join(format!("{name}.wasm"));
        let status = Command::new(env!("CARGO_BIN_EXE_goat"))
            .args([
                "build",
                "--wasm",
                src.to_str().unwrap(),
                "--target",
                "embedded",
            ])
            .args(["--board", name, "-o", out.to_str().unwrap()])
            .output()
            .unwrap();
        assert!(status.status.success(), "{name}");
        let (min, max) = memory_pages(&fs::read(out).unwrap());
        assert_eq!(max, Some(min), "{name}");
        assert_eq!(min, budget_pages(limits), "{name}");
    }
}

#[test]
fn a_board_needs_the_embedded_target() {
    let dir = tempfile::tempdir().unwrap();
    let src = dir.path().join("p.goat");
    fs::write(&src, "1").unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_goat"))
        .args(["build", "--wasm", src.to_str().unwrap(), "--board", "c6"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("--board needs --target embedded"));

    let out = Command::new(env!("CARGO_BIN_EXE_goat"))
        .args([
            "build",
            "--wasm",
            src.to_str().unwrap(),
            "--target",
            "embedded",
        ])
        .args(["--board", "esp8266"])
        .output()
        .unwrap();
    assert!(String::from_utf8_lossy(&out.stderr).contains("--board takes c6, c3 or rp2040"));
}

/// What the unrestricted module imports that the board's table does not register.
fn missing_imports(wasm: &[u8], board: &BoardTarget) -> Vec<String> {
    let module = Module::new(&Engine::default(), wasm).expect("module validates");
    module
        .imports()
        .filter(|import| {
            let ExternType::Func(ty) = import.ty() else {
                return true;
            };
            !board.natives().any(|native| {
                native.module() == import.module()
                    && native.name() == import.name()
                    && ty.params().map(letter).eq(native.params().iter().copied())
                    && ty.results().map(letter).eq(native.result())
            })
        })
        .map(|import| format!("{}.{}", import.module(), import.name()))
        .collect()
}

fn letter(ty: ValType) -> Val {
    match ty {
        ValType::I32 => Val::I32,
        ValType::I64 => Val::I64,
        ValType::F64 => Val::F64,
        other => panic!("{other} crosses no board boundary"),
    }
}

fn build_wasm(source: &Path, out: &Path, board: Option<&str>) -> Output {
    let mut goat = Command::new(env!("CARGO_BIN_EXE_goat"));
    goat.args(["build", "--wasm", "--target", "embedded"])
        .arg(source)
        .arg("-o")
        .arg(out);
    if let Some(board) = board {
        goat.args(["--board", board]);
    }
    goat.output().unwrap()
}

#[test]
fn a_board_refuses_exactly_the_examples_that_use_what_it_lacks() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("p.wasm");
    let (mut accepted, mut refused) = (0, 0);
    for path in examples().into_iter().chain([
        example("board/button_counter.goat"),
        example("board/rainbow.goat"),
    ]) {
        if !build_wasm(&path, &out, None).status.success() {
            continue;
        }
        let unrestricted = fs::read(&out).unwrap();
        for (name, _) in BOARDS {
            let board = BoardTarget::named(name).unwrap();
            let missing = missing_imports(&unrestricted, &board);
            let built = build_wasm(&path, &out, Some(name));
            let stderr = String::from_utf8_lossy(&built.stderr);
            assert_eq!(
                built.status.success(),
                missing.is_empty(),
                "{} for {name}, missing {missing:?}: {stderr}",
                path.display()
            );
            if built.status.success() {
                assert_eq!(
                    missing_imports(&fs::read(&out).unwrap(), &board),
                    Vec::<String>::new()
                );
                accepted += 1;
            } else {
                assert!(stderr.contains("this board has no `"), "{stderr}");
                refused += 1;
            }
        }
    }
    assert!(accepted >= 60, "only {accepted} builds accepted");
    assert!(refused >= 9, "only {refused} builds refused");
}

#[test]
fn check_and_both_builds_refuse_a_turtle_call_on_every_board() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("p.o");
    let spiral = example("spiral.goat");
    let goat = |args: &[&str]| {
        let run = Command::new(env!("CARGO_BIN_EXE_goat"))
            .args(args)
            .arg(&spiral)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        (
            run.status.success(),
            String::from_utf8_lossy(&run.stderr).into_owned(),
        )
    };
    for (name, _) in BOARDS {
        for args in [
            &["build", "--target", "embedded", "--board", name][..],
            &["build", "--wasm", "--target", "embedded", "--board", name],
        ] {
            let (ok, stderr) = goat(args);
            assert!(!ok, "{args:?}");
            assert!(stderr.contains("this board has no `forward`"), "{stderr}");
        }
        let checked = Command::new(env!("CARGO_BIN_EXE_goat"))
            .args(["check", "--board", name])
            .arg(&spiral)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&checked.stderr);
        assert!(stderr.contains("this board has no `forward`"), "{stderr}");
    }
    let (ok, stderr) = goat(&["build", "--wasm", "--target", "embedded"]);
    assert!(ok, "{stderr}");
}
