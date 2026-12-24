//! `check`, `run`, `run --interpret` and every kind of `build` read a program the same way: they
//! agree on its host and print the same warnings. The native tests skip without clang, the board
//! tests without `llc`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn goat(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_goat"))
        .args(args)
        .output()
        .expect("run goat")
}

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn clang_present() -> bool {
    let named = std::env::var("GOAT_CLANG").unwrap_or_else(|_| "clang".to_string());
    Command::new(named)
        .arg("--version")
        .output()
        .is_ok_and(|out| out.status.success())
}

fn llc_present() -> bool {
    goat_cli::board_build::find_llc().is_ok()
}

fn write(dir: &Path, source: &str) -> String {
    let path = dir.join("p.goat");
    fs::write(&path, source).unwrap();
    path.to_str().unwrap().to_string()
}

fn examples(folder: &str) -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../examples")
        .join(folder);
    fs::read_dir(dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|x| x == "goat"))
        .collect()
}

const REPLACES_LENGTH: &str = "length = program(x) do 7 done\nprint(length(1))";

const WARNING: &str = "`length` replaces the built-in `length`";

const CANVAS: &str = "init = {n: 1}
update = program(m, event) do match event do Frame(dt) then m else m done done
draw = program(m) do [Dot({x: 0, y: 0, r: 5, fill: \"red\"})] done
";

const CANVAS_MESSAGE: &str = "is a canvas program, and canvas programs can't be built for a board";

/// The warnings `check` prints for `file`, which must pass.
fn warnings_of_check(file: &str) -> String {
    let out = goat(&["check", file]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert!(stderr(&out).contains(WARNING), "{}", stderr(&out));
    stderr(&out)
}

/// `build` with `flags` succeeds and prints `check`'s warnings before saying what it wrote.
fn assert_build_warns_as_check_does(flags: &[&str]) {
    let dir = tempfile::tempdir().unwrap();
    let file = write(dir.path(), REPLACES_LENGTH);
    let warnings = warnings_of_check(&file);
    let out = dir.path().join("out");
    let out = out.to_str().unwrap();
    let built = goat(&[&["build", &file, "-o", out], flags].concat());
    assert_eq!(built.status.code(), Some(0), "{}", stderr(&built));
    assert_eq!(stdout(&built), "");
    assert_eq!(stderr(&built), format!("{warnings}goat: wrote {out}\n"));
}

#[test]
fn build_wasm_warns_as_check_does() {
    assert_build_warns_as_check_does(&["--wasm"]);
    assert_build_warns_as_check_does(&["--wasm", "--target", "embedded", "--board", "c6"]);
}

#[test]
fn a_native_build_warns_as_check_does() {
    if clang_present() {
        assert_build_warns_as_check_does(&[]);
    }
}

#[test]
fn a_board_build_warns_as_check_does() {
    if llc_present() {
        for board in ["c3", "c6", "rp2040"] {
            assert_build_warns_as_check_does(&["--target", "embedded", "--board", board]);
        }
    }
}

#[test]
fn run_and_the_interpreter_warn_as_check_does() {
    let dir = tempfile::tempdir().unwrap();
    let file = write(dir.path(), REPLACES_LENGTH);
    let warnings = warnings_of_check(&file);
    for flags in [&[][..], &["--interpret"]] {
        let out = goat(&[&["run", &file], flags].concat());
        assert_eq!(out.status.code(), Some(0), "{flags:?}");
        assert_eq!(stdout(&out), "7\n", "{flags:?}");
        assert_eq!(stderr(&out), warnings, "{flags:?}");
    }
}

#[test]
fn the_interpreter_reports_errors_as_check_does() {
    let dir = tempfile::tempdir().unwrap();
    let file = write(dir.path(), "1 + true");
    let checked = goat(&["check", &file]);
    let interpreted = goat(&["run", &file, "--interpret"]);
    assert_eq!(interpreted.status.code(), Some(1));
    assert_eq!(stdout(&interpreted), "");
    assert_eq!(stderr(&interpreted), stderr(&checked));
}

#[test]
fn check_passes_every_canvas_and_bench_example() {
    let programs = [examples("canvas"), examples("bench")].concat();
    assert!(programs.len() >= 7, "{programs:?}");
    for path in programs {
        let out = goat(&["check", path.to_str().unwrap()]);
        assert_eq!(out.status.code(), Some(0), "{path:?}: {}", stderr(&out));
        assert!(!stdout(&out).is_empty(), "{path:?}");
        assert!(
            stderr(&out).is_empty() || stderr(&out).starts_with("warning in "),
            "{path:?}: {}",
            stderr(&out)
        );
    }
}

#[test]
fn check_takes_the_host_flags_on_either_side_of_the_file() {
    let dir = tempfile::tempdir().unwrap();
    let file = write(dir.path(), CANVAS);
    for args in [
        &["check", &file][..],
        &["check", &file, "--canvas"],
        &["check", "--canvas", &file],
    ] {
        let out = goat(args);
        assert_eq!(out.status.code(), Some(0), "{args:?}: {}", stderr(&out));
        assert_eq!(stderr(&out), "", "{args:?}");
    }
    let turtle = goat(&["check", "--turtle", &file]);
    assert_eq!(turtle.status.code(), Some(1));
    assert_eq!(stdout(&turtle), "");
    assert!(
        stderr(&turtle).contains("unknown tag `Frame`"),
        "{}",
        stderr(&turtle)
    );
    let both = goat(&["check", &file, "--turtle", "--canvas"]);
    assert_eq!(both.status.code(), Some(1));
    assert_eq!(
        stderr(&both),
        "goat: --turtle and --canvas conflict: pick one\n"
    );
}

#[test]
fn check_rejects_a_program_of_both_vocabularies_as_run_does() {
    let dir = tempfile::tempdir().unwrap();
    let file = write(dir.path(), "forward(10); Dot");
    let checked = goat(&["check", &file]);
    let ran = goat(&["run", &file]);
    assert_eq!(checked.status.code(), Some(1));
    assert_eq!(stdout(&checked), "");
    assert_eq!(stderr(&checked), stderr(&ran));
}

#[test]
fn check_without_a_file_says_how_to_use_it() {
    let out = goat(&["check", "--canvas"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(
        stderr(&out).contains("usage: goat check"),
        "{}",
        stderr(&out)
    );
}

#[test]
fn build_wasm_writes_a_canvas_module() {
    let dir = tempfile::tempdir().unwrap();
    let file = write(dir.path(), CANVAS);
    let out = dir.path().join("p.wasm");
    let out = out.to_str().unwrap();
    let built = goat(&["build", "--wasm", &file, "-o", out]);
    assert_eq!(built.status.code(), Some(0), "{}", stderr(&built));
    assert_eq!(stdout(&built), "");
    assert_eq!(stderr(&built), format!("goat: wrote {out}\n"));
    assert!(fs::read(out).unwrap().starts_with(b"\0asm"));
}

#[test]
fn a_board_build_says_it_cannot_take_a_canvas_program() {
    let dir = tempfile::tempdir().unwrap();
    let file = write(dir.path(), CANVAS);
    let out = dir.path().join("p.o");
    for flags in [
        &["--target", "embedded", "--board", "c3"][..],
        &["--target", "embedded", "--board", "rp2040"],
        &["--wasm", "--target", "embedded", "--board", "c6"],
        &["--wasm", "--target", "embedded"],
    ] {
        let built = goat(&[&["build", &file, "-o", out.to_str().unwrap()], flags].concat());
        assert_eq!(built.status.code(), Some(1), "{flags:?}");
        assert_eq!(stdout(&built), "", "{flags:?}");
        assert!(
            stderr(&built).contains(CANVAS_MESSAGE),
            "{}",
            stderr(&built)
        );
        assert!(!stderr(&built).contains("unknown"), "{}", stderr(&built));
        assert!(!out.exists(), "{flags:?}");
    }
}

#[test]
fn a_board_still_takes_a_turtle_program_that_spells_a_canvas_name() {
    let dir = tempfile::tempdir().unwrap();
    let file = write(dir.path(), "p = {Label: 1}\nforward(p.Label)");
    let out = dir.path().join("p.wasm");
    let built = goat(&[
        "build",
        "--wasm",
        &file,
        "-o",
        out.to_str().unwrap(),
        "--target",
        "embedded",
        "--board",
        "c3",
    ]);
    assert_eq!(built.status.code(), Some(0), "{}", stderr(&built));
}

#[cfg(target_os = "macos")]
#[test]
fn a_native_build_takes_a_canvas_program() {
    if !clang_present() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let file = write(dir.path(), CANVAS);
    let out = dir.path().join("p");
    let out = out.to_str().unwrap();
    let built = goat(&["build", &file, "-o", out]);
    assert_eq!(built.status.code(), Some(0), "{}", stderr(&built));
    assert_eq!(stdout(&built), "");
    assert_eq!(stderr(&built), format!("goat: wrote {out}\n"));
}

#[test]
fn check_run_and_build_refuse_a_turtle_command_in_a_window_program() {
    let dir = tempfile::tempdir().unwrap();
    let file = write(
        dir.path(),
        "forward(1);\ninit = {n: 1}\nupdate = program(m, e) do m done\ndraw = program(m) do [] done\n",
    );
    let out = dir.path().join("out");
    let out = out.to_str().unwrap();
    let checked = goat(&["check", &file]);
    assert_eq!(checked.status.code(), Some(1), "{}", stderr(&checked));
    assert!(
        stderr(&checked).contains("`forward` is a turtle command"),
        "{}",
        stderr(&checked)
    );
    for args in [vec!["run", &file], vec!["build", &file, "-o", out]] {
        let refused = goat(&args);
        assert_eq!(refused.status.code(), Some(1), "{args:?}");
        assert_eq!(stderr(&refused), stderr(&checked), "{args:?}");
    }
    assert!(!Path::new(out).exists());
}
