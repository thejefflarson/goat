//! `goat build`: a program becomes a standalone executable whose output
//! matches `goat run`'s. Skips when clang is not installed.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const GOAT: &str = env!("CARGO_BIN_EXE_goat");
const SPIRAL: &str = "../examples/spiral.goat";

fn goat(args: &[&str]) -> Output {
    Command::new(GOAT).args(args).output().expect("run goat")
}

fn clang_present() -> bool {
    let named = std::env::var("GOAT_CLANG").unwrap_or_else(|_| "clang".to_string());
    Command::new(named)
        .arg("--version")
        .output()
        .is_ok_and(|out| out.status.success())
}

fn build_native(dir: &Path, name: &str, source: &str) -> Result<PathBuf, String> {
    build_native_with(dir, name, source, &[])
}

fn build_native_with(
    dir: &Path,
    name: &str,
    source: &str,
    flags: &[&str],
) -> Result<PathBuf, String> {
    let program = dir.join(format!("{name}.goat"));
    std::fs::write(&program, source).unwrap();
    let exe = dir.join(name);
    let out = Command::new(GOAT)
        .arg("build")
        .args(flags)
        .arg(&program)
        .arg("-o")
        .arg(&exe)
        .env_remove("GOAT_NATIVE_LIB")
        .output()
        .expect("run goat");
    if out.status.success() {
        Ok(exe)
    } else {
        Err(String::from_utf8_lossy(&out.stderr).into_owned())
    }
}

macro_rules! needs_clang {
    () => {
        if !clang_present() {
            eprintln!("skipped: clang is not installed");
            return;
        }
    };
}

#[test]
fn the_spiral_binary_writes_the_svg_goat_run_writes() {
    needs_clang!();
    let dir = tempfile::tempdir().unwrap();
    let source = std::fs::read_to_string(SPIRAL).unwrap();
    let exe = build_native(dir.path(), "spiral", &source).unwrap_or_else(|e| panic!("{e}"));
    let (native_svg, wasm_svg) = (dir.path().join("native.svg"), dir.path().join("wasm.svg"));
    let ran = Command::new(&exe)
        .arg("-o")
        .arg(&native_svg)
        .output()
        .unwrap();
    assert!(
        ran.status.success(),
        "{}",
        String::from_utf8_lossy(&ran.stderr)
    );
    let reference = goat(&["run", SPIRAL, "-o", wasm_svg.to_str().unwrap()]);
    assert!(reference.status.success());
    let (native, wasm) = (
        std::fs::read(&native_svg).unwrap(),
        std::fs::read(&wasm_svg).unwrap(),
    );
    assert!(!native.is_empty());
    assert_eq!(native, wasm);
}

#[test]
fn a_binary_prints_to_stdout() {
    needs_clang!();
    let dir = tempfile::tempdir().unwrap();
    let source = "print(\"hello\");\nprint(2.5);\nprint(true)";
    let exe = build_native(dir.path(), "hello", source).unwrap_or_else(|e| panic!("{e}"));
    let ran = Command::new(exe).output().unwrap();
    assert!(ran.status.success());
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "hello\n2.5\ntrue\n");
}

#[test]
fn a_binary_prints_a_final_value_of_any_type_like_print() {
    needs_clang!();
    let dir = tempfile::tempdir().unwrap();
    let cases = [
        ("{a: 1, b: true}", "{a: 1, b: true}\n"),
        ("[1, 2, 3]", "[1, 2, 3]\n"),
        ("\"hello\"", "hello\n"),
        ("tag Hit(Number)\nHit(2)", "Hit(2)\n"),
        ("program(x) do x done", "<function>\n"),
        ("print(1)", "1\n"),
    ];
    for (i, (source, expected)) in cases.into_iter().enumerate() {
        let exe = build_native(dir.path(), &format!("final{i}"), source)
            .unwrap_or_else(|e| panic!("{e}"));
        let ran = Command::new(exe).output().unwrap();
        assert!(ran.status.success());
        assert_eq!(String::from_utf8_lossy(&ran.stdout), expected, "{source}");
    }
}

#[test]
fn a_trap_prints_goat_runs_message_and_exits_non_zero() {
    needs_clang!();
    let dir = tempfile::tempdir().unwrap();
    for (source, message) in [
        ("print(1);\nprint(5 // 0)", "trap: 2:7: division by zero"),
        (
            "print(1);\ntrap(join_text(\"né \", \"goat\"))",
            "trap: 2:1: né goat",
        ),
    ] {
        let exe = build_native(dir.path(), "trap", source).unwrap_or_else(|e| panic!("{e}"));
        let native = Command::new(exe).output().unwrap();
        let reference = goat(&["run", dir.path().join("trap.goat").to_str().unwrap()]);
        assert!(!native.status.success());
        assert_eq!(native.stdout, reference.stdout);
        assert_eq!(native.stderr, reference.stderr);
        assert!(String::from_utf8_lossy(&native.stderr).contains(message));
    }
}

#[cfg(not(target_os = "macos"))]
#[test]
fn an_interactive_program_is_refused_where_there_is_no_window_host() {
    needs_clang!();
    let dir = tempfile::tempdir().unwrap();
    let source = std::fs::read_to_string("../examples/interactive.goat").unwrap();
    let error = build_native(dir.path(), "interactive", &source).unwrap_err();
    assert!(
        error.contains("does not support interactive programs") && error.contains("macOS"),
        "{error}"
    );
}

#[test]
fn build_native_reads_the_vocabulary_from_the_program_and_obeys_the_flags() {
    let dir = tempfile::tempdir().unwrap();
    let both =
        "forward(10)\nupdate = program(m, e) do match e do Frame(d) then m else m done done\n";
    let ambiguous = build_native(dir.path(), "both", both).unwrap_err();
    assert!(
        ambiguous.contains("`forward`") && ambiguous.contains("`Frame`"),
        "{ambiguous}"
    );
    assert!(ambiguous.contains("--turtle or --canvas"), "{ambiguous}");

    let canvas = std::fs::read_to_string("../examples/canvas/sky.goat").unwrap();
    let forced = build_native_with(dir.path(), "sky", &canvas, &["--turtle"]).unwrap_err();
    assert!(forced.contains("error(s)"), "{forced}");
}

#[test]
fn a_task_nobody_hears_fail_is_reported_once() {
    needs_clang!();
    let dir = tempfile::tempdir().unwrap();
    let source = "always = program() do true done
fail = program(why) do spawn(program() do if always() then trap(why) else 1 done done) done
fail(\"dropped\");
for i from 1 to 3 do ignored = spawn(program() do 1 done).receive() done;
print(\"maybe\")
";
    let exe = build_native(dir.path(), "dropped", source).unwrap_or_else(|e| panic!("{e}"));
    for _ in 0..30 {
        let out = Command::new(&exe).output().unwrap();
        let said = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{said}");
        assert_eq!(said.matches("dropped").count(), 1, "{said}");
    }
}

#[cfg(not(target_os = "macos"))]
#[test]
fn an_app_is_refused_off_macos() {
    needs_clang!();
    let dir = tempfile::tempdir().unwrap();
    let out = Command::new(GOAT)
        .args(["build", SPIRAL, "-o"])
        .arg(dir.path().join("Spiral.app"))
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("macOS only"));
}

/// The AppKit window host (macOS only). Every test runs the binary with
/// `--headless`, which needs no display: the program runs and its pictures are
/// decoded as the window would draw them.
#[cfg(target_os = "macos")]
mod window_host {
    use super::*;

    const BOUNCE: &str = include_str!("../../examples/canvas/bounce.goat");
    const CATCH: &str = include_str!("../../examples/canvas/catch.goat");

    fn canvas(dir: &Path, name: &str, source: &str) -> PathBuf {
        build_native(dir, name, source).unwrap_or_else(|e| panic!("{e}"))
    }

    /// The numbers of the first line of `picture` that starts with `shape`.
    fn numbers(picture: &str, shape: &str) -> Vec<f64> {
        let line = picture
            .lines()
            .find(|line| line.starts_with(shape))
            .unwrap_or_else(|| panic!("no {shape} in\n{picture}"));
        line.split_whitespace()
            .skip(1)
            .filter_map(|word| word.parse().ok())
            .collect()
    }

    fn headless(exe: &Path, args: &[&str]) -> Output {
        Command::new(exe)
            .arg("--headless")
            .args(args)
            .output()
            .unwrap()
    }

    #[test]
    fn a_canvas_program_links_and_animates() {
        needs_clang!();
        let dir = tempfile::tempdir().unwrap();
        let exe = canvas(dir.path(), "bounce", BOUNCE);
        let ran = headless(&exe, &["20"]);
        assert!(
            ran.status.success(),
            "{}",
            String::from_utf8_lossy(&ran.stderr)
        );
        let picture = String::from_utf8_lossy(&ran.stdout);
        let ball = numbers(&picture, "circle");
        assert!(
            ball[0] > 40.0 && ball[0] < 380.0,
            "the ball moved from x = 40: {ball:?}"
        );
        assert_eq!(numbers(&picture, "rect"), [0.0, 290.0, 400.0, 10.0]);
    }

    #[test]
    fn keys_reach_the_program() {
        needs_clang!();
        let dir = tempfile::tempdir().unwrap();
        let exe = canvas(dir.path(), "catch", CATCH);
        let still = headless(&exe, &["2"]);
        let moved = headless(&exe, &["2", "--key", "ArrowLeft", "--key", "ArrowLeft"]);
        assert_eq!(
            numbers(&String::from_utf8_lossy(&still.stdout), "rect")[0],
            160.0
        );
        assert_eq!(
            numbers(&String::from_utf8_lossy(&moved.stdout), "rect")[0],
            120.0
        );
    }

    /// The task waits for a message the key press sends, so it can only answer from a thread of
    /// its own, handed through the host's `goat_program`.
    #[test]
    fn a_task_runs_on_a_thread_in_the_window_host() {
        needs_clang!();
        let dir = tempfile::tempdir().unwrap();
        let source = "start = program(inbox) do\n  {inbox: inbox, job: spawn(program() do inbox.receive() * 2 done), answer: None}\ndone\n\
                      init = start(channel())\n\
                      update = program(model, event) do\n  match event do\n    KeyPress(key) then\n      model.inbox.send(21);\n      model\n    Frame(dt) then {inbox: model.inbox, job: model.job, answer: model.job.try_receive()}\n    else model\n  done\ndone\n\
                      draw = program(model) do\n  match model.answer do\n    Some(n) then [Dot({x: unwrap(n), y: 10, r: 5, fill: \"red\"})]\n    None then [Dot({x: 10, y: 10, r: 5, fill: \"red\"})]\n  done\ndone\n";
        let exe = canvas(dir.path(), "waits", source);
        let ran = headless(&exe, &["60", "--key", "a"]);
        assert!(
            ran.status.success(),
            "{}",
            String::from_utf8_lossy(&ran.stderr)
        );
        let picture = String::from_utf8_lossy(&ran.stdout);
        assert_eq!(numbers(&picture, "circle")[0], 42.0, "{picture}");
    }

    #[test]
    fn a_trap_shows_goats_message() {
        needs_clang!();
        let dir = tempfile::tempdir().unwrap();
        let source = "init = {n: 0}\n\
                      update = program(model, event) do\n  match event do\n    Frame(dt) then {n: 5 // 0}\n    else model\n  done\ndone\n\
                      draw = program(model) do [Dot({x: 10, y: 10, r: 5, fill: \"red\"})] done\n";
        let exe = canvas(dir.path(), "traps", source);
        let ran = headless(&exe, &["50"]);
        assert_eq!(ran.status.code(), Some(1));
        let stderr = String::from_utf8_lossy(&ran.stderr);
        assert!(
            stderr.contains("trap: 4:") && stderr.contains("division by zero"),
            "{stderr}"
        );
    }

    #[test]
    fn a_spinning_program_runs_until_its_process_is_ended() {
        needs_clang!();
        let dir = tempfile::tempdir().unwrap();
        let source = "init = {n: 0}\n\
                      spin = program(n, model) do if n < 0 then model else spin(n + 1, model) done done\n\
                      update = program(model, event) do\n  match event do\n    Frame(dt) then spin(0, model)\n    else model\n  done\ndone\n\
                      draw = program(model) do [Dot({x: 10, y: 10, r: 5, fill: \"red\"})] done\n";
        let exe = canvas(dir.path(), "spins", source);
        let mut running = Command::new(&exe)
            .args(["--headless", "50"])
            .spawn()
            .unwrap();
        std::thread::sleep(std::time::Duration::from_secs(2));
        let ended_itself = running.try_wait().unwrap();
        running.kill().unwrap();
        running.wait().unwrap();
        assert_eq!(ended_itself, None);
    }

    #[test]
    fn a_turtle_interactive_program_links_too() {
        needs_clang!();
        let dir = tempfile::tempdir().unwrap();
        let source = std::fs::read_to_string("../examples/interactive.goat").unwrap();
        let exe =
            build_native(dir.path(), "interactive", &source).unwrap_or_else(|e| panic!("{e}"));
        let ran = headless(&exe, &["3", "--key", "ArrowRight"]);
        assert!(
            ran.status.success(),
            "{}",
            String::from_utf8_lossy(&ran.stderr)
        );
        assert_eq!(
            numbers(&String::from_utf8_lossy(&ran.stdout), "line"),
            [0.0, 0.0, 10.0, 0.0]
        );
    }

    fn codesign_present() -> bool {
        Path::new("/usr/bin/codesign").is_file()
    }

    fn build_app(dir: &Path, source_file: &str, app: &str) -> Output {
        Command::new(GOAT)
            .args(["build", source_file, "-o"])
            .arg(dir.join(app))
            .env_remove("GOAT_NATIVE_LIB")
            .output()
            .unwrap()
    }

    #[test]
    fn an_app_bundle_has_the_layout_the_plist_and_a_valid_signature() {
        needs_clang!();
        if !codesign_present() {
            eprintln!("skipped: codesign is not installed");
            return;
        }
        let dir = tempfile::tempdir().unwrap();
        let built = build_app(
            dir.path(),
            "../examples/canvas/bounce.goat",
            "Bounce Ball.app",
        );
        assert!(
            built.status.success(),
            "{}",
            String::from_utf8_lossy(&built.stderr)
        );
        let app = dir.path().join("Bounce Ball.app");
        let exe = app.join("Contents/MacOS/Bounce Ball");
        assert!(exe.is_file());
        let icon = std::fs::read(app.join("Contents/Resources/AppIcon.icns")).unwrap();
        assert_eq!(&icon[..4], b"icns");

        let plist = app.join("Contents/Info.plist");
        assert!(
            Command::new("/usr/bin/plutil")
                .arg("-lint")
                .arg(&plist)
                .output()
                .unwrap()
                .status
                .success()
        );
        let key = |key: &str| {
            let out = Command::new("/usr/bin/plutil")
                .args(["-extract", key, "raw", "-o", "-"])
                .arg(&plist)
                .output()
                .unwrap();
            assert!(out.status.success(), "{key} is missing");
            String::from_utf8(out.stdout)
                .unwrap()
                .trim_end()
                .to_string()
        };
        for (name, value) in [
            ("CFBundleExecutable", "Bounce Ball"),
            ("CFBundleIdentifier", "local.goat.bounce-ball"),
            ("CFBundleName", "Bounce Ball"),
            ("CFBundleDisplayName", "Bounce Ball"),
            ("CFBundlePackageType", "APPL"),
            ("CFBundleIconFile", "AppIcon"),
            ("LSMinimumSystemVersion", "13.0"),
            ("NSHighResolutionCapable", "true"),
        ] {
            assert_eq!(key(name), value, "{name}");
        }

        let verified = Command::new("/usr/bin/codesign")
            .args(["--verify", "--strict"])
            .arg(&app)
            .output()
            .unwrap();
        assert!(
            verified.status.success(),
            "{}",
            String::from_utf8_lossy(&verified.stderr)
        );
        let ran = headless(&exe, &["3"]);
        assert!(
            ran.status.success(),
            "{}",
            String::from_utf8_lossy(&ran.stderr)
        );
        assert!(String::from_utf8_lossy(&ran.stdout).contains("circle"));
    }

    #[test]
    fn a_run_once_program_refuses_an_app() {
        needs_clang!();
        let dir = tempfile::tempdir().unwrap();
        let built = build_app(dir.path(), SPIRAL, "Spiral.app");
        assert!(!built.status.success());
        let error = String::from_utf8_lossy(&built.stderr);
        assert!(
            error.contains("a .app needs an interactive program"),
            "{error}"
        );
        assert!(!dir.path().join("Spiral.app").exists());
    }

    #[test]
    fn only_a_bundle_goat_made_is_replaced() {
        needs_clang!();
        if !codesign_present() {
            eprintln!("skipped: codesign is not installed");
            return;
        }
        let dir = tempfile::tempdir().unwrap();
        let bounce = "../examples/canvas/bounce.goat";
        let ok = |out: &Output| out.status.success();
        assert!(ok(&build_app(dir.path(), bounce, "Game.app")));
        let again = build_app(dir.path(), bounce, "Game.app");
        assert!(ok(&again), "{}", String::from_utf8_lossy(&again.stderr));

        let foreign = dir.path().join("Foreign.app");
        std::fs::create_dir_all(foreign.join("Contents")).unwrap();
        std::fs::write(foreign.join("keep"), "mine").unwrap();
        std::fs::write(
            foreign.join("Contents/Info.plist"),
            "<plist><dict><key>CFBundleIdentifier</key><string>com.apple.Safari</string></dict></plist>",
        )
        .unwrap();
        let bare = dir.path().join("Bare.app");
        std::fs::create_dir(&bare).unwrap();
        std::fs::write(bare.join("keep"), "mine").unwrap();
        let target = dir.path().join("Target");
        std::fs::create_dir(&target).unwrap();
        std::fs::write(target.join("keep"), "mine").unwrap();
        std::os::unix::fs::symlink(&target, dir.path().join("Link.app")).unwrap();

        for (name, kept) in [
            ("Foreign.app", foreign.join("keep")),
            ("Bare.app", bare.join("keep")),
            ("Link.app", target.join("keep")),
        ] {
            let refused = build_app(dir.path(), bounce, name);
            let error = String::from_utf8_lossy(&refused.stderr);
            assert!(!ok(&refused), "{name} was replaced");
            assert!(error.contains("wasn't made by goat"), "{error}");
            assert_eq!(std::fs::read_to_string(kept).unwrap(), "mine", "{name}");
        }
        assert!(dir.path().join("Link.app").is_symlink());
    }
}

#[test]
fn a_clang_that_does_not_run_is_named() {
    let dir = tempfile::tempdir().unwrap();
    let program = dir.path().join("p.goat");
    std::fs::write(&program, "print(1)").unwrap();
    let out = Command::new(GOAT)
        .arg("build")
        .arg(&program)
        .env("GOAT_CLANG", "no-such-clang")
        .env_remove("GOAT_NATIVE_LIB")
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("GOAT_CLANG is no-such-clang"));
}

#[test]
fn a_missing_clang_says_how_to_install_it() {
    let dir = tempfile::tempdir().unwrap();
    let program = dir.path().join("p.goat");
    std::fs::write(&program, "print(1)").unwrap();
    let out = Command::new(GOAT)
        .arg("build")
        .arg(&program)
        .env("PATH", "")
        .env_remove("GOAT_CLANG")
        .output()
        .unwrap();
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    let fix = if cfg!(target_os = "macos") {
        "xcode-select --install"
    } else {
        "install clang"
    };
    assert!(
        stderr.contains("needs clang") && stderr.contains(fix),
        "{stderr}"
    );
    assert!(stderr.contains("goat build --wasm"), "{stderr}");
}

#[test]
fn the_native_flag_changes_nothing() {
    needs_clang!();
    let dir = tempfile::tempdir().unwrap();
    let program = dir.path().join("p.goat");
    std::fs::write(&program, "print(1 + 2)").unwrap();
    let exe = dir.path().join("p");
    let status = Command::new(GOAT)
        .args(["build", "--native"])
        .arg(&program)
        .arg("-o")
        .arg(&exe)
        .status()
        .unwrap();
    assert!(status.success());
    assert_eq!(Command::new(&exe).output().unwrap().stdout, b"3\n");
}

#[test]
fn a_wasm_size_flag_without_wasm_is_an_error() {
    let dir = tempfile::tempdir().unwrap();
    let program = dir.path().join("p.goat");
    std::fs::write(&program, "1 + 2").unwrap();
    for flag in [["--target", "embedded"], ["--board", "c6"]] {
        let out = Command::new(GOAT)
            .arg("build")
            .arg(&program)
            .args(flag)
            .output()
            .unwrap();
        assert!(!out.status.success());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("add --wasm"), "{stderr}");
    }
}

#[test]
fn a_plain_build_of_the_cli_carries_the_runtime_library() {
    needs_clang!();
    let dir = tempfile::tempdir().unwrap();
    let copy = dir.path().join("goat");
    std::fs::copy(GOAT, &copy).unwrap();
    assert!(!dir.path().join("libgoat_native.a").exists());
    let program = dir.path().join("hello.goat");
    std::fs::write(&program, "print(\"alone\")").unwrap();
    let exe = dir.path().join("hello");
    let out = Command::new(&copy)
        .arg("build")
        .arg(&program)
        .arg("-o")
        .arg(&exe)
        .env_remove("GOAT_NATIVE_LIB")
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let ran = Command::new(exe).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "alone\n");
}

#[test]
fn a_missing_library_override_is_named() {
    needs_clang!();
    let dir = tempfile::tempdir().unwrap();
    let program = dir.path().join("p.goat");
    std::fs::write(&program, "print(1)").unwrap();
    let out = Command::new(GOAT)
        .arg("build")
        .arg(&program)
        .arg("-o")
        .arg(dir.path().join("p"))
        .env("GOAT_NATIVE_LIB", dir.path().join("nope.a"))
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("GOAT_NATIVE_LIB is"));
}

#[test]
fn an_ios_target_builds_an_app_and_nothing_else() {
    let dir = tempfile::tempdir().unwrap();
    let program = dir.path().join("catch.goat");
    std::fs::write(&program, include_str!("../../examples/canvas/catch.goat")).unwrap();
    for (flags, wanted) in [
        (&["--target", "tvos"][..], "--target ios-sim"),
        (&["--target", "ios-sim", "-o", "catch"][..], "Name.app"),
    ] {
        let out = Command::new(GOAT)
            .arg("build")
            .arg(&program)
            .args(flags)
            .current_dir(dir.path())
            .output()
            .unwrap();
        assert!(!out.status.success());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(wanted), "{stderr}");
    }
}

/// An iOS simulator app (ADR 0043), cross-built on a Mac with Xcode's iOS
/// simulator SDK and the runtime built for `aarch64-apple-ios-sim`
/// (`rustup target add aarch64-apple-ios-sim`). Without them the tests skip,
/// except in CI (`$CI`), where they fail. Running the app boots a simulator, so
/// that test is `#[ignore]`d: `cargo nextest run --run-ignored all` runs it.
#[cfg(target_os = "macos")]
mod ios_simulator {
    use super::*;
    use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

    const TARGET: &str = "aarch64-apple-ios-sim";
    const DEVICE_TARGET: &str = "aarch64-apple-ios";
    const CATCH: &str = "../examples/canvas/catch.goat";
    const CATCH_ID: &str = "local.goat.catch";

    fn tool(args: &[&str]) -> Option<String> {
        let out = Command::new(args[0]).args(&args[1..]).output().ok()?;
        out.status
            .success()
            .then(|| String::from_utf8_lossy(&out.stdout).trim().to_string())
    }

    fn skip(why: &str) {
        assert!(std::env::var_os("CI").is_none(), "CI must not skip: {why}");
        eprintln!("skipped: {why}");
    }

    /// The runtime library for the simulator, built into the workspace's
    /// target directory, or why this machine cannot build one.
    fn runtime() -> Result<PathBuf, String> {
        runtime_for("iphonesimulator", TARGET)
    }

    /// The runtime library for `target`, built against `sdk`'s Xcode SDK.
    fn runtime_for(sdk: &str, target: &str) -> Result<PathBuf, String> {
        tool(&["xcrun", "--sdk", sdk, "--show-sdk-path"])
            .ok_or(format!("the {sdk} SDK is not installed"))?;
        tool(&["rustc", "--print", "target-libdir", "--target", target])
            .filter(|dir| Path::new(dir).is_dir())
            .ok_or(format!("rustup target {target} is not installed"))?;
        let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
        let built = Command::new(cargo)
            .args(["build", "-p", "goat_native", "--target", target])
            .output()
            .map_err(|e| e.to_string())?;
        assert!(
            built.status.success(),
            "{}",
            String::from_utf8_lossy(&built.stderr)
        );
        // `goat` sits in `<target>/<profile>/`, and the plain `cargo build` above writes `debug`.
        let target_dir = Path::new(GOAT)
            .ancestors()
            .nth(2)
            .expect("goat is built under the target directory");
        Ok(target_dir
            .join(target)
            .join("debug")
            .join("libgoat_native.a"))
    }

    fn build_ios_app(dir: &Path, source_file: &str, lib: &Path) -> PathBuf {
        let app = dir.join("Catch.app");
        let out = Command::new(GOAT)
            .args(["build", "--target", "ios-sim", source_file, "-o"])
            .arg(&app)
            .env("GOAT_TARGET_NATIVE_LIB", lib)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        app
    }

    #[test]
    fn the_app_is_an_ios_simulator_bundle_with_a_signature() {
        let lib = match runtime() {
            Ok(lib) => lib,
            Err(why) => return skip(&why),
        };
        let dir = tempfile::tempdir().unwrap();
        let app = build_ios_app(dir.path(), CATCH, &lib);
        let plist = std::fs::read_to_string(app.join("Info.plist")).unwrap();
        assert!(
            plist.contains("<string>local.goat.catch</string>"),
            "{plist}"
        );
        assert!(
            plist.contains("<string>iPhoneSimulator</string>"),
            "{plist}"
        );
        let platform = tool(&["vtool", "-show-build", app.join("Catch").to_str().unwrap()])
            .expect("vtool reads the executable");
        assert!(platform.contains("platform IOSSIMULATOR"), "{platform}");
        let verified = Command::new("/usr/bin/codesign")
            .args(["--verify", "--strict"])
            .arg(&app)
            .output()
            .unwrap();
        assert!(
            verified.status.success(),
            "{}",
            String::from_utf8_lossy(&verified.stderr)
        );
    }

    #[test]
    fn a_device_app_is_an_ios_bundle_with_an_icon_and_a_signature() {
        let lib = match runtime_for("iphoneos", DEVICE_TARGET) {
            Ok(lib) => lib,
            Err(why) => return skip(&why),
        };
        let dir = tempfile::tempdir().unwrap();
        let app = dir.path().join("Catch.app");
        let out = Command::new(GOAT)
            .args(["build", "--target", "ios", CATCH, "-o"])
            .arg(&app)
            .env("GOAT_TARGET_NATIVE_LIB", &lib)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let plist = std::fs::read_to_string(app.join("Info.plist")).unwrap();
        assert!(plist.contains("<string>iPhoneOS</string>"), "{plist}");
        assert!(plist.contains("<string>AppIcon</string>"), "{plist}");
        assert!(app.join("Assets.car").is_file(), "the icon is compiled");
        let platform = tool(&["vtool", "-show-build", app.join("Catch").to_str().unwrap()])
            .expect("vtool reads the executable");
        assert!(platform.contains("platform IOS\n"), "{platform}");
        let verified = Command::new("/usr/bin/codesign")
            .args(["--verify", "--strict"])
            .arg(&app)
            .output()
            .unwrap();
        assert!(
            verified.status.success(),
            "{}",
            String::from_utf8_lossy(&verified.stderr)
        );
    }

    fn export_project(dir: &Path, lib: &Path, flags: &[&str]) -> (Output, PathBuf) {
        let project = dir.join("Catch");
        let out = Command::new(GOAT)
            .args(["build", CATCH, "-o"])
            .arg(&project)
            .args(flags)
            .env("GOAT_TARGET_NATIVE_LIB", lib)
            .output()
            .unwrap();
        (out, project)
    }

    #[test]
    fn an_exported_project_holds_the_program_the_host_the_icon_and_no_team() {
        let dir = tempfile::tempdir().unwrap();
        let lib = dir.path().join("libgoat_native.a");
        std::fs::write(&lib, "not a real archive").unwrap();
        let (out, project) = export_project(dir.path(), &lib, &["--target", "ios", "--xcode"]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        for file in [
            "Catch.xcodeproj/project.pbxproj",
            "Sources/program.ll",
            "Sources/entry.c",
            "Sources/goat_host.h",
            "Sources/Window.swift",
            "Assets.xcassets/AppIcon.appiconset/AppIcon.png",
            "Runtime/ios/libgoat_native.a",
        ] {
            assert!(project.join(file).is_file(), "{file}");
        }
        assert!(
            !project.join("Runtime/ios-sim").exists(),
            "a named runtime is the device's alone"
        );
        let pbx = std::fs::read_to_string(project.join("Catch.xcodeproj/project.pbxproj")).unwrap();
        assert!(pbx.contains("PRODUCT_BUNDLE_IDENTIFIER = \"local.goat.catch\""));
        assert!(
            !pbx.contains("DEVELOPMENT_TEAM"),
            "the owner picks the team"
        );

        let again = export_project(dir.path(), &lib, &["--target", "ios", "--xcode"]).0;
        assert!(
            again.status.success(),
            "{}",
            String::from_utf8_lossy(&again.stderr)
        );
    }

    #[test]
    fn a_folder_goat_did_not_make_is_not_replaced_by_an_export() {
        let dir = tempfile::tempdir().unwrap();
        let lib = dir.path().join("libgoat_native.a");
        std::fs::write(&lib, "").unwrap();
        let mine = dir.path().join("Catch");
        std::fs::create_dir(&mine).unwrap();
        std::fs::write(mine.join("keep"), "mine").unwrap();
        let (out, _) = export_project(dir.path(), &lib, &["--target", "ios", "--xcode"]);
        assert!(!out.status.success());
        assert!(String::from_utf8_lossy(&out.stderr).contains("wasn't made by goat"));
        assert_eq!(std::fs::read_to_string(mine.join("keep")).unwrap(), "mine");
    }

    #[test]
    fn a_project_with_a_file_added_to_it_is_not_replaced() {
        let dir = tempfile::tempdir().unwrap();
        let lib = dir.path().join("libgoat_native.a");
        std::fs::write(&lib, "").unwrap();
        for added in ["notes.txt", "Sources/Mine.swift"] {
            let (out, project) = export_project(dir.path(), &lib, &["--target", "ios", "--xcode"]);
            assert!(out.status.success());
            std::fs::write(project.join(added), "mine").unwrap();
            let (out, _) = export_project(dir.path(), &lib, &["--target", "ios", "--xcode"]);
            assert!(!out.status.success());
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(stderr.contains(added), "{stderr}");
            assert_eq!(
                std::fs::read_to_string(project.join(added)).unwrap(),
                "mine"
            );
            std::fs::remove_dir_all(project).unwrap();
        }
    }

    #[test]
    fn xcode_wants_an_ios_device_target_and_a_folder() {
        let dir = tempfile::tempdir().unwrap();
        let lib = dir.path().join("libgoat_native.a");
        std::fs::write(&lib, "").unwrap();
        for (flags, wanted) in [
            (&["--xcode"][..], "add --target ios"),
            (&["--target", "ios-sim", "--xcode"][..], "add --target ios"),
        ] {
            let (out, _) = export_project(dir.path(), &lib, flags);
            assert!(!out.status.success());
            assert!(String::from_utf8_lossy(&out.stderr).contains(wanted));
        }
        let out = Command::new(GOAT)
            .args(["build", CATCH, "--target", "ios", "--xcode", "-o"])
            .arg(dir.path().join("Catch.app"))
            .output()
            .unwrap();
        assert!(!out.status.success());
        assert!(String::from_utf8_lossy(&out.stderr).contains("project folder"));
    }

    /// Xcode builds the exported project for the simulator SDK and the device
    /// SDK, unsigned: the compile rule for the IR, the bridging header, the
    /// icon and the runtime for each SDK all have to be right.
    #[test]
    fn xcode_builds_the_exported_project_for_the_simulator_and_for_devices() {
        if tool(&["xcodebuild", "-version"]).is_none() {
            return skip("Xcode is not installed");
        }
        for (sdk, target) in [("iphonesimulator", TARGET), ("iphoneos", DEVICE_TARGET)] {
            if let Err(why) = runtime_for(sdk, target) {
                return skip(&why);
            }
        }
        let dir = tempfile::tempdir().unwrap();
        // What a save panel accepts and a project file has to escape.
        let name = "Kid's \"Best\" Café";
        let project = dir.path().join(name);
        let out = Command::new(GOAT)
            .args(["build", "--target", "ios", "--xcode", CATCH, "-o"])
            .arg(&project)
            .env_remove("GOAT_TARGET_NATIVE_LIB")
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        for (sdk, platform) in [("iphonesimulator", "IOSSIMULATOR"), ("iphoneos", "IOS")] {
            let built = Command::new("xcodebuild")
                .arg("-project")
                .arg(format!("{name}.xcodeproj"))
                .args(["-scheme", name])
                .args(["-sdk", sdk, "-configuration", "Release"])
                .arg("-derivedDataPath")
                .arg(dir.path().join(format!("dd-{sdk}")))
                .arg("CODE_SIGNING_ALLOWED=NO")
                .arg("build")
                .current_dir(&project)
                .output()
                .unwrap();
            assert!(
                built.status.success(),
                "{sdk}: {}",
                String::from_utf8_lossy(&built.stdout)
                    .lines()
                    .filter(|line| line.contains("error:"))
                    .collect::<Vec<_>>()
                    .join("\n")
            );
            let app = dir
                .path()
                .join(format!("dd-{sdk}/Build/Products/Release-{sdk}/{name}.app"));
            let shown = tool(&["vtool", "-show-build", app.join(name).to_str().unwrap()])
                .expect("vtool reads the executable");
            assert!(shown.contains(&format!("platform {platform}\n")), "{shown}");
            assert!(app.join("Assets.car").is_file(), "{sdk} has the icon");
        }
    }

    /// The picture as `--headless` prints it, with the numbers that depend on
    /// the frame clock's wall time dropped from the falling shape.
    fn stable(picture: &str) -> Vec<String> {
        picture
            .lines()
            .map(|line| match line.starts_with("circle") {
                true => "circle".to_string(),
                false => line.to_string(),
            })
            .collect()
    }

    /// The first available iPhone, unless `$GOAT_IOS_SIMULATOR_DEVICE` names one.
    fn simulator() -> String {
        if let Ok(named) = std::env::var("GOAT_IOS_SIMULATOR_DEVICE") {
            return named;
        }
        tool(&["xcrun", "simctl", "list", "devices", "available"])
            .expect("simctl lists the devices")
            .lines()
            .find(|line| line.contains("iPhone"))
            .and_then(|line| line.split(['(', ')']).nth(1))
            .expect("an available iPhone simulator")
            .to_string()
    }

    fn simctl(args: &[&str]) -> Output {
        Command::new("xcrun")
            .arg("simctl")
            .args(args)
            .output()
            .unwrap()
    }

    /// What `simctl launch` said, and what the app wrote until it exited.
    struct Launched {
        simctl: Output,
        stdout: String,
        stderr: String,
    }

    /// Launches the app and waits up to two minutes for its process to exit.
    /// The app writes to files because `simctl launch --console` can drop what
    /// an app prints just before it exits.
    fn launch(device: &str, args: &[&str]) -> Launched {
        let data = simctl(&["getenv", device, "HOME"]);
        let data = PathBuf::from(String::from_utf8_lossy(&data.stdout).trim());
        // The app sees these paths inside the simulator's data directory.
        let [out, err] =
            ["out", "err"].map(|kind| format!("tmp/goat-catch-{}.{kind}", std::process::id()));
        let redirect = [format!("--stdout=/{out}"), format!("--stderr=/{err}")];
        let mut command = vec!["launch", "--terminate-running-process"];
        command.extend(redirect.iter().map(String::as_str));
        command.extend([device, CATCH_ID]);
        command.extend(args);
        let launched = simctl(&command);
        if let Some(pid) = String::from_utf8_lossy(&launched.stdout)
            .trim()
            .strip_prefix(&format!("{CATCH_ID}: "))
        {
            let deadline = Instant::now() + Duration::from_secs(120);
            while Command::new("/bin/kill")
                .args(["-0", pid])
                .output()
                .unwrap()
                .status
                .success()
            {
                if Instant::now() > deadline {
                    simctl(&["terminate", device, CATCH_ID]);
                    break;
                }
                std::thread::sleep(Duration::from_millis(100));
            }
        }
        let take = |file: String| {
            let path = data.join(file);
            let text = std::fs::read_to_string(&path).unwrap_or_default();
            let _ = std::fs::remove_file(path);
            text
        };
        Launched {
            simctl: launched,
            stdout: take(out),
            stderr: take(err),
        }
    }

    /// How the app's process ended and any crash report it left since `since`,
    /// neither of which `simctl launch` reports.
    fn how_it_ended(device: &str, since: SystemTime) -> String {
        // A crash report is written some seconds after its process has gone.
        std::thread::sleep(Duration::from_secs(10));
        let since_secs = since.duration_since(UNIX_EPOCH).unwrap().as_secs();
        let predicate = format!(
            "process == \"runningboardd\" AND eventMessage CONTAINS \"{CATCH_ID}\" AND \
             (eventMessage CONTAINS \"termination reported\" OR \
             eventMessage CONTAINS \"exited with context\")"
        );
        let log = simctl(&[
            "spawn",
            device,
            "log",
            "show",
            "--style",
            "compact",
            "--start",
            &format!("@{since_secs}"),
            "--predicate",
            &predicate,
        ]);
        let mut report = format!(
            "how the app ended, from the simulator's log (the numbers after \
             `launchd` are domain, code and wait status):\n{}{}",
            String::from_utf8_lossy(&log.stdout),
            String::from_utf8_lossy(&log.stderr)
        );
        let reports = std::env::var_os("HOME")
            .map(|home| Path::new(&home).join("Library/Logs/DiagnosticReports"));
        let crashes = reports
            .and_then(|dir| std::fs::read_dir(dir).ok())
            .into_iter()
            .flatten()
            .flatten()
            .filter(|entry| entry.file_name().to_string_lossy().starts_with("Catch-"))
            // By creation: macOS touches old reports when a new one joins them.
            .filter(|entry| {
                entry
                    .metadata()
                    .and_then(|m| m.created())
                    .is_ok_and(|at| at >= since)
            });
        for crash in crashes {
            let text = std::fs::read_to_string(crash.path()).unwrap_or_default();
            let head: Vec<&str> = text.lines().take(200).collect();
            report += &format!("\n{}:\n{}\n", crash.path().display(), head.join("\n"));
        }
        report
    }

    #[test]
    #[ignore = "boots an iOS simulator"]
    fn the_app_draws_what_the_mac_binary_draws() {
        let lib = runtime().expect("the iOS runtime builds");
        let dir = tempfile::tempdir().unwrap();
        let app = build_ios_app(dir.path(), CATCH, &lib);
        let mac = build_native(
            dir.path(),
            "catch",
            &std::fs::read_to_string(CATCH).unwrap(),
        )
        .unwrap();
        let args = [
            "--headless",
            "2",
            "--key",
            "ArrowLeft",
            "--key",
            "ArrowLeft",
        ];
        let expected = Command::new(&mac).args(args).output().unwrap();
        assert!(expected.status.success());

        let device = simulator();
        let booted = tool(&["xcrun", "simctl", "list", "devices", "booted"])
            .is_some_and(|list| list.contains(&device));
        assert!(simctl(&["bootstatus", &device, "-b"]).status.success());
        assert!(
            simctl(&["install", &device, app.to_str().unwrap()])
                .status
                .success()
        );
        let since = SystemTime::now();
        let ran = launch(&device, &args);
        let expected = stable(&String::from_utf8_lossy(&expected.stdout));
        let drew = ran.simctl.status.success() && stable(&ran.stdout) == expected;
        let failure = (!drew).then(|| {
            format!(
                "simctl: {}\n{}app stderr:\n{}picture:\n{}wanted:\n{}\n{}",
                ran.simctl.status,
                String::from_utf8_lossy(&ran.simctl.stderr),
                ran.stderr,
                ran.stdout,
                expected.join("\n"),
                how_it_ended(&device, since)
            )
        });
        if !booted {
            simctl(&["shutdown", &device]);
        }
        if let Some(failure) = failure {
            panic!("{failure}");
        }
    }
}

#[test]
fn a_binary_runs_its_tasks_on_threads_and_reports_a_stuck_root() {
    needs_clang!();
    let dir = tempfile::tempdir().unwrap();
    let source =
        "talk = channel();\nspawn(program() do talk.send(6 * 7) done);\nprint(talk.receive())";
    let exe = build_native(dir.path(), "tasks", source).unwrap_or_else(|e| panic!("{e}"));
    let ran = Command::new(&exe).output().unwrap();
    assert!(
        ran.status.success(),
        "{}",
        String::from_utf8_lossy(&ran.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "42\n");

    let stuck = build_native(dir.path(), "stuck", "talk = channel();\ntalk.receive()")
        .unwrap_or_else(|e| panic!("{e}"));
    let ran = Command::new(&stuck).output().unwrap();
    assert!(!ran.status.success());
    assert!(
        String::from_utf8_lossy(&ran.stderr).contains("waiting for a message nobody can send"),
        "{}",
        String::from_utf8_lossy(&ran.stderr)
    );

    let trapped = build_native(
        dir.path(),
        "trapped",
        "spawn(program() do trap(\"boom\") done);\ntalk = channel();\ntalk.receive()",
    )
    .unwrap_or_else(|e| panic!("{e}"));
    let ran = Command::new(&trapped).output().unwrap();
    assert!(!ran.status.success());
    assert!(String::from_utf8_lossy(&ran.stderr).contains("boom"));
}

#[test]
fn a_binary_run_with_goat_deterministic_prints_its_tasks_in_a_fixed_order() {
    needs_clang!();
    let dir = tempfile::tempdir().unwrap();
    let source = "a = spawn(program() do print(\"task a\") done);
b = spawn(program() do print(\"task b\") done);
print(\"root\");
ignored = a.receive();
also = b.receive();
print(\"root again\")";
    let exe = build_native(dir.path(), "ordered", source).unwrap_or_else(|e| panic!("{e}"));
    for _ in 0..5 {
        let ran = Command::new(&exe)
            .env("GOAT_DETERMINISTIC", "1")
            .output()
            .unwrap();
        assert!(ran.status.success());
        assert_eq!(
            String::from_utf8_lossy(&ran.stdout),
            "root\ntask a\ntask b\nroot again\n"
        );
    }
}
