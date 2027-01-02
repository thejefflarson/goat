//! Export App as machine code: the interactive example becomes a signed `.app`
//! whose executable runs it; a run-once program is refused so the editor can
//! fall back to the player. Those skip where there is no clang or `swiftc`.
//! Export as an Xcode project runs neither.
#![cfg(target_os = "macos")]

use goat_apple::{NativeExportError, Runtimes, Toolchain, export_native, export_xcode};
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

/// Stand-ins for the runtime libraries, which writing a project only copies.
fn runtimes(dir: &Path) -> Runtimes {
    let device = dir.join("device.a");
    let simulator = dir.join("simulator.a");
    std::fs::write(&device, "device").unwrap();
    std::fs::write(&simulator, "simulator").unwrap();
    Runtimes {
        device,
        simulator: Some(simulator),
    }
}

fn failure(result: Result<(), NativeExportError>) -> String {
    match result {
        Err(NativeExportError::Failed(message)) => message,
        other => panic!("expected a failure, got {other:?}"),
    }
}

#[test]
fn an_interactive_program_exports_as_an_xcode_project_and_replaces_only_its_own() {
    let dir = tempfile::tempdir().unwrap();
    let project = dir.path().join("Bounce Ball");
    let runtimes = runtimes(dir.path());
    for _ in 0..2 {
        export_xcode(BOUNCE, &project, &runtimes).unwrap_or_else(|e| panic!("{e:?}"));
    }
    for (file, text) in [
        ("Runtime/ios/libgoat_native.a", "device"),
        ("Runtime/ios-sim/libgoat_native.a", "simulator"),
    ] {
        assert_eq!(std::fs::read_to_string(project.join(file)).unwrap(), text);
    }
    assert!(
        project
            .join("Bounce Ball.xcodeproj/project.pbxproj")
            .is_file()
    );
}

#[test]
fn nothing_but_a_project_goat_wrote_is_ever_replaced() {
    let dir = tempfile::tempdir().unwrap();
    let runtimes = runtimes(dir.path());
    let export = |target: &Path| failure(export_xcode(BOUNCE, target, &runtimes));
    let kept = |file: &Path| assert_eq!(std::fs::read_to_string(file).unwrap(), "mine");

    let folder = dir.path().join("Folder");
    std::fs::create_dir(&folder).unwrap();
    std::fs::write(folder.join("keep"), "mine").unwrap();
    assert!(export(&folder).contains("wasn't made by goat"));
    kept(&folder.join("keep"));

    let file = dir.path().join("File");
    std::fs::write(&file, "mine").unwrap();
    assert!(export(&file).contains("wasn't made by goat"));
    kept(&file);

    let other = dir.path().join("Other");
    let pbxproj = other.join("Other.xcodeproj/project.pbxproj");
    std::fs::create_dir_all(pbxproj.parent().unwrap()).unwrap();
    std::fs::write(&pbxproj, "mine").unwrap();
    assert!(export(&other).contains("wasn't made by goat"));
    kept(&pbxproj);

    let original = dir.path().join("Linked");
    export_xcode(BOUNCE, &original, &runtimes).unwrap_or_else(|e| panic!("{e:?}"));
    let link = dir.path().join("Link");
    std::os::unix::fs::symlink(&original, &link).unwrap();
    assert!(export(&link).contains("wasn't made by goat"));
    assert!(original.join("Sources/program.ll").is_file());
}

#[test]
fn a_missing_runtime_leaves_the_last_project_in_place() {
    let dir = tempfile::tempdir().unwrap();
    let project = dir.path().join("Bounce");
    let runtimes = runtimes(dir.path());
    export_xcode(BOUNCE, &project, &runtimes).unwrap_or_else(|e| panic!("{e:?}"));
    std::fs::remove_file(&runtimes.device).unwrap();
    assert!(failure(export_xcode(BOUNCE, &project, &runtimes)).contains("no runtime library"));
    assert!(project.join("Runtime/ios/libgoat_native.a").is_file());
}

#[test]
fn a_run_once_program_writes_no_project() {
    let dir = tempfile::tempdir().unwrap();
    let project = dir.path().join("Spiral");
    assert_eq!(
        export_xcode(SPIRAL, &project, &runtimes(dir.path())),
        Err(NativeExportError::NotInteractive)
    );
    assert!(!project.exists());
}

/// Xcode builds a project holding the runtimes `stage-engine.sh` puts in Goat,
/// unsigned, for both SDKs. It runs here and not in the sandboxed test host,
/// where `actool` finds no simulator runtime on CI's runner.
#[test]
#[ignore = "needs the staged runtimes and Xcode's iOS platform"]
fn xcode_builds_a_project_holding_the_staged_runtimes() {
    let staged = Path::new(env!("CARGO_MANIFEST_DIR")).with_file_name("Frameworks");
    let runtimes = Runtimes {
        device: staged.join("libgoat_native-ios.a"),
        simulator: Some(staged.join("libgoat_native-ios-sim.a")),
    };
    let dir = tempfile::tempdir().unwrap();
    let name = "Kid's \"Best\" Café";
    let project = dir.path().join(name);
    export_xcode(BOUNCE, &project, &runtimes).unwrap_or_else(|e| panic!("{e:?}"));
    for sdk in ["iphonesimulator", "iphoneos"] {
        let derived = dir.path().join(format!("dd-{sdk}"));
        let built = Command::new("xcodebuild")
            .arg("-project")
            .arg(project.join(format!("{name}.xcodeproj")))
            .args(["-scheme", name, "-sdk", sdk, "-configuration", "Release"])
            .arg("-derivedDataPath")
            .arg(&derived)
            .args(["CODE_SIGNING_ALLOWED=NO", "build"])
            .output()
            .expect("run xcodebuild");
        assert!(
            built.status.success(),
            "{sdk}: {}",
            String::from_utf8_lossy(&built.stdout)
                .lines()
                .filter(|line| line.contains("error:"))
                .collect::<Vec<_>>()
                .join("\n")
        );
        let executable = derived.join(format!("Build/Products/Release-{sdk}/{name}.app/{name}"));
        assert!(executable.is_file(), "{sdk}");
    }
}
