//! `goat build`: compile a program to LLVM IR, then have clang link it
//! with the standalone runtime in `libgoat_native.a` (ADR 0042).

use goat::{HostInterface, HostKind, Profile, Target};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

const STATIC_LIB: &str = "libgoat_native.a";
const CLANG_CANDIDATES: [&str; 3] = ["clang-23", "clang-17", "clang"];

#[cfg(target_os = "macos")]
const SYSTEM_LIBS: &[&str] = &["-liconv", "-Wl,-dead_strip"];
#[cfg(not(target_os = "macos"))]
const SYSTEM_LIBS: &[&str] = &["-lpthread", "-ldl", "-lm", "-Wl,--gc-sections"];

#[cfg(target_os = "macos")]
const MISSING_CLANG: &str = "run `xcode-select --install` to get Apple's clang";
#[cfg(not(target_os = "macos"))]
const MISSING_CLANG: &str =
    "install clang with your package manager (for example `apt install clang`)";

/// The program's LLVM IR, or why the backend has none.
pub fn emit_ir(source: &str, host: HostKind) -> Result<String, Vec<goat::GoatError>> {
    let compiled = goat::compile(
        source,
        Target::Llvm(Profile::Desktop),
        &HostInterface::of(host),
    )?;
    Ok(compiled.into_text())
}

/// Whether `ll` is an interactive program, which has no `goat_main` for a
/// standalone binary to run.
pub fn is_interactive(ll: &str) -> bool {
    ll.contains("@goat_attach(")
}

/// The labels of the `goat_event_<Label>` exports `ll` defines, which an
/// interactive program's host calls to build the events it sends.
#[cfg_attr(not(target_os = "macos"), allow(dead_code))]
pub(crate) fn event_labels(ll: &str) -> Vec<&str> {
    const EXPORT: &str = "@goat_event_";
    ll.lines()
        .filter(|line| line.starts_with("define "))
        .filter_map(|line| {
            let after = &line[line.find(EXPORT)? + EXPORT.len()..];
            Some(&after[..after.find('(')?])
        })
        .collect()
}

/// What a native app runs on. `Macos` is the machine `goat` runs on; the iOS
/// simulator and iOS devices are cross-compiled for (ADR 0043).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Platform {
    Macos,
    IosSimulator,
    IosDevice,
}

impl Platform {
    /// The `--target` value that names a cross-compiled platform.
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "ios-sim" => Some(Platform::IosSimulator),
            "ios" => Some(Platform::IosDevice),
            _ => None,
        }
    }

    pub fn is_ios(self) -> bool {
        self != Platform::Macos
    }

    /// The Rust target the runtime library is built for.
    #[cfg(target_os = "macos")]
    fn rust_target(self) -> Option<&'static str> {
        match self {
            Platform::Macos => None,
            Platform::IosSimulator => Some("aarch64-apple-ios-sim"),
            Platform::IosDevice => Some("aarch64-apple-ios"),
        }
    }

    /// The Xcode SDK this platform links against.
    #[cfg(target_os = "macos")]
    fn sdk_name(self) -> &'static str {
        match self {
            Platform::IosDevice => "iphoneos",
            _ => "iphonesimulator",
        }
    }

    #[cfg(target_os = "macos")]
    fn framework(self) -> &'static str {
        match self {
            Platform::Macos => "AppKit",
            Platform::IosSimulator | Platform::IosDevice => "UIKit",
        }
    }

    #[cfg(target_os = "macos")]
    fn triple(self) -> &'static str {
        match self {
            Platform::IosDevice => "arm64-apple-ios17.0",
            _ => "arm64-apple-ios17.0-simulator",
        }
    }

    /// What names the host and its cached object.
    #[cfg(target_os = "macos")]
    fn host_name(self) -> &'static str {
        match self {
            Platform::Macos => "appkit",
            Platform::IosSimulator | Platform::IosDevice => "uikit",
        }
    }

    /// The window host's header and Swift sources.
    #[cfg(target_os = "macos")]
    fn host_sources(
        self,
    ) -> (
        (&'static str, &'static str),
        &'static [(&'static str, &'static str)],
    ) {
        use goat_native::{appkit, uikit};
        match self {
            Platform::Macos => (appkit::HEADER, &appkit::SWIFT),
            Platform::IosSimulator | Platform::IosDevice => (uikit::HEADER, &uikit::SWIFT),
        }
    }

    /// The flags that aim clang and swiftc at this platform: `-target` and the
    /// SDK. The host's own tools already target macOS.
    #[cfg(target_os = "macos")]
    fn target_flags(self, clang: bool) -> Result<Vec<String>, String> {
        if self == Platform::Macos {
            return Ok(Vec::new());
        }
        let kind = match self {
            Platform::IosDevice => "device",
            _ => "simulator",
        };
        let output = Command::new("xcrun")
            .args(["--sdk", self.sdk_name(), "--show-sdk-path"])
            .output()
            .map_err(|e| format!("cannot run xcrun to find the iOS {kind} SDK: {e}"))?;
        let sdk = String::from_utf8_lossy(&output.stdout).trim().to_string();
        if !output.status.success() || sdk.is_empty() {
            return Err(format!(
                "the iOS {kind} SDK is not installed: install Xcode and its iOS platform ({})",
                String::from_utf8_lossy(&output.stderr).trim()
            ));
        }
        let sysroot = if clang { "-isysroot" } else { "-sdk" };
        Ok(vec![
            "-target".to_string(),
            self.triple().to_string(),
            sysroot.to_string(),
            sdk,
        ])
    }
}

/// The oldest iOS a native app runs on, matching `hosts/apple/project.yml`.
#[cfg(target_os = "macos")]
pub(crate) const IOS_MINIMUM: &str = "17.0";

/// The tools and runtime a native build uses. Each field names one explicitly;
/// `None` leaves it to the default search. The CLI fills it from the
/// environment, and a host that has no usable `PATH` passes it as arguments.
/// It reaches spawned commands through `Command::env`, never the process
/// environment.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Toolchain {
    pub clang: Option<String>,
    pub swiftc: Option<String>,
    pub sdk: Option<PathBuf>,
    pub native_lib: Option<PathBuf>,
    /// The runtime built for the cross-compiled platform being targeted.
    pub target_lib: Option<PathBuf>,
    /// Extra flags for the clang that links a run-once program. Test-only: the ThreadSanitizer
    /// CI leg passes `-fsanitize=thread` here, beside a runtime built with the same sanitizer.
    pub clang_extra: Vec<String>,
}

impl Toolchain {
    /// `$GOAT_CLANG`, `$GOAT_SWIFTC`, `$SDKROOT`, `$GOAT_NATIVE_LIB`,
    /// `$GOAT_TARGET_NATIVE_LIB` and the test-only `$GOAT_CLANG_EXTRA`, whose
    /// whitespace-separated words are extra clang flags.
    pub fn from_env() -> Self {
        Toolchain {
            clang: std::env::var("GOAT_CLANG").ok(),
            swiftc: std::env::var("GOAT_SWIFTC").ok(),
            sdk: std::env::var_os("SDKROOT").map(PathBuf::from),
            native_lib: std::env::var_os("GOAT_NATIVE_LIB").map(PathBuf::from),
            target_lib: std::env::var_os("GOAT_TARGET_NATIVE_LIB").map(PathBuf::from),
            clang_extra: split_flags(&std::env::var("GOAT_CLANG_EXTRA").unwrap_or_default()),
        }
    }

    /// A command for `program` that sees this toolchain's SDK.
    fn command(&self, program: impl AsRef<std::ffi::OsStr>) -> Command {
        let mut command = Command::new(program);
        if let Some(sdk) = &self.sdk {
            command.env("SDKROOT", sdk);
        }
        command
    }

    /// The clang to run: the named one, else the first of `clang-23`,
    /// `clang-17` and `clang` that runs.
    pub fn find_clang(&self) -> Result<String, String> {
        if let Some(named) = &self.clang {
            return if runs(named) {
                Ok(named.clone())
            } else {
                Err(format!("GOAT_CLANG is {named}, which does not run"))
            };
        }
        CLANG_CANDIDATES
            .iter()
            .find(|name| runs(name))
            .map(|name| name.to_string())
            .ok_or_else(|| {
                format!("goat build needs clang, which is not installed: {MISSING_CLANG}; to build WebAssembly instead, run `goat build --wasm`")
            })
    }

    /// The runtime library for `platform`. A cross-compiled platform has the
    /// named one, else the one `cargo build -p goat_native --target ...` wrote
    /// beside this executable's profile directory; the host's has
    /// [`find_static_lib`](Self::find_static_lib)'s search.
    #[cfg(target_os = "macos")]
    pub(crate) fn find_platform_lib(
        &self,
        platform: Platform,
        scratch: &Path,
    ) -> Result<PathBuf, String> {
        let Some(target) = platform.rust_target() else {
            return self.find_static_lib(scratch);
        };
        if let Some(path) = &self.target_lib {
            return if path.is_file() {
                Ok(path.clone())
            } else {
                Err(format!(
                    "GOAT_TARGET_NATIVE_LIB is {}, which is not a file",
                    path.display()
                ))
            };
        }
        let exe =
            std::env::current_exe().map_err(|e| format!("cannot find the goat executable: {e}"))?;
        let built = exe
            .parent()
            .and_then(|profile| Some(profile.parent()?.join(target).join(profile.file_name()?)))
            .map(|dir| dir.join(STATIC_LIB));
        built.filter(|path| path.is_file()).ok_or_else(|| {
            format!(
                "no {STATIC_LIB} for {target}: build it with `cargo build -p goat_native --target {target}` (after `rustup target add {target}`), or point GOAT_TARGET_NATIVE_LIB at it"
            )
        })
    }

    /// The runtime library: the named one, else one beside this executable,
    /// else the copy the binary carries, written into `scratch`.
    pub fn find_static_lib(&self, scratch: &Path) -> Result<PathBuf, String> {
        if let Some(path) = &self.native_lib {
            return if path.is_file() {
                Ok(path.clone())
            } else {
                Err(format!(
                    "GOAT_NATIVE_LIB is {}, which is not a file",
                    path.display()
                ))
            };
        }
        let beside = std::env::current_exe()
            .map_err(|e| format!("cannot find the goat executable: {e}"))?
            .with_file_name(STATIC_LIB);
        if beside.is_file() {
            return Ok(beside);
        }
        match EMBEDDED_LIB.get() {
            Some(bytes) if !bytes.is_empty() => {
                let path = scratch.join(STATIC_LIB);
                std::fs::write(&path, bytes)
                    .map_err(|e| format!("cannot write {}: {e}", path.display()))?;
                Ok(path)
            }
            _ => Err(format!(
                "{} not found and this goat carries no copy; build it with `cargo build -p goat_native`, or point GOAT_NATIVE_LIB at it",
                beside.display()
            )),
        }
    }

    /// The Swift compiler: the named one, else `swiftc`.
    #[cfg(target_os = "macos")]
    fn find_swiftc(&self) -> Result<String, String> {
        let swiftc = self.swiftc.as_deref().unwrap_or("swiftc");
        if runs(swiftc) {
            Ok(swiftc.to_string())
        } else {
            Err(format!(
                "an interactive goat build needs {swiftc} for its AppKit host, which does not run: {MISSING_CLANG}"
            ))
        }
    }
}

fn split_flags(flags: &str) -> Vec<String> {
    flags.split_whitespace().map(str::to_string).collect()
}

fn runs(clang: &str) -> bool {
    Command::new(clang)
        .arg("--version")
        .output()
        .is_ok_and(|out| out.status.success())
}

/// The runtime library the `goat` binary carries, set once at startup. Empty
/// when the build script could not build it.
static EMBEDDED_LIB: OnceLock<&'static [u8]> = OnceLock::new();

pub fn embed_static_lib(bytes: &'static [u8]) {
    let _ = EMBEDDED_LIB.set(bytes);
}

/// Whether `ll` starts tasks on threads, so its code exports the entry a thread runs a task at.
fn spawns_tasks(ll: &str) -> bool {
    ll.contains("@goat_task_main(")
}

/// The C file that holds the program's source for trap reports and starts the
/// runtime, handing it the program's task entry when it has one.
fn entry_c(source: &str, ll: &str) -> String {
    let bytes: Vec<String> = source
        .bytes()
        .chain([0])
        .map(|byte| byte.to_string())
        .collect();
    let (declare, pass) = if spawns_tasks(ll) {
        (
            "void *goat_task_main(const void *, void *, void *, void *);\n",
            "goat_task_main",
        )
    } else {
        ("", "0")
    };
    format!(
        "#include <stdint.h>\n\
         int32_t goat_main(const void *, void *, void *);\n\
         {declare}\
         int goat_standalone_main(int, char **, int32_t (*)(const void *, void *, void *), void *(*)(const void *, void *, void *, void *), const uint8_t *, uint64_t);\n\
         static const uint8_t source[] = {{{}}};\n\
         int main(int argc, char **argv) {{\n    \
         return goat_standalone_main(argc, argv, goat_main, {pass}, source, sizeof source - 1);\n}}\n",
        bytes.join(",")
    )
}

/// The bundle identifier of the app named `name`: `local.goat.` and the name
/// in lowercase ASCII letters, digits and hyphens.
#[cfg_attr(not(target_os = "macos"), allow(dead_code))]
pub(crate) fn bundle_identifier(name: &str) -> String {
    let slug: Vec<String> = name
        .to_ascii_lowercase()
        .split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|part| !part.is_empty())
        .map(str::to_string)
        .collect();
    let slug = if slug.is_empty() {
        "app".to_string()
    } else {
        slug.join("-")
    };
    format!("local.goat.{slug}")
}

#[cfg_attr(not(target_os = "macos"), allow(dead_code))]
fn xml_escape(text: &str) -> String {
    text.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
}

/// The `Info.plist` of the app `name`.
#[cfg_attr(not(target_os = "macos"), allow(dead_code))]
fn info_plist(name: &str) -> String {
    let (id, name) = (bundle_identifier(name), xml_escape(name));
    format!(
        r#"<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
	<key>CFBundleExecutable</key>
	<string>{name}</string>
	<key>CFBundleIdentifier</key>
	<string>{id}</string>
	<key>CFBundleName</key>
	<string>{name}</string>
	<key>CFBundleDisplayName</key>
	<string>{name}</string>
	<key>CFBundlePackageType</key>
	<string>APPL</string>
	<key>CFBundleIconFile</key>
	<string>AppIcon</string>
	<key>LSMinimumSystemVersion</key>
	<string>13.0</string>
	<key>NSHighResolutionCapable</key>
	<true/>
</dict>
</plist>
"#
    )
}

/// The `Info.plist` of the iOS app `name` for `platform`. A launch screen with
/// no content gives the app the whole screen, and a scene manifest opts in to
/// the scene lifecycle that current iOS requires. The icon keys name the set
/// `actool` compiles into `Assets.car`.
#[cfg(target_os = "macos")]
fn ios_info_plist(name: &str, platform: Platform) -> String {
    let (id, name) = (bundle_identifier(name), xml_escape(name));
    let supported = match platform {
        Platform::IosDevice => "iPhoneOS",
        _ => "iPhoneSimulator",
    };
    format!(
        r#"<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
	<key>CFBundleExecutable</key>
	<string>{name}</string>
	<key>CFBundleIdentifier</key>
	<string>{id}</string>
	<key>CFBundleName</key>
	<string>{name}</string>
	<key>CFBundleDisplayName</key>
	<string>{name}</string>
	<key>CFBundlePackageType</key>
	<string>APPL</string>
	<key>CFBundleShortVersionString</key>
	<string>1.0</string>
	<key>CFBundleVersion</key>
	<string>1</string>
	<key>CFBundleSupportedPlatforms</key>
	<array>
		<string>{supported}</string>
	</array>
	<key>UIRequiredDeviceCapabilities</key>
	<array>
		<string>arm64</string>
	</array>
	<key>CFBundleIcons</key>
	<dict>
		<key>CFBundlePrimaryIcon</key>
		<dict>
			<key>CFBundleIconFiles</key>
			<array>
				<string>AppIcon60x60</string>
			</array>
			<key>CFBundleIconName</key>
			<string>AppIcon</string>
		</dict>
	</dict>
	<key>CFBundleIcons~ipad</key>
	<dict>
		<key>CFBundlePrimaryIcon</key>
		<dict>
			<key>CFBundleIconFiles</key>
			<array>
				<string>AppIcon60x60</string>
				<string>AppIcon76x76</string>
			</array>
			<key>CFBundleIconName</key>
			<string>AppIcon</string>
		</dict>
	</dict>
	<key>MinimumOSVersion</key>
	<string>{IOS_MINIMUM}</string>
	<key>UIDeviceFamily</key>
	<array>
		<integer>1</integer>
		<integer>2</integer>
	</array>
	<key>UIApplicationSceneManifest</key>
	<dict>
		<key>UIApplicationSupportsMultipleScenes</key>
		<false/>
		<key>UISceneConfigurations</key>
		<dict/>
	</dict>
	<key>UILaunchScreen</key>
	<dict/>
	<key>UISupportedInterfaceOrientations</key>
	<array>
		<string>UIInterfaceOrientationPortrait</string>
		<string>UIInterfaceOrientationLandscapeLeft</string>
		<string>UIInterfaceOrientationLandscapeRight</string>
	</array>
</dict>
</plist>
"#
    )
}

/// Whether `out` names an app bundle.
pub fn is_app_path(out: &Path) -> bool {
    out.extension().is_some_and(|ext| ext == "app")
}

#[cfg(not(target_os = "macos"))]
pub fn bundle_for(_: Platform, _: &str, _: &str, _: &Path, _: &Toolchain) -> Result<(), String> {
    Err("goat build writes .app bundles on macOS only".to_string())
}

/// Removes the bundle at `app` if goat made it, and refuses anything else there
/// (another app, a file, a symlink) so a mistyped `-o` cannot delete it. A
/// symlink is never followed.
#[cfg(target_os = "macos")]
fn clear_previous_bundle(app: &Path) -> Result<(), String> {
    let Ok(meta) = std::fs::symlink_metadata(app) else {
        return Ok(());
    };
    let made_by_goat = meta.is_dir()
        && ["Contents/Info.plist", "Info.plist"].iter().any(|plist| {
            std::fs::read_to_string(app.join(plist)).is_ok_and(|plist| {
                plist
                    .split_once("<key>CFBundleIdentifier</key>")
                    .and_then(|(_, rest)| rest.split_once("<string>"))
                    .is_some_and(|(_, id)| id.starts_with("local.goat."))
            })
        });
    if !made_by_goat {
        return Err(format!(
            "{} already exists and wasn't made by goat; choose another name or remove it yourself",
            app.display()
        ));
    }
    std::fs::remove_dir_all(app).map_err(|e| format!("cannot replace {}: {e}", app.display()))
}

/// Writes the interactive program `ll` as a macOS app bundle `app`.
pub fn bundle(ll: &str, source: &str, app: &Path, toolchain: &Toolchain) -> Result<(), String> {
    bundle_for(Platform::Macos, ll, source, app, toolchain)
}

/// Writes the interactive program `ll` as the app bundle `app` for `platform`:
/// the executable and an `Info.plist` (and on macOS the default icon), all
/// signed ad hoc so the system will run it.
#[cfg(target_os = "macos")]
pub fn bundle_for(
    platform: Platform,
    ll: &str,
    source: &str,
    app: &Path,
    toolchain: &Toolchain,
) -> Result<(), String> {
    use goat_native::appkit;
    if !is_interactive(ll) {
        return Err(
            "a .app needs an interactive program (one with init, update and draw); \
             a run-once program builds as a plain executable, so drop the .app from -o"
                .to_string(),
        );
    }
    let name = app
        .file_stem()
        .and_then(|stem| stem.to_str())
        .filter(|stem| !stem.is_empty())
        .ok_or_else(|| format!("{} has no name to give the app", app.display()))?;
    const CODESIGN: &str = "/usr/bin/codesign";
    if !Path::new(CODESIGN).is_file() {
        return Err(format!(
            "goat build needs {CODESIGN} to sign a .app, which is missing"
        ));
    }
    clear_previous_bundle(app)?;
    let (executable_dir, resources) = match platform {
        Platform::Macos => (app.join("Contents/MacOS"), app.join("Contents/Resources")),
        Platform::IosSimulator | Platform::IosDevice => (app.to_path_buf(), app.to_path_buf()),
    };
    for dir in [&executable_dir, &resources] {
        std::fs::create_dir_all(dir).map_err(|e| format!("cannot make {}: {e}", dir.display()))?;
    }
    if let Err(failure) =
        link_interactive_for(platform, ll, source, &executable_dir.join(name), toolchain)
    {
        let _ = std::fs::remove_dir_all(app);
        return Err(failure);
    }
    let files = match platform {
        Platform::Macos => vec![
            (
                app.join("Contents/Info.plist"),
                info_plist(name).into_bytes(),
            ),
            (resources.join("AppIcon.icns"), appkit::ICON.to_vec()),
        ],
        Platform::IosSimulator | Platform::IosDevice => vec![(
            app.join("Info.plist"),
            ios_info_plist(name, platform).into_bytes(),
        )],
    };
    for (path, bytes) in files {
        std::fs::write(&path, bytes)
            .map_err(|e| format!("cannot write {}: {e}", path.display()))?;
    }
    if platform.is_ios()
        && let Err(failure) = compile_icon(platform, app)
    {
        let _ = std::fs::remove_dir_all(app);
        return Err(failure);
    }
    run(
        Command::new(CODESIGN)
            .args(["--force", "--sign", "-"])
            .arg(app),
        "codesign",
    )
}

/// Writes the host's asset catalog into `dir`, as `dir/Assets.xcassets`.
#[cfg(target_os = "macos")]
pub(crate) fn write_assets(dir: &Path) -> Result<PathBuf, String> {
    let catalog = dir.join("Assets.xcassets");
    for (path, bytes) in goat_native::uikit::ASSETS {
        let path = catalog.join(path);
        std::fs::create_dir_all(path.parent().expect("an asset has a directory"))
            .and_then(|()| std::fs::write(&path, bytes))
            .map_err(|e| format!("cannot write {}: {e}", path.display()))?;
    }
    Ok(catalog)
}

/// Compiles the app icon into the iOS bundle `app` with `actool`, which ships
/// with Xcode.
#[cfg(target_os = "macos")]
fn compile_icon(platform: Platform, app: &Path) -> Result<(), String> {
    let scratch =
        tempfile::tempdir().map_err(|e| format!("cannot make a temporary directory: {e}"))?;
    let catalog = write_assets(scratch.path())?;
    run(
        Command::new("xcrun")
            .args(["actool", "--compile"])
            .arg(app)
            .args(["--platform", platform.sdk_name()])
            .args(["--minimum-deployment-target", IOS_MINIMUM])
            .args(["--app-icon", "AppIcon", "--target-device", "iphone"])
            .args(["--target-device", "ipad", "--output-partial-info-plist"])
            .arg(scratch.path().join("partial.plist"))
            .arg(catalog),
        "actool",
    )
}

/// Links `ll`, the IR of `source`, into the executable `out`.
pub fn link(ll: &str, source: &str, out: &Path, toolchain: &Toolchain) -> Result<(), String> {
    if is_interactive(ll) {
        return link_interactive(ll, source, out, toolchain);
    }
    let clang = toolchain.find_clang()?;
    let dir = tempfile::tempdir().map_err(|e| format!("cannot make a temporary directory: {e}"))?;
    let lib = toolchain.find_static_lib(dir.path())?;
    let (ll_path, c_path) = (dir.path().join("program.ll"), dir.path().join("entry.c"));
    for (path, text) in [(&ll_path, ll), (&c_path, &entry_c(source, ll))] {
        std::fs::write(path, text).map_err(|e| format!("cannot write {}: {e}", path.display()))?;
    }
    let output = toolchain
        .command(&clang)
        .arg("-O2")
        .args(&toolchain.clang_extra)
        .args(["-x", "ir"])
        .arg(&ll_path)
        .args(["-x", "c"])
        .arg(&c_path)
        .args(["-x", "none"])
        .arg(&lib)
        .args(SYSTEM_LIBS)
        .arg("-o")
        .arg(out)
        .output()
        .map_err(|e| format!("cannot run {clang}: {e}"))?;
    if output.status.success() {
        Ok(())
    } else {
        Err(format!(
            "{clang} failed:\n{}",
            String::from_utf8_lossy(&output.stderr)
        ))
    }
}

fn link_interactive(
    ll: &str,
    source: &str,
    out: &Path,
    toolchain: &Toolchain,
) -> Result<(), String> {
    link_interactive_for(Platform::Macos, ll, source, out, toolchain)
}

#[cfg(not(target_os = "macos"))]
fn link_interactive_for(
    _: Platform,
    _: &str,
    _: &str,
    _: &Path,
    _: &Toolchain,
) -> Result<(), String> {
    Err(
        "goat build does not support interactive programs on this platform yet: \
         their window host is AppKit, so they build on macOS only"
            .to_string(),
    )
}

/// The C file that defines the program's exports and source for the window
/// host to start.
#[cfg(target_os = "macos")]
pub(crate) fn interactive_entry_c(source: &str, events: &[&str]) -> String {
    let mut bytes: Vec<String> = source.bytes().map(|byte| byte.to_string()).collect();
    bytes.push("0".to_string());
    let mut c = String::from(
        "#include \"goat_host.h\"\n\
         int32_t goat_attach(const void *, void *, void *);\n\
         void *goat_setup(const void *, void *, void *);\n\
         void *goat_update(const void *, void *, void *, void *, void *);\n\
         void goat_draw(const void *, void *, void *, void *);\n\
         void *goat_alloc(const void *, void *, void *, uint32_t);\n",
    );
    for label in events {
        c += &format!("void *goat_event_{label}();\n");
    }
    c += "static const GoatEvent events[] = {\n";
    for label in events {
        c += &format!("    {{\"{label}\", (const void *)goat_event_{label}}},\n");
    }
    c += &format!(
        "    {{0, 0}}\n}};\n\
         const GoatProgram goat_program = {{goat_attach, goat_setup, goat_update, goat_draw, \
         goat_alloc, events, {}}};\n\
         static const uint8_t source[] = {{{}}};\n\
         const GoatSource goat_source = {{source, sizeof source - 1}};\n",
        events.len(),
        bytes.join(",")
    );
    c
}

#[cfg(target_os = "macos")]
fn run(command: &mut Command, name: &str) -> Result<(), String> {
    let output = command
        .output()
        .map_err(|e| format!("cannot run {name}: {e}"))?;
    if output.status.success() {
        Ok(())
    } else {
        Err(format!(
            "{name} failed:\n{}",
            String::from_utf8_lossy(&output.stderr)
        ))
    }
}

/// The directory holding compiled AppKit host objects: `$GOAT_CACHE_DIR`, else
/// `~/Library/Caches/goat`. `None` when neither is available, which only costs
/// the cache.
#[cfg(target_os = "macos")]
fn host_cache_dir() -> Option<PathBuf> {
    std::env::var_os("GOAT_CACHE_DIR")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME").map(|home| PathBuf::from(home).join("Library/Caches/goat"))
        })
}

/// The flags that make the host object, which are part of its cache key.
#[cfg(target_os = "macos")]
const SWIFT_HOST_FLAGS: [&str; 6] = [
    "-O",
    "-whole-module-optimization",
    "-swift-version",
    "5",
    "-module-name",
    "GoatHost",
];

/// What a compiled host object depends on: the swiftc that built it, its
/// flags and every source it reads.
#[cfg(target_os = "macos")]
fn host_object_key(swiftc: &str, platform: Platform, target: &[String]) -> Result<String, String> {
    use std::hash::{Hash, Hasher};
    let (header, swift) = platform.host_sources();
    let version = Command::new(swiftc)
        .arg("--version")
        .output()
        .map_err(|e| format!("cannot run {swiftc}: {e}"))?;
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    (&version.stdout, SWIFT_HOST_FLAGS, target, header, swift).hash(&mut hasher);
    Ok(format!("{:016x}", hasher.finish()))
}

/// The compiled window host of `platform`, and whether the cache already had
/// it. The host is the same for every program, so `swiftc` compiles it once per
/// source and compiler version; a cache that cannot be written falls back to
/// the object in `scratch`.
#[cfg(target_os = "macos")]
fn host_object(
    toolchain: &Toolchain,
    swiftc: &str,
    platform: Platform,
    cache: Option<PathBuf>,
    scratch: &Path,
) -> Result<(PathBuf, bool), String> {
    let target = platform.target_flags(false)?;
    let cached = cache.map(|dir| {
        dir.join(format!(
            "{}-host-{}.o",
            platform.host_name(),
            host_object_key(swiftc, platform, &target).unwrap_or_default()
        ))
    });
    if let Some(path) = cached.as_ref().filter(|path| path.exists()) {
        return Ok((path.clone(), true));
    }
    let ((header, header_text), swift) = platform.host_sources();
    let sources = scratch.join("host");
    std::fs::create_dir_all(&sources)
        .map_err(|e| format!("cannot make {}: {e}", sources.display()))?;
    let mut files = vec![(sources.join(header), header_text)];
    files.extend(swift.iter().map(|(name, text)| (sources.join(name), *text)));
    for (path, text) in &files {
        std::fs::write(path, text).map_err(|e| format!("cannot write {}: {e}", path.display()))?;
    }
    let object = scratch.join("host.o");
    run(
        toolchain
            .command(swiftc)
            .args(SWIFT_HOST_FLAGS)
            .args(&target)
            .arg("-c")
            .arg("-import-objc-header")
            .arg(sources.join(header))
            .args(swift.iter().map(|(name, _)| sources.join(name)))
            .arg("-o")
            .arg(&object),
        swiftc,
    )?;
    Ok((store_host_object(cached, &object).unwrap_or(object), false))
}

/// Moves `object` into the cache at `path` by copy then rename, so a build
/// racing this one never reads half an object. `None` when the cache is
/// unavailable.
#[cfg(target_os = "macos")]
fn store_host_object(path: Option<PathBuf>, object: &Path) -> Option<PathBuf> {
    let path = path?;
    let staged = path.with_extension(format!("tmp{}", std::process::id()));
    std::fs::create_dir_all(path.parent()?).ok()?;
    std::fs::copy(object, &staged).ok()?;
    std::fs::rename(&staged, &path).ok()?;
    Some(path)
}

/// Links an interactive program with the window host of `platform`
/// (`goat_native::appkit` or `uikit`): clang compiles the program and its entry
/// code, and `swiftc` links them with the host and the runtime library.
#[cfg(target_os = "macos")]
fn link_interactive_for(
    platform: Platform,
    ll: &str,
    source: &str,
    out: &Path,
    toolchain: &Toolchain,
) -> Result<(), String> {
    let (clang, swiftc) = (toolchain.find_clang()?, toolchain.find_swiftc()?);
    let dir = tempfile::tempdir().map_err(|e| format!("cannot make a temporary directory: {e}"))?;
    let lib = toolchain.find_platform_lib(platform, dir.path())?;
    let at = |name: &str| dir.path().join(name);
    let ((header, header_text), _) = platform.host_sources();
    let files = [
        (at("program.ll"), ll.to_string()),
        (
            at("entry.c"),
            interactive_entry_c(source, &event_labels(ll)),
        ),
        (at(header), header_text.to_string()),
    ];
    for (path, text) in &files {
        std::fs::write(path, text).map_err(|e| format!("cannot write {}: {e}", path.display()))?;
    }
    let (host, _) = host_object(toolchain, &swiftc, platform, host_cache_dir(), dir.path())?;
    let (clang_target, swift_target) =
        (platform.target_flags(true)?, platform.target_flags(false)?);
    run(
        toolchain
            .command(&clang)
            .args(&clang_target)
            .args(["-O2", "-c", "-x", "ir"])
            .arg(at("program.ll"))
            .arg("-o")
            .arg(at("program.o")),
        &clang,
    )?;
    run(
        toolchain
            .command(&clang)
            .args(&clang_target)
            .args(["-O2", "-c", "-I"])
            .arg(dir.path())
            .arg(at("entry.c"))
            .arg("-o")
            .arg(at("entry.o")),
        &clang,
    )?;
    run(
        toolchain
            .command(&swiftc)
            .args(&swift_target)
            .arg(&host)
            .args([at("program.o"), at("entry.o")])
            .arg(&lib)
            .args([
                "-framework",
                platform.framework(),
                "-liconv",
                "-Xlinker",
                "-dead_strip",
                "-o",
            ])
            .arg(out),
        &swiftc,
    )
}

#[cfg(all(test, target_os = "macos"))]
mod tests {
    use super::*;

    #[test]
    fn the_second_host_build_reuses_the_cached_object() {
        let toolchain = Toolchain::from_env();
        let Ok(swiftc) = toolchain.find_swiftc() else {
            eprintln!("skipped: swiftc is not installed");
            return;
        };
        let cache = tempfile::tempdir().unwrap();
        let build = |scratch: &Path| {
            host_object(
                &toolchain,
                &swiftc,
                Platform::Macos,
                Some(cache.path().to_path_buf()),
                scratch,
            )
        };
        let (first_scratch, second_scratch) =
            (tempfile::tempdir().unwrap(), tempfile::tempdir().unwrap());
        let (first, hit) = build(first_scratch.path()).unwrap();
        assert!(!hit, "an empty cache cannot hit");
        assert!(
            first.starts_with(cache.path()),
            "the object is stored in the cache"
        );
        let (second, hit) = build(second_scratch.path()).unwrap();
        assert!(hit, "the second build finds the first one's object");
        assert_eq!(first, second);
        assert!(
            !second_scratch.path().join("host.o").exists(),
            "a hit runs no compiler"
        );
    }

    #[test]
    fn a_cache_that_cannot_be_written_still_yields_an_object() {
        let toolchain = Toolchain::from_env();
        let Ok(swiftc) = toolchain.find_swiftc() else {
            return;
        };
        let scratch = tempfile::tempdir().unwrap();
        let blocked = scratch.path().join("file");
        std::fs::write(&blocked, "").unwrap();
        let (object, hit) = host_object(
            &toolchain,
            &swiftc,
            Platform::Macos,
            Some(blocked.join("cache")),
            scratch.path(),
        )
        .unwrap();
        assert!(!hit && object.exists());
    }
}

#[cfg(test)]
mod toolchain_tests {
    use super::*;

    #[test]
    fn a_named_sdk_reaches_the_command_and_not_this_process() {
        let toolchain = Toolchain {
            sdk: Some(PathBuf::from("/some/sdk")),
            ..Toolchain::default()
        };
        let command = toolchain.command("clang");
        let sdk = command
            .get_envs()
            .find(|(name, _)| *name == "SDKROOT")
            .and_then(|(_, value)| value);
        assert_eq!(sdk, Some(std::ffi::OsStr::new("/some/sdk")));
        assert_ne!(
            std::env::var_os("SDKROOT"),
            Some(std::ffi::OsString::from("/some/sdk"))
        );
    }

    #[test]
    fn extra_clang_flags_split_on_whitespace() {
        assert_eq!(
            split_flags(" -fsanitize=thread  -g\n"),
            ["-fsanitize=thread", "-g"]
        );
        assert!(split_flags("").is_empty());
    }

    #[test]
    fn a_named_clang_that_does_not_run_is_an_error_not_a_search() {
        let toolchain = Toolchain {
            clang: Some("no-such-clang".into()),
            ..Toolchain::default()
        };
        assert!(
            toolchain
                .find_clang()
                .unwrap_err()
                .contains("no-such-clang")
        );
    }
}

#[cfg(test)]
mod platform_tests {
    use super::*;

    #[test]
    fn the_simulator_and_devices_are_named_by_target() {
        assert_eq!(Platform::parse("ios-sim"), Some(Platform::IosSimulator));
        assert_eq!(Platform::parse("ios"), Some(Platform::IosDevice));
        assert_eq!(Platform::parse("desktop"), None);
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn the_ios_plist_opts_in_to_scenes_and_names_the_simulator() {
        let plist = ios_info_plist("Catch & Gold", Platform::IosSimulator);
        for wanted in [
            "<string>local.goat.catch-gold</string>",
            "<string>Catch &amp; Gold</string>",
            "UIApplicationSceneManifest",
            "<string>iPhoneSimulator</string>",
            "<string>AppIcon</string>",
        ] {
            assert!(plist.contains(wanted), "{wanted} in {plist}");
        }
        let device = ios_info_plist("Catch", Platform::IosDevice);
        assert!(device.contains("<string>iPhoneOS</string>"), "{device}");
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn a_named_target_runtime_that_is_missing_is_named() {
        let toolchain = Toolchain {
            target_lib: Some("/no/such/lib.a".into()),
            ..Toolchain::default()
        };
        let err = toolchain
            .find_platform_lib(Platform::IosSimulator, Path::new("."))
            .unwrap_err();
        assert!(
            err.contains("GOAT_TARGET_NATIVE_LIB is /no/such/lib.a"),
            "{err}"
        );
    }
}
