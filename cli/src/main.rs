//! `goat` — the command-line driver.
//!
//! - `goat check FILE`   parse and type-check, printing the program's type.
//! - `goat build [--turtle|--canvas] FILE [-o OUT]`  compile to a native
//!   executable: LLVM IR linked by clang with `libgoat_native.a`, which this
//!   executable carries; `$GOAT_NATIVE_LIB` or a copy beside it takes
//!   precedence. `$GOAT_CLANG` names the clang to use. The
//!   executable takes `-o OUT.svg`. With `-o NAME.app` an interactive program
//!   becomes a signed macOS app bundle (ADR 0043). An interactive program (`init`, `update`,
//!   `draw`) opens a window on macOS, where `swiftc` (`$GOAT_SWIFTC`) builds
//!   its AppKit host. `--target ios-sim -o NAME.app` builds the same program
//!   as an iOS simulator app with a UIKit host, linked with a runtime built for
//!   `aarch64-apple-ios-sim` (`$GOAT_TARGET_NATIVE_LIB`); `--target ios` does
//!   so for devices (`aarch64-apple-ios`), and `--target ios --xcode -o NAME`
//!   writes an Xcode project to sign and run on a device. The vocabulary is the canvas's (`Frame`, `Dot`, ...) or
//!   the turtle's, read from the names the program uses; a program that names
//!   neither is the turtle's, and one that names both is an error. `--turtle`
//!   and `--canvas` choose instead, for `run` as well. Release builds are
//!   machine code; wasm is for development (ADR 0042).
//! - `goat build --target embedded --board c3|c6|rp2040 FILE [-o OUT.o]`  compile to a
//!   RISC-V (Thumb-1 for the RP2040) object for that board, which its firmware
//!   links with the board's natives (`firmware/{esp32,rp2040}/build.sh --release`).
//!   It needs `llc` with the RISC-V and ARM targets: `rustup component add
//!   llvm-tools`, or `$GOAT_LLC`.
//! - `goat build --wasm FILE [-o OUT]`  compile to a WebAssembly module, which
//!   needs no clang. `--native` is accepted and changes nothing.
//! - `goat run FILE [-o OUT.svg] [--timeout MS]`  compile and run under
//!   wasmtime; `-o` saves the turtle's drawing as an SVG. A program runs as
//!   long as it likes unless `--timeout` bounds it; `Ctrl-C` stops it either way.
//!   A canvas program is sent 60 `Frame` events and drawn once; it prints the
//!   frame count, and `-o` saves that last picture as an SVG.
//!
//! - `goat run FILE --interpret`  run a program that prints on the MIR reference interpreter
//!   instead of compiling it; the benchmark harness (`bench/`) uses it as an engine.
//! - `goat fmt [--check] FILE...`  lay each file out in the one house style
//!   (ADR 0041), rewriting it in place; with `--check`, change nothing and
//!   fail if a file is not already formatted.
//! - `goat wit FILE.wit [--world NAME]`  print the `foreign` declarations for what
//!   a host's WIT world imports; what cannot cross the boundary yet is listed on
//!   stderr.
//!
//! `build --wasm` and `run` take `--target desktop|embedded` (default `desktop`):
//! `embedded` makes an `Int` an `i32` and a `Float` an `f32`; with it,
//! `--board c6|c3|rp2040` sizes the heap arena and call depth for that board
//! (ADR 0029).

use goat::hosts::detect::detect;
use goat::{EmbeddedLimits, HostInterface, HostKind, Profile, Target};
use goat_cli::board_build::BoardTarget;
use goat_cli::native_build::Platform;
use goat_cli::turtle::TurtleHost;
use goat_wasmtime::canvas::{Canvas, Event, to_svg};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Duration;
use std::{env, fs};

fn main() -> ExitCode {
    goat_cli::native_build::embed_static_lib(include_bytes!(concat!(
        env!("OUT_DIR"),
        "/libgoat_native.a"
    )));
    let args: Vec<String> = env::args().collect();
    match run(&args) {
        Ok(code) => code,
        Err(message) => {
            eprintln!("goat: {message}");
            ExitCode::FAILURE
        }
    }
}

const BUILD_USAGE: &str = "usage: goat build FILE [-o OUT] [--turtle|--canvas] [--target ios-sim|ios [--xcode]] | goat build --target embedded --board c3|c6|rp2040 FILE [-o OUT.o] | goat build --wasm FILE [-o OUT] [--target desktop|embedded] [--board c6|c3|rp2040]";

fn run(args: &[String]) -> Result<ExitCode, String> {
    let command = args.get(1).map(String::as_str);
    match command {
        Some("check") => {
            let file = args.get(2).ok_or("usage: goat check FILE")?;
            let source = read(file)?;
            let host = HostInterface::of(HostKind::Turtle);
            let (ty, warnings) = goat::check(&source, &host)
                .map_err(|errors| render_errors(file, &source, host.prelude(), &errors))?;
            print_warnings(file, &source, host.prelude(), &warnings);
            println!("{ty}");
            Ok(ExitCode::SUCCESS)
        }
        Some("build") => {
            let flags = &args[2..];
            let file = positional(flags).ok_or(BUILD_USAGE)?;
            if flags.iter().any(|a| a == "--wasm") {
                build_wasm(file, flags)
            } else if parse_target_flag(flags).ok() == Some(Profile::Embedded) {
                build_board(file, flags)
            } else {
                let source = read(file)?;
                let host = choose_host(file, &source, flags)?;
                build_native(file, &source, flags, host)
            }
        }
        Some("run") => {
            let file = args
                .get(2)
                .ok_or("usage: goat run FILE [-o OUT.svg] [--timeout MS]")?;
            let source = read(file)?;
            if args[3..].iter().any(|a| a == "--interpret") {
                for line in goat_cli::interpret::run(&source)? {
                    println!("{line}");
                }
                return Ok(ExitCode::SUCCESS);
            }
            if choose_host(file, &source, &args[3..])? == HostKind::Canvas {
                return run_canvas(file, &source, parse_out_flag(&args[3..]));
            }
            let wasm = build(
                file,
                parse_target_flag(&args[3..])?,
                parse_board_flag(&args[3..])?,
                if goat_wasmtime::threads_available() {
                    Runtime::Threads
                } else {
                    Runtime::Pulley
                },
            )?;
            let timeout = parse_timeout_flag(&args[3..])?;
            run_program(&wasm, &source, parse_out_flag(&args[3..]), timeout)
        }
        Some("fmt") => format_files(&args[2..]),
        Some("wit") => {
            let file = args
                .get(2)
                .ok_or("usage: goat wit FILE.wit [--world NAME]")?;
            let world = args[3..]
                .windows(2)
                .find(|w| w[0] == "--world")
                .map(|w| w[1].as_str());
            let generated = goat_cli::wit::foreign_declarations(&read(file)?, world)
                .map_err(|e| format!("{file}: {e}"))?;
            print!("{}", generated.source);
            for skipped in &generated.unmapped {
                eprintln!("goat: skipped {}: {}", skipped.path, skipped.reason);
            }
            Ok(ExitCode::SUCCESS)
        }
        _ => {
            eprintln!(
                "usage: goat <check|build|run|fmt|wit> FILE [-o OUT] [--wasm] [--target desktop|embedded] [--board c6|c3|rp2040] [--timeout MS]"
            );
            Ok(ExitCode::FAILURE)
        }
    }
}

/// `goat build`: link the program into an executable that prints to stdout,
/// reports a trap as `goat run` does, and takes `-o FILE.svg` for the turtle's
/// drawing. The executable is `OUT`, or the file's name without its extension.
fn build_native(
    file: &str,
    source: &str,
    flags: &[String],
    host: HostKind,
) -> Result<ExitCode, String> {
    let platform = parse_native_platform(flags)?;
    if flags.iter().any(|a| a == "--board") {
        return Err("--board sizes a WebAssembly module: add --wasm to build one".to_string());
    }
    let ll = goat_cli::native_build::emit_ir(source, host).map_err(|errors| {
        render_errors(file, source, HostInterface::of(host).prelude(), &errors)
    })?;
    let toolchain = goat_cli::native_build::Toolchain::from_env();
    let xcode = flags.iter().any(|a| a == "--xcode");
    if xcode && platform != Platform::IosDevice {
        return Err("--xcode exports an Xcode project of an iOS app: add --target ios".to_string());
    }
    if xcode {
        let out = parse_out_flag(flags).unwrap_or_else(|| Path::new(file).with_extension(""));
        if goat_cli::native_build::is_app_path(&out) {
            return Err(format!(
                "--xcode writes a project folder: name the output Name, not {}",
                out.display()
            ));
        }
        export_xcode_project(&ll, source, &out, &toolchain)?;
        eprintln!("goat: wrote {}", out.display());
        return Ok(ExitCode::SUCCESS);
    }
    if platform != Platform::Macos {
        let out = parse_out_flag(flags).unwrap_or_else(|| Path::new(file).with_extension("app"));
        if !goat_cli::native_build::is_app_path(&out) {
            return Err(format!(
                "--target {} builds an app: name the output Name.app, not {}",
                parse_target_name(flags),
                out.display()
            ));
        }
        goat_cli::native_build::bundle_for(platform, &ll, source, &out, &toolchain)?;
        eprintln!("goat: wrote {}", out.display());
        return Ok(ExitCode::SUCCESS);
    }
    let out = parse_out_flag(flags).unwrap_or_else(|| Path::new(file).with_extension(""));
    if goat_cli::native_build::is_app_path(&out) {
        goat_cli::native_build::bundle(&ll, source, &out, &toolchain)?;
    } else {
        goat_cli::native_build::link(&ll, source, &out, &toolchain)?;
    }
    eprintln!("goat: wrote {}", out.display());
    Ok(ExitCode::SUCCESS)
}

/// `goat build --target embedded --board B`: write the program as a relocatable
/// object for board `B`, which the board's firmware links (see `firmware/`).
fn build_board(file: &str, flags: &[String]) -> Result<ExitCode, String> {
    let name = board_name(flags)
        .ok_or("--target embedded needs --board c3|c6|rp2040 for machine code (or add --wasm for a WebAssembly module)")?;
    let board = BoardTarget::named(name)?;
    let source = read(file)?;
    let host = HostInterface::of(HostKind::Turtle);
    let ll = goat_cli::board_build::emit_ir(&source, &board)
        .map_err(|errors| render_errors(file, &source, host.prelude(), &errors))?;
    let object = goat_cli::board_build::compile_object(&ll, &board)?;
    let out = parse_out_flag(flags).unwrap_or_else(|| Path::new(file).with_extension("o"));
    fs::write(&out, object).map_err(|e| format!("cannot write {}: {e}", out.display()))?;
    eprintln!("goat: wrote {}", out.display());
    Ok(ExitCode::SUCCESS)
}

fn board_name(args: &[String]) -> Option<&str> {
    let at = args.iter().position(|a| a == "--board")?;
    args.get(at + 1).map(String::as_str)
}

#[cfg(target_os = "macos")]
fn export_xcode_project(
    ll: &str,
    source: &str,
    out: &Path,
    toolchain: &goat_cli::native_build::Toolchain,
) -> Result<(), String> {
    goat_cli::ios_project::export(ll, source, out, toolchain)
}

#[cfg(not(target_os = "macos"))]
fn export_xcode_project(
    _: &str,
    _: &str,
    _: &Path,
    _: &goat_cli::native_build::Toolchain,
) -> Result<(), String> {
    Err("goat build writes Xcode projects on macOS only".to_string())
}

fn parse_target_name(flags: &[String]) -> &str {
    flags
        .iter()
        .position(|a| a == "--target")
        .and_then(|at| flags.get(at + 1))
        .map_or("", String::as_str)
}

/// The platform `--target` names for a native build: the host's when it is
/// absent, the iOS simulator for `ios-sim`, iOS devices for `ios`.
fn parse_native_platform(flags: &[String]) -> Result<Platform, String> {
    let Some(at) = flags.iter().position(|a| a == "--target") else {
        return Ok(Platform::Macos);
    };
    flags
        .get(at + 1)
        .and_then(|name| Platform::parse(name))
        .ok_or_else(|| {
            "--target sizes a WebAssembly module (add --wasm to build one); \
             a native build takes --target ios-sim or ios"
                .to_string()
        })
}

/// `goat build --wasm`: write the program as a WebAssembly module.
fn build_wasm(file: &str, flags: &[String]) -> Result<ExitCode, String> {
    let out = parse_out_flag(flags).unwrap_or_else(|| default_output(file));
    let wasm = build(
        file,
        parse_target_flag(flags)?,
        parse_board_flag(flags)?,
        Runtime::Anywhere,
    )?;
    fs::write(&out, wasm).map_err(|e| format!("cannot write {}: {e}", out.display()))?;
    eprintln!("goat: wrote {}", out.display());
    Ok(ExitCode::SUCCESS)
}

/// The first argument that is neither a flag nor a flag's value.
fn positional(args: &[String]) -> Option<&String> {
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-o" | "--target" | "--board" | "--timeout" | "--world" => {
                it.next();
            }
            flag if flag.starts_with('-') => {}
            _ => return Some(a),
        }
    }
    None
}

/// The host `source` is written for: `--turtle` or `--canvas` in `flags` if
/// given, else what its names say.
fn choose_host(file: &str, source: &str, flags: &[String]) -> Result<HostKind, String> {
    let has = |flag: &str| flags.iter().any(|a| a == flag);
    match (has("--turtle"), has("--canvas")) {
        (true, true) => Err("--turtle and --canvas conflict: pick one".to_string()),
        (true, false) => Ok(HostKind::Turtle),
        (false, true) => Ok(HostKind::Canvas),
        (false, false) => detect(source).host().map(HostKind::from).map_err(|error| {
            let turtle = HostInterface::of(HostKind::Turtle);
            render_errors(file, source, turtle.prelude(), &[error])
        }),
    }
}

/// Run a canvas program headlessly: `FRAMES` `Frame` events, then one `draw`.
/// It prints the frame count; with `out`, the last picture is written there as
/// an SVG.
fn run_canvas(file: &str, source: &str, out: Option<PathBuf>) -> Result<ExitCode, String> {
    const FRAMES: u32 = 60;
    const FRAME_MS: f64 = 16.0;
    let host = HostInterface::of(HostKind::Canvas);
    let compiled = goat::compile(source, Target::Wasm(Profile::Desktop), &host)
        .map_err(|errors| render_errors(file, source, host.prelude(), &errors))?;
    let mut canvas = Canvas::new(&compiled.code)?;
    for _ in 0..FRAMES {
        canvas.send(&Event::Frame(FRAME_MS))?;
    }
    let picture = canvas.draw()?;
    let leaked = canvas.finish()?;
    if leaked != 0 {
        return Err(format!("the program leaked {leaked} heap blocks"));
    }
    println!("ran {FRAMES} frames");
    if let Some(path) = out {
        fs::write(&path, to_svg(&picture))
            .map_err(|e| format!("cannot write {}: {e}", path.display()))?;
    }
    Ok(ExitCode::SUCCESS)
}

/// `goat fmt`: format each file, or with `--check` only report the ones that
/// are not formatted. A file that does not lex has no edits and is left alone.
fn format_files(args: &[String]) -> Result<ExitCode, String> {
    let check = args.iter().any(|a| a == "--check");
    let files: Vec<&String> = args.iter().filter(|a| *a != "--check").collect();
    if files.is_empty() {
        return Err("usage: goat fmt [--check] FILE...".to_string());
    }
    let mut formatter = goat_wasmtime::format::Formatter::new()?;
    let mut unformatted = 0;
    for file in files {
        let source = read(file)?;
        let formatted = formatter.format(&source)?;
        if formatted == source {
            continue;
        }
        unformatted += 1;
        if check {
            eprintln!("goat: {file} is not formatted");
        } else {
            fs::write(file, formatted).map_err(|e| format!("cannot write {file}: {e}"))?;
            eprintln!("goat: formatted {file}");
        }
    }
    Ok(if check && unformatted > 0 {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    })
}

/// Run `wasm` under wasmtime with the turtle as its host and print what it
/// emitted. A trap becomes an error, so the process exits non-zero. With `out`,
/// the turtle's drawing is written there as an SVG. With `timeout`, a program
/// still running when it passes is stopped and reported as a trap.
fn run_program(
    wasm: &[u8],
    source: &str,
    out: Option<PathBuf>,
    timeout: Option<Duration>,
) -> Result<ExitCode, String> {
    let finished = goat_wasmtime::run_to_end_within(wasm, TurtleHost::default(), timeout)?;
    for line in &finished.printed {
        println!("{line}");
    }
    let turtle = finished.host;
    if let Err(stopped) = finished.result {
        return Err(goat::render_trap(source, &stopped.message, stopped.site));
    }
    Ok(if goat_cli::turtle::finish(&turtle, out.as_deref()) {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

fn read(file: &str) -> Result<String, String> {
    fs::read_to_string(file).map_err(|e| format!("cannot read {file}: {e}"))
}

fn render_errors(file: &str, source: &str, prelude: &str, errors: &[goat::GoatError]) -> String {
    let rendered: Vec<String> = errors.iter().map(|e| e.render(source, prelude)).collect();
    format!(
        "{} error(s) in {file}:\n{}",
        errors.len(),
        rendered.join("\n")
    )
}

fn print_warnings(file: &str, source: &str, prelude: &str, warnings: &[goat::GoatError]) {
    for warning in warnings {
        eprintln!("warning in {file}: {}", warning.render(source, prelude));
    }
}

/// The engine a compiled module is for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Runtime {
    /// Any: the plain module, which every runtime can load.
    Anywhere,
    /// An engine with wasm threads, so each `spawn` runs on a thread of its own.
    Threads,
    /// The Pulley interpreter, which counts references through host calls under a mutex.
    Pulley,
}

/// Compiles `file` to wasm for `runtime`; a desktop program only, since a board takes its own target.
fn build(
    file: &str,
    profile: Profile,
    board: Option<EmbeddedLimits>,
    runtime: Runtime,
) -> Result<Vec<u8>, String> {
    if board.is_some() && profile != Profile::Embedded {
        return Err("--board needs --target embedded".to_string());
    }
    let source = read(file)?;
    let target = match board {
        Some(limits) => Target::Embedded(limits),
        None if runtime == Runtime::Threads && profile == Profile::Desktop => Target::WasmThreads,
        None if runtime == Runtime::Pulley && profile == Profile::Desktop => Target::Pulley,
        None => Target::Wasm(profile),
    };
    let host = HostInterface::of(HostKind::Turtle);
    let compiled = goat::compile(&source, target, &host)
        .map_err(|errors| render_errors(file, &source, host.prelude(), &errors))?;
    print_warnings(file, &source, host.prelude(), &compiled.warnings);
    Ok(compiled.code)
}

fn parse_out_flag(args: &[String]) -> Option<PathBuf> {
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if a == "-o" {
            return it.next().map(PathBuf::from);
        }
    }
    None
}

fn parse_target_flag(args: &[String]) -> Result<Profile, String> {
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if a == "--target" {
            return match it.next().map(String::as_str) {
                Some("desktop") => Ok(Profile::Desktop),
                Some("embedded") => Ok(Profile::Embedded),
                _ => Err("--target takes desktop or embedded".to_string()),
            };
        }
    }
    Ok(Profile::Desktop)
}

fn parse_board_flag(args: &[String]) -> Result<Option<EmbeddedLimits>, String> {
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if a == "--board" {
            return match it.next().map(String::as_str) {
                Some("c6") => Ok(Some(EmbeddedLimits::C6)),
                Some("c3") => Ok(Some(EmbeddedLimits::C3)),
                Some("rp2040") => Ok(Some(EmbeddedLimits::RP2040)),
                _ => Err("--board takes c6, c3 or rp2040".to_string()),
            };
        }
    }
    Ok(None)
}

fn parse_timeout_flag(args: &[String]) -> Result<Option<Duration>, String> {
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if a == "--timeout" {
            return match it.next().map(|ms| ms.parse::<u64>()) {
                Some(Ok(ms)) if ms > 0 => Ok(Some(Duration::from_millis(ms))),
                _ => Err("--timeout takes a positive number of milliseconds".to_string()),
            };
        }
    }
    Ok(None)
}

fn default_output(file: &str) -> PathBuf {
    Path::new(file).with_extension("wasm")
}
