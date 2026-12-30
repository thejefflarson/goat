//! `goat build --target embedded --board c3|c6|rp2040`: compile a program to a
//! relocatable object that a board's firmware links with its natives
//! (ADR 0042). The LLVM backend emits IR for the embedded profile, and `llc`
//! turns it into machine code; no C compiler or linker is involved, because the
//! firmware crate links the object.

use goat::{Abi, EmbeddedLimits, Target};
use goat_board::{Chip, Native, TABLE};
use goat_checker::board::BoardFunction;
use goat_checker::hir::Boundary;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

/// What `llc` needs to emit code for a board.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoardTarget {
    pub name: &'static str,
    chip: Chip,
    pub limits: EmbeddedLimits,
    pub abi: Abi,
    triple: &'static str,
    cpu_flags: &'static [&'static str],
}

/// RV32IMC, the ESP32-C3.
const C3: BoardTarget = BoardTarget {
    name: "c3",
    chip: Chip::C3,
    limits: EmbeddedLimits::C3,
    abi: Abi::RISCV32,
    triple: "riscv32-unknown-none-elf",
    cpu_flags: &["-mattr=+m,+c,+zicsr,+zifencei", "-target-abi=ilp32"],
};

/// RV32IMAC, the ESP32-C6.
const C6: BoardTarget = BoardTarget {
    name: "c6",
    chip: Chip::C6,
    limits: EmbeddedLimits::C6,
    cpu_flags: &["-mattr=+m,+a,+c,+zicsr,+zifencei", "-target-abi=ilp32"],
    ..C3
};

/// Thumb-1 with no FPU, the RP2040's Cortex-M0+.
const RP2040: BoardTarget = BoardTarget {
    name: "rp2040",
    chip: Chip::Rp2040,
    limits: EmbeddedLimits::RP2040,
    abi: Abi::THUMBV6M,
    triple: "thumbv6m-none-eabi",
    cpu_flags: &["-mcpu=cortex-m0plus", "-float-abi=soft"],
};

impl BoardTarget {
    /// The board `--board` names, if native builds cover it.
    pub fn named(name: &str) -> Result<BoardTarget, String> {
        match name {
            "c3" => Ok(C3),
            "c6" => Ok(C6),
            "rp2040" => Ok(RP2040),
            _ => Err("--board takes c6, c3 or rp2040".to_string()),
        }
    }

    /// What the board's firmware registers, which is all a module may import.
    pub fn natives(&self) -> impl Iterator<Item = Native> {
        let chip = self.chip;
        TABLE.into_iter().filter(move |native| native.on(chip))
    }

    /// The `foreign` functions a program for this board may name.
    pub fn functions(&self) -> Vec<BoardFunction> {
        self.natives()
            .filter_map(|native| {
                let (params, ret) = native.declared()?;
                Some(BoardFunction {
                    module: native.module().to_string(),
                    name: native.name().to_string(),
                    params: params
                        .iter()
                        .map(|name| Boundary::named(name))
                        .collect::<Option<_>>()?,
                    ret: Boundary::named(ret)?,
                })
            })
            .collect()
    }

    /// What the compiler emits for this board.
    pub fn target(&self) -> Target {
        Target::LlvmEmbedded(self.limits, self.abi)
    }

    fn llc_args(&self) -> Vec<String> {
        let mut args = vec![format!("-mtriple={}", self.triple)];
        args.extend(self.cpu_flags.iter().map(|flag| flag.to_string()));
        args.extend(["-O2".to_string(), "-filetype=obj".to_string()]);
        args
    }
}

/// The object code for `ll`, compiled by `llc`.
pub fn compile_object(ll: &str, board: &BoardTarget) -> Result<Vec<u8>, String> {
    let llc = find_llc()?;
    let mut child = Command::new(&llc)
        .args(board.llc_args())
        .args(["-", "-o", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot run {}: {e}", llc.display()))?;
    let mut stdin = child.stdin.take().ok_or("llc has no stdin")?;
    let ll = ll.to_string();
    let feeder = std::thread::spawn(move || stdin.write_all(ll.as_bytes()));
    let output = child
        .wait_with_output()
        .map_err(|e| format!("{} did not finish: {e}", llc.display()))?;
    let _ = feeder.join();
    if !output.status.success() {
        return Err(format!(
            "llc failed for the {} board: {}",
            board.name,
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    Ok(output.stdout)
}

const MISSING_LLC: &str = "a native board build needs llc with the RISC-V and ARM targets: run \
    `rustup component add llvm-tools` or point GOAT_LLC at one";

/// `$GOAT_LLC`, else the `llc` of the active Rust toolchain's `llvm-tools`
/// component, else `llc` on `PATH`.
pub fn find_llc() -> Result<PathBuf, String> {
    if let Some(named) = std::env::var_os("GOAT_LLC") {
        let named = PathBuf::from(named);
        return if runs(&named) {
            Ok(named)
        } else {
            Err(format!(
                "GOAT_LLC is {}, which does not run",
                named.display()
            ))
        };
    }
    rustup_llc()
        .or_else(|| runs("llc").then(|| PathBuf::from("llc")))
        .ok_or_else(|| MISSING_LLC.to_string())
}

/// The `llc` that `rustup component add llvm-tools` puts under the sysroot.
fn rustup_llc() -> Option<PathBuf> {
    let output = Command::new("rustc")
        .args(["--print", "sysroot"])
        .output()
        .ok()?;
    let sysroot = PathBuf::from(String::from_utf8(output.stdout).ok()?.trim());
    std::fs::read_dir(sysroot.join("lib/rustlib"))
        .ok()?
        .filter_map(Result::ok)
        .map(|entry| entry.path().join("bin/llc"))
        .find(|path| path.is_file())
}

fn runs(program: impl AsRef<std::ffi::OsStr>) -> bool {
    Command::new(program)
        .arg("--version")
        .output()
        .is_ok_and(|out| out.status.success())
}
