//! The Mac app's machine-code exports, which are `goat build`'s own code
//! (`goat_cli`) called in process. The caller names the toolchain and runtimes,
//! because the sandboxed editor has no `PATH` that finds them.

use goat::hosts::detect::detect;
use goat::{HostInterface, HostKind};
pub use goat_cli::ios_project::Runtimes;
pub use goat_cli::native_build::Toolchain;
use goat_cli::{ios_project, native_build};
use std::path::Path;

#[derive(Debug, PartialEq, Eq)]
pub enum NativeExportError {
    /// A run-once program has no window to put in an app.
    NotInteractive,
    Failed(String),
}

/// Writes `source` as the signed app bundle `app`.
pub fn export_native(
    source: &str,
    app: &Path,
    toolchain: &Toolchain,
) -> Result<(), NativeExportError> {
    let ll = interactive_ir(source)?;
    native_build::bundle(&ll, source, app, toolchain).map_err(NativeExportError::Failed)
}

/// Writes `source` as an Xcode project for iPhone and iPad in the folder `dir`,
/// as `goat build --target ios --xcode` does.
pub fn export_xcode(
    source: &str,
    dir: &Path,
    runtimes: &Runtimes,
) -> Result<(), NativeExportError> {
    let ll = interactive_ir(source)?;
    ios_project::write(&ll, source, dir, runtimes).map_err(NativeExportError::Failed)
}

fn interactive_ir(source: &str) -> Result<String, NativeExportError> {
    let host = detect(source)
        .host()
        .map(HostKind::from)
        .map_err(|error| NativeExportError::Failed(error.message))?;
    let interface = HostInterface::of(host);
    let ll = native_build::emit_ir(source, host).map_err(|errors| {
        NativeExportError::Failed(
            errors
                .iter()
                .map(|error| error.render(source, interface.prelude()))
                .collect::<Vec<_>>()
                .join("\n"),
        )
    })?;
    if !native_build::is_interactive(&ll) {
        return Err(NativeExportError::NotInteractive);
    }
    Ok(ll)
}
