//! Export App as machine code: `goat build -o Name.app`'s own code
//! (`goat_cli::native_build`), called in process. The caller names the toolchain
//! and runtime, because the sandboxed editor has no `PATH` that finds them.

use goat::hosts::detect::detect;
use goat::{HostInterface, HostKind};
use goat_cli::native_build;
pub use goat_cli::native_build::Toolchain;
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
    native_build::bundle(&ll, source, app, toolchain).map_err(NativeExportError::Failed)
}
