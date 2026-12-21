//! The UIKit host's Swift (ADR 0043) type-checks for the iOS simulator with
//! every warning an error. macOS with Xcode's iOS SDK only; the host's
//! behavior is covered by `goat build --target ios-sim`'s tests.

#![cfg(target_os = "macos")]

use goat_native::uikit;
use std::process::Command;

#[test]
fn the_host_sources_compile_without_warnings_for_the_ios_simulator() {
    let sdk = Command::new("xcrun")
        .args(["--sdk", "iphonesimulator", "--show-sdk-path"])
        .output()
        .ok()
        .filter(|out| out.status.success())
        .map(|out| String::from_utf8_lossy(&out.stdout).trim().to_string());
    let Some(sdk) = sdk else {
        return eprintln!("skipped: the iOS simulator SDK is not installed");
    };
    let dir = tempfile::tempdir().unwrap();
    let (header, header_text) = uikit::HEADER;
    std::fs::write(dir.path().join(header), header_text).unwrap();
    for (name, text) in uikit::SWIFT {
        std::fs::write(dir.path().join(name), text).unwrap();
    }
    let checked = Command::new("xcrun")
        .args(["--sdk", "iphonesimulator", "swiftc", "-typecheck"])
        .args(["-warnings-as-errors", "-swift-version", "5"])
        .args([
            "-module-name",
            "GoatHost",
            "-target",
            "arm64-apple-ios17.0-simulator",
        ])
        .args(["-sdk", &sdk, "-import-objc-header"])
        .arg(dir.path().join(header))
        .args(uikit::SWIFT.map(|(name, _)| dir.path().join(name)))
        .output()
        .unwrap();
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
}
