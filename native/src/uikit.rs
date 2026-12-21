//! The iOS window host of `goat build --target ios-sim` and `--target ios` (ADR 0043): Swift and
//! UIKit sources that `goat build` compiles with `swiftc` and links with the
//! program and this crate's staticlib, as [`appkit`](crate::appkit) does for
//! macOS. Both hosts share the C interface, the session link, the headless
//! driver and the renderer, so only the window and the key and touch handling
//! differ.

pub use crate::appkit::HEADER;

/// The Swift files of the host, by file name.
pub const SWIFT: [(&str, &str); 7] = [
    (
        "Color.swift",
        include_str!("../../hosts/apple/GoatKit/Sources/GoatCanvas/Color.swift"),
    ),
    (
        "Frame.swift",
        include_str!("../../hosts/apple/GoatKit/Sources/GoatCanvas/Frame.swift"),
    ),
    ("Headless.swift", include_str!("../appkit/Headless.swift")),
    ("Link.swift", include_str!("../appkit/Link.swift")),
    (
        "Painter.swift",
        include_str!("../../hosts/apple/GoatKit/Sources/GoatCanvas/Painter.swift"),
    ),
    ("Window.swift", include_str!("../uikit/Window.swift")),
    ("main.swift", include_str!("../uikit/main.swift")),
];

/// The app icon's asset catalog, by path under `Assets.xcassets`: one 1024
/// point opaque image, from which `actool` makes every size.
pub const ASSETS: [(&str, &[u8]); 3] = [
    (
        "Contents.json",
        include_bytes!("../uikit/Assets.xcassets/Contents.json"),
    ),
    (
        "AppIcon.appiconset/Contents.json",
        include_bytes!("../uikit/Assets.xcassets/AppIcon.appiconset/Contents.json"),
    ),
    (
        "AppIcon.appiconset/AppIcon.png",
        include_bytes!("../uikit/Assets.xcassets/AppIcon.appiconset/AppIcon.png"),
    ),
];
