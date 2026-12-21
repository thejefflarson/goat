#if os(macOS)
import Foundation

/// The Command Line Tools' compilers and SDK, which a native export runs.
/// The sandboxed editor cannot resolve them through `xcrun` or `PATH`, so it names
/// each by its full path and hands the SDK over explicitly.
public struct NativeToolchain: Equatable, Sendable {
    public static let root = "/Library/Developer/CommandLineTools"

    public let clang: String
    public let swiftc: String
    public let sdk: String

    /// The tools under `root`, or nil when any of them is missing.
    public static func installed(root: String = root) -> NativeToolchain? {
        let files = FileManager.default
        let toolchain = NativeToolchain(
            clang: root + "/usr/bin/clang", swiftc: root + "/usr/bin/swiftc",
            sdk: root + "/SDKs/MacOSX.sdk")
        guard files.isExecutableFile(atPath: toolchain.clang),
            files.isExecutableFile(atPath: toolchain.swiftc),
            files.fileExists(atPath: toolchain.sdk)
        else { return nil }
        return toolchain
    }

    /// What `goat build` reads to find the tools.
    func environment(runtime: URL) -> [String: String] {
        [
            "GOAT_CLANG": clang, "GOAT_SWIFTC": swiftc, "SDKROOT": sdk,
            "GOAT_NATIVE_LIB": runtime.path,
        ]
    }
}

/// How Export App… builds the program: as machine code through the LLVM path, as
/// `goat build -o Name.app` does, or as the prebuilt player with the reason it
/// could not.
public enum ExportMode: Equatable {
    case native(NativeToolchain, runtime: URL)
    case player(because: String)

    public static func choose(toolchain: NativeToolchain?, runtime: URL?) -> ExportMode {
        guard let toolchain else {
            return .player(
                because: "this Mac has no Command Line Tools (run xcode-select --install in Terminal to get them)")
        }
        guard let runtime else {
            return .player(because: "this copy of Goat carries no native runtime")
        }
        return .native(toolchain, runtime: runtime)
    }

    /// The `libgoat_native.a` in Goat's Resources, which every native app links.
    public static func runtimeURL(in bundle: Bundle = .main) -> URL? {
        bundle.url(forResource: "libgoat_native", withExtension: "a")
    }
}

/// What a native build reported. A failure here is not fatal: the export falls back
/// to the player and says why.
public enum NativeBuildOutcome: Equatable, Sendable {
    case built
    case notInteractive
    case failed(String)

    /// Why the export used the player, or nil when it did not need to.
    public var fallbackReason: String? {
        switch self {
        case .built: nil
        case .notInteractive:
            "a run-once program has no window to put in a native app, so the player draws it"
        case .failed(let message): "the native build failed:\n\(message)"
        }
    }
}

/// Compiles `program` through the engine's LLVM backend in a scratch folder, then
/// copies the app to `destination` and signs the copy there with `exportBundle`,
/// which also refuses an app goat did not make. Blocks until the build ends; call
/// it off the main thread.
public enum NativeBuild {
    public static func run(
        program: String, toolchain: NativeToolchain, runtime: URL, to destination: URL
    ) throws -> NativeBuildOutcome {
        #if canImport(GoatEngine)
        let staging = FileManager.default.temporaryDirectory
            .appendingPathComponent("goat-native-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: staging, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: staging) }
        let built = staging.appendingPathComponent(destination.lastPathComponent)
        for (name, value) in toolchain.environment(runtime: runtime) { setenv(name, value, 1) }
        let outcome = EngineExport.build(program: program, to: built)
        if outcome == .built { try exportBundle(template: built, to: destination) }
        return outcome
        #else
        return .failed("this build of GoatKit has no engine")
        #endif
    }
}
#endif
