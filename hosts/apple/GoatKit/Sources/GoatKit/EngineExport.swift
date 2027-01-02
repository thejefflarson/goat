#if os(macOS) && canImport(GoatEngine)
import Foundation
import GoatEngine

/// The calls into the engine's exports (`goat_native_export`, `goat_xcode_export`).
enum EngineExport {
    static func build(
        program: String, toolchain: NativeToolchain, runtime: URL, to app: URL
    ) -> NativeBuildOutcome {
        let (code, message) = call(program) { source, length, message in
            goat_native_export(
                source, length, app.path, toolchain.clang, toolchain.swiftc, toolchain.sdk,
                runtime.path, message)
        }
        switch code {
        case 0: return .built
        case 1: return .notInteractive
        default: return .failed(message)
        }
    }

    static func xcodeProject(
        program: String, runtimes: PhoneRuntimes, to folder: URL
    ) -> XcodeExportOutcome {
        let (code, message) = call(program) { source, length, message in
            withOptionalCString(runtimes.simulator?.path) { simulator in
                goat_xcode_export(
                    source, length, folder.path, runtimes.device.path, simulator, message)
            }
        }
        switch code {
        case 0:
            return .written(
                project: folder.appendingPathComponent("\(folder.lastPathComponent).xcodeproj"))
        case 1: return .notInteractive
        default: return .failed(message)
        }
    }

    /// Runs `export` on the program's UTF-8, returning its status and message.
    private static func call(
        _ program: String,
        _ export: (
            UnsafePointer<UInt8>?, Int, UnsafeMutablePointer<UnsafeMutablePointer<CChar>?>
        ) -> Int32
    ) -> (Int32, String) {
        var message: UnsafeMutablePointer<CChar>?
        let code = Array(program.utf8).withUnsafeBufferPointer {
            export($0.baseAddress, $0.count, &message)
        }
        defer { goat_string_free(message) }
        return (code, message.map { String(cString: $0) } ?? "unknown error")
    }

    private static func withOptionalCString<Result>(
        _ string: String?, _ body: (UnsafePointer<CChar>?) -> Result
    ) -> Result {
        guard let string else { return body(nil) }
        return string.withCString(body)
    }
}
#endif
