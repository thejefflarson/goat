#if os(macOS) && canImport(GoatEngine)
import Foundation
import GoatEngine

/// The one call into the engine's native export (`goat_native_export`).
enum EngineExport {
    static func build(
        program: String, toolchain: NativeToolchain, runtime: URL, to app: URL
    ) -> NativeBuildOutcome {
        var message: UnsafeMutablePointer<CChar>?
        let source = Array(program.utf8)
        let code = source.withUnsafeBufferPointer {
            goat_native_export(
                $0.baseAddress, $0.count, app.path, toolchain.clang, toolchain.swiftc, toolchain.sdk,
                runtime.path, &message)
        }
        defer { goat_string_free(message) }
        switch code {
        case 0: return .built
        case 1: return .notInteractive
        default: return .failed(message.map { String(cString: $0) } ?? "unknown error")
        }
    }
}
#endif
