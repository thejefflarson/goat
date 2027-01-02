#if os(macOS)
import Foundation

/// The iPhone runtime libraries in Goat's Resources, which an exported Xcode
/// project links: one for devices and one for the simulator.
public struct PhoneRuntimes: Equatable, Sendable {
    public let device: URL
    public let simulator: URL?

    public init(device: URL, simulator: URL?) {
        self.device = device
        self.simulator = simulator
    }

    public static func carried(by bundle: Bundle = .main) -> PhoneRuntimes? {
        guard let device = bundle.url(forResource: "libgoat_native-ios", withExtension: "a")
        else { return nil }
        return PhoneRuntimes(
            device: device,
            simulator: bundle.url(forResource: "libgoat_native-ios-sim", withExtension: "a"))
    }
}

public enum XcodeExportOutcome: Equatable, Sendable {
    case written(project: URL)
    case notInteractive
    case failed(String)

    /// Why there is no project, or nil when there is one.
    public var problem: String? {
        switch self {
        case .written: nil
        case .notInteractive:
            "This program runs once and has no window. An iPhone app needs a program with init, update and draw."
        case .failed(let message): message
        }
    }
}

/// Writes `program` as an Xcode project in `folder`, named for it, with the
/// CLI's own writer. It runs no compiler or tool. A project goat made there is
/// replaced; anything else there is refused and left alone.
/// `folder` must be one the sandbox lets the app write, with its security scope
/// open until this returns.
public enum XcodeExport {
    public static func run(
        program: String, runtimes: PhoneRuntimes?, to folder: URL
    ) -> XcodeExportOutcome {
        guard let runtimes else {
            return .failed("This copy of Goat carries no iPhone runtime, so it cannot write the project.")
        }
        #if canImport(GoatEngine)
        return EngineExport.xcodeProject(program: program, runtimes: runtimes, to: folder)
        #else
        return .failed("this build of GoatKit has no engine")
        #endif
    }
}
#endif
