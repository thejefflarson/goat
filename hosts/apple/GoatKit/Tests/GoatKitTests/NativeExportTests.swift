#if os(macOS)
import XCTest

@testable import GoatKit

final class NativeExportTests: XCTestCase {
    private var scratch: URL!

    override func setUpWithError() throws {
        scratch = FileManager.default.temporaryDirectory
            .appendingPathComponent("goat-native-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: scratch, withIntermediateDirectories: true)
    }

    override func tearDown() {
        try? FileManager.default.removeItem(at: scratch)
    }

    private func makeToolsRoot(clang: Bool = true, swiftc: Bool = true, sdk: Bool = true) throws -> String {
        let root = scratch.appendingPathComponent("CommandLineTools")
        let bin = root.appendingPathComponent("usr/bin")
        try FileManager.default.createDirectory(at: bin, withIntermediateDirectories: true)
        for (name, present) in [("clang", clang), ("swiftc", swiftc)] where present {
            try FileManager.default.copyItem(
                at: URL(fileURLWithPath: "/usr/bin/true"), to: bin.appendingPathComponent(name))
        }
        if sdk {
            try FileManager.default.createDirectory(
                at: root.appendingPathComponent("SDKs/MacOSX.sdk"), withIntermediateDirectories: true)
        }
        return root.path
    }

    func testTheToolchainNeedsClangSwiftcAndTheSDK() throws {
        let root = try makeToolsRoot()
        let toolchain = try XCTUnwrap(NativeToolchain.installed(root: root))
        XCTAssertEqual(toolchain.clang, root + "/usr/bin/clang")
        XCTAssertEqual(toolchain.swiftc, root + "/usr/bin/swiftc")
        XCTAssertEqual(toolchain.sdk, root + "/SDKs/MacOSX.sdk")
        for tools in [
            try makeToolsRootAfterRemoving("usr/bin/clang"),
            try makeToolsRootAfterRemoving("usr/bin/swiftc"),
            try makeToolsRootAfterRemoving("SDKs/MacOSX.sdk"),
        ] {
            XCTAssertNil(NativeToolchain.installed(root: tools))
        }
        XCTAssertNil(NativeToolchain.installed(root: scratch.appendingPathComponent("none").path))
    }

    private func makeToolsRootAfterRemoving(_ part: String) throws -> String {
        try? FileManager.default.removeItem(at: scratch.appendingPathComponent("CommandLineTools"))
        let root = try makeToolsRoot()
        try FileManager.default.removeItem(atPath: root + "/" + part)
        return root
    }

    func testTheToolchainEnvironmentNamesEveryToolAndTheRuntime() throws {
        let toolchain = try XCTUnwrap(NativeToolchain.installed(root: try makeToolsRoot()))
        let runtime = URL(fileURLWithPath: "/r/libgoat_native.a")
        let environment = toolchain.environment(runtime: runtime)
        XCTAssertEqual(environment["GOAT_CLANG"], toolchain.clang)
        XCTAssertEqual(environment["GOAT_SWIFTC"], toolchain.swiftc)
        XCTAssertEqual(environment["SDKROOT"], toolchain.sdk)
        XCTAssertEqual(environment["GOAT_NATIVE_LIB"], "/r/libgoat_native.a")
    }

    func testExportIsNativeWhenThereIsAToolchainAndARuntime() throws {
        let toolchain = try XCTUnwrap(NativeToolchain.installed(root: try makeToolsRoot()))
        let runtime = URL(fileURLWithPath: "/r/libgoat_native.a")
        XCTAssertEqual(
            ExportMode.choose(toolchain: toolchain, runtime: runtime), .native(toolchain, runtime: runtime))
    }

    func testWithoutTheCommandLineToolsExportFallsBackToThePlayerAndSaysWhy() {
        guard case .player(let reason) = ExportMode.choose(
            toolchain: nil, runtime: URL(fileURLWithPath: "/r/libgoat_native.a"))
        else { return XCTFail("a Mac with no clang cannot build natively") }
        XCTAssertTrue(reason.contains("Command Line Tools"))
        XCTAssertTrue(reason.contains("xcode-select --install"))
    }

    func testWithoutTheRuntimeExportFallsBackToThePlayerAndSaysWhy() throws {
        let toolchain = try XCTUnwrap(NativeToolchain.installed(root: try makeToolsRoot()))
        guard case .player(let reason) = ExportMode.choose(toolchain: toolchain, runtime: nil)
        else { return XCTFail("an app with no runtime cannot link a native one") }
        XCTAssertTrue(reason.contains("native runtime"))
    }

    func testOnlyAFailureOrARunOnceProgramFallsBack() {
        XCTAssertNil(NativeBuildOutcome.built.fallbackReason)
        XCTAssertTrue(try XCTUnwrap(NativeBuildOutcome.notInteractive.fallbackReason).contains("run-once"))
        XCTAssertTrue(try XCTUnwrap(NativeBuildOutcome.failed("ld: boom").fallbackReason).contains("ld: boom"))
    }
}

#if canImport(GoatEngine)
/// The real native export inside the sandbox: the Command Line Tools run as children of
/// the sandboxed test host, which carries `Goat-macOS`'s entitlements.
final class NativeBuildTests: XCTestCase {
    private var scratch: URL!
    private let interactive = """
        init = {n: 0}
        update = program(m, e) do match e do KeyDown(k) then {n: m.n + 1} else m done done
        draw = program(m) do [Line({x1: 0, y1: 0, x2: m.n, y2: 0, color: "red"})] done
        """

    override func setUpWithError() throws {
        scratch = FileManager.default.temporaryDirectory
            .appendingPathComponent("goat-build-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: scratch, withIntermediateDirectories: true)
    }

    override func tearDown() {
        try? FileManager.default.removeItem(at: scratch)
    }

    private func readyToBuild() throws -> (NativeToolchain, URL) {
        try XCTSkipUnless(Bundle.main.bundleIdentifier == "com.thejefflarson.goat.testhost")
        let toolchain = try XCTUnwrap(
            NativeToolchain.installed(), "skipped: the Command Line Tools are not installed")
        let runtime = try XCTUnwrap(
            ExportMode.runtimeURL(), "libgoat_native.a is not in the test host's Resources")
        return (toolchain, runtime)
    }

    private func verify(_ bundle: URL) throws -> Int32 {
        let codesign = Process()
        codesign.executableURL = URL(fileURLWithPath: "/usr/bin/codesign")
        codesign.arguments = ["--verify", "--deep", "--strict", bundle.path]
        try codesign.run()
        codesign.waitUntilExit()
        return codesign.terminationStatus
    }

    func testAnInteractiveProgramBuildsAsASignedNativeApp() throws {
        let (toolchain, runtime) = try readyToBuild()
        let out = scratch.appendingPathComponent("Native Game.app")
        let outcome = try NativeBuild.run(
            program: interactive, toolchain: toolchain, runtime: runtime, to: out)
        XCTAssertEqual(outcome, .built)
        XCTAssertEqual(try verify(out), 0)
        let info = try XCTUnwrap(
            NSDictionary(contentsOf: out.appendingPathComponent("Contents/Info.plist")))
        XCTAssertEqual(info["CFBundleIdentifier"] as? String, "local.goat.native-game")
        XCTAssertEqual(info["CFBundleExecutable"] as? String, "Native Game")
        let executable = out.appendingPathComponent("Contents/MacOS/Native Game")
        XCTAssertTrue(FileManager.default.isExecutableFile(atPath: executable.path))
        XCTAssertFalse(
            FileManager.default.fileExists(
                atPath: out.appendingPathComponent(PlayerExport.programPath).path),
            "a native app carries machine code, not source for a player")
    }

    func testARunOnceProgramIsLeftForThePlayer() throws {
        let (toolchain, runtime) = try readyToBuild()
        let out = scratch.appendingPathComponent("Spiral.app")
        let outcome = try NativeBuild.run(
            program: "forward(50)\n", toolchain: toolchain, runtime: runtime, to: out)
        XCTAssertEqual(outcome, .notInteractive)
        XCTAssertFalse(FileManager.default.fileExists(atPath: out.path))
    }

    func testAForeignAppAtTheDestinationIsRefusedAndLeftAlone() throws {
        let (toolchain, runtime) = try readyToBuild()
        let foreign = scratch.appendingPathComponent("Safari.app")
        try FileManager.default.createDirectory(
            at: foreign.appendingPathComponent("Contents"), withIntermediateDirectories: true)
        try (["CFBundleIdentifier": "com.apple.Safari"] as NSDictionary)
            .write(to: foreign.appendingPathComponent("Contents/Info.plist"))
        XCTAssertThrowsError(
            try NativeBuild.run(
                program: interactive, toolchain: toolchain, runtime: runtime, to: foreign)
        ) { XCTAssertEqual($0 as? ExportError, .destinationExists(foreign)) }
    }
}
#endif
#endif
