#if os(macOS)
import XCTest

@testable import GoatKit

final class XcodeExportTests: XCTestCase {
    func testWithoutTheRuntimeTheExportSaysWhyAndWritesNothing() {
        let folder = FileManager.default.temporaryDirectory
            .appendingPathComponent("goat-xcode-\(UUID().uuidString)")
        let outcome = XcodeExport.run(program: "", runtimes: nil, to: folder)
        XCTAssertTrue(try XCTUnwrap(outcome.problem).contains("iPhone runtime"))
        XCTAssertFalse(FileManager.default.fileExists(atPath: folder.path))
    }
}

#if canImport(GoatEngine)
/// The real export inside the sandbox, with the runtimes the test host carries.
final class XcodeProjectTests: XCTestCase {
    private var scratch: URL!
    private let interactive = """
        init = {n: 0}
        update = program(m, e) do match e do KeyDown(k) then {n: m.n + 1} else m done done
        draw = program(m) do [Line({x1: 0, y1: 0, x2: m.n, y2: 0, color: "red"})] done
        """
    private let projectName = "Kid's \"Best\" Café"

    override func setUpWithError() throws {
        scratch = FileManager.default.temporaryDirectory
            .appendingPathComponent("goat-xcode-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: scratch, withIntermediateDirectories: true)
    }

    override func tearDown() {
        try? FileManager.default.removeItem(at: scratch)
    }

    private func carried() throws -> PhoneRuntimes {
        try XCTSkipUnless(Bundle.main.bundleIdentifier == "com.thejefflarson.goat.testhost")
        let runtimes = try XCTUnwrap(
            PhoneRuntimes.carried(), "the iPhone runtime is not in the test host's Resources")
        XCTAssertNotNil(runtimes.simulator)
        return runtimes
    }

    func testAnInteractiveProgramIsWrittenAsAProjectAndWrittenAgain() throws {
        let runtimes = try carried()
        let folder = scratch.appendingPathComponent(projectName)
        let project = folder.appendingPathComponent(
            "\(projectName).xcodeproj", isDirectory: true)
        for _ in 0..<2 {
            XCTAssertEqual(
                XcodeExport.run(program: interactive, runtimes: runtimes, to: folder),
                .written(project: project))
        }
        for file in [
            "\(projectName).xcodeproj/project.pbxproj", "Sources/program.ll",
            "Runtime/ios/libgoat_native.a", "Runtime/ios-sim/libgoat_native.a",
        ] {
            XCTAssertTrue(
                FileManager.default.fileExists(atPath: folder.appendingPathComponent(file).path), file)
        }
        XCTAssertNotNil(
            NSDictionary(contentsOf: project.appendingPathComponent("project.pbxproj")),
            "the project file parses")
    }

    func testAFolderGoatDidNotMakeIsRefusedAndLeftAlone() throws {
        let runtimes = try carried()
        let folder = scratch.appendingPathComponent("Documents")
        try FileManager.default.createDirectory(at: folder, withIntermediateDirectories: true)
        let keep = folder.appendingPathComponent("keep")
        try Data("mine".utf8).write(to: keep)
        let outcome = XcodeExport.run(program: interactive, runtimes: runtimes, to: folder)
        XCTAssertTrue(try XCTUnwrap(outcome.problem).contains("wasn't made by goat"))
        XCTAssertEqual(try String(contentsOf: keep, encoding: .utf8), "mine")
    }

    func testARunOnceProgramIsExplainedAndWritesNothing() throws {
        let runtimes = try carried()
        let folder = scratch.appendingPathComponent("Spiral")
        let outcome = XcodeExport.run(program: "forward(50)\n", runtimes: runtimes, to: folder)
        XCTAssertEqual(outcome, .notInteractive)
        XCTAssertTrue(try XCTUnwrap(outcome.problem).contains("init, update and draw"))
        XCTAssertFalse(FileManager.default.fileExists(atPath: folder.path))
    }
}
#endif
#endif
