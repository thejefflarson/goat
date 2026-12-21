// Runs the real editor engine, so only under `xcodebuild test` (see NativeEngineTests).
#if os(macOS) && canImport(GoatEngine)
import AppKit
import XCTest

@testable import GoatKit

@MainActor
final class NativeEditorTests: XCTestCase {
    private let timeout: TimeInterval = 30

    private func wait(_ what: String, until reached: () -> Bool) async {
        let deadline = Date().addingTimeInterval(timeout)
        while !reached(), Date() < deadline {
            try? await Task.sleep(for: .milliseconds(10))
        }
        XCTAssertTrue(reached(), "never saw \(what)")
    }

    private func started(_ text: String) async -> (DocumentLink, GoatNSTextView) {
        let link = DocumentLink(runner: EditorEngineRunner())
        let (_, view) = CodeEditor.makeTextView()
        view.string = text
        view.use(link)
        link.start()
        await wait("goat to answer the load") { link.active }
        return (link, view)
    }

    /// Types as the text view does, then reports it as its delegate would.
    private func type(_ text: String, at location: Int, in view: GoatNSTextView, _ link: DocumentLink) {
        view.setSelectedRange(NSRange(location: location, length: 0))
        view.insertText(text, replacementRange: view.selectedRange())
        link.changed()
        link.selected()
    }

    func testGoatAnswersTheLoadAndKeepsTheWidgetsText() async {
        let (link, view) = await started("héllo")
        XCTAssertEqual(view.string, "héllo")
        XCTAssertFalse(link.canUndo)
        XCTAssertNil(link.status)
    }

    func testTypingIsGoatsUndoStepAndGoatsUndoChangesTheView() async throws {
        let (link, view) = await started("ab")
        type("c", at: 2, in: view, link)
        await wait("goat to record the typing") { link.canUndo }
        XCTAssertEqual(view.string, "abc")

        let manager = try XCTUnwrap(view.undoManager)
        manager.undo()
        await wait("goat's undo to reach the view") { view.string == "ab" }
        XCTAssertTrue(link.canRedo)
        manager.redo()
        await wait("goat's redo to reach the view") { view.string == "abc" }
    }

    func testAnEditElsewhereRebasesOverAnAnswerInFlight() async {
        let (link, view) = await started("abc")
        type("d", at: 3, in: view, link)
        type("x", at: 0, in: view, link)
        await wait("goat to record both") { link.canUndo }
        try? await Task.sleep(for: .milliseconds(200))
        XCTAssertEqual(view.string, "xabcd")
    }
}

@MainActor
final class NativeStyleTests: XCTestCase {
    func testTheRealEngineColoursTextAndReadsTheTheme() async throws {
        let style = StyleLink(runner: StyleEngineRunner())
        let (_, view) = CodeEditor.makeTextView()
        let text = "# é\nstart at 1\n"
        view.string = text
        style.start()
        style.request(text)
        let deadline = Date().addingTimeInterval(30)
        while style.styledText != text, Date() < deadline {
            try await Task.sleep(for: .milliseconds(10))
        }
        XCTAssertEqual(style.styledText, text, "the engine never answered")
        XCTAssertEqual(style.ranges.map(\.role), [.comment, .keyword, .number])
        XCTAssertEqual(style.ranges.first?.range, NSRange(location: 0, length: 3))
        XCTAssertNil(style.status)
        XCTAssertEqual(style.theme, Theme.standard, "editor/theme.goat draws the standard colours")
        view.show(style)
        let painted = view.layoutManager?.temporaryAttribute(.foregroundColor, atCharacterIndex: 0, effectiveRange: nil)
        XCTAssertNotNil(painted)
    }
}
#endif
