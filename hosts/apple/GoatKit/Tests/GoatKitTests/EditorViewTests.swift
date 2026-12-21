#if os(macOS)
import AppKit
import XCTest

@testable import GoatKit

@MainActor
final class EditorViewTests: XCTestCase {
    private let bound = [RawBind(chord: "Mod-z", label: "Undo"), RawBind(chord: "Mod-Shift-z", label: "Redo")]

    /// A text view whose link has settled with goat, as after the program answered the load.
    private func settledView(_ text: String = "ab") -> (GoatNSTextView, DocumentLink, FakeRunner) {
        let runner = FakeRunner()
        let link = DocumentLink(runner: runner, now: { 0 }, after: { _, _ in })
        let (_, view) = CodeEditor.makeTextView()
        view.string = text
        view.font = .monospacedSystemFont(ofSize: 14, weight: .regular)
        view.use(link)
        link.start()
        runner.events?.ready()
        runner.answer(runner.last.ticket, rev: 1, text, binds: bound)
        return (view, link, runner)
    }

    func testMacOSDoesNotWrapAndIOSDoes() {
        XCTAssertFalse(EditorWrap.wraps, "macOS")
        let (scroll, view) = CodeEditor.makeTextView()
        XCTAssertFalse(view.textContainer?.widthTracksTextView ?? true)
        XCTAssertGreaterThan(view.textContainer?.containerSize.width ?? 0, 1e6)
        XCTAssertTrue(view.isHorizontallyResizable)
        XCTAssertTrue(scroll.hasHorizontalScroller)
    }

    func testTheSystemsUndoGoesToGoatWhileGoatAnswers() throws {
        let (view, link, runner) = settledView()
        let manager = try XCTUnwrap(view.undoManager)
        XCTAssertTrue(manager is GoatUndoManager)

        view.string = "abc"
        link.changed()
        runner.answer(runner.last.ticket, rev: 2, "abc", undo: true, binds: bound)
        XCTAssertTrue(manager.canUndo)
        XCTAssertFalse(manager.canRedo)

        manager.undo()
        XCTAssertEqual(runner.last.event, .pressed(base: 2, chord: "Mod-z", time: 0))
        runner.answer(runner.last.ticket, rev: 3, "ab", redo: true, binds: bound)
        XCTAssertEqual(view.string, "ab", "goat's undo changed the text view")
        XCTAssertFalse(manager.canUndo)
        XCTAssertTrue(manager.canRedo)

        manager.redo()
        XCTAssertEqual(runner.last.event, .pressed(base: 3, chord: "Mod-Shift-z", time: 0))
    }

    func testTheEditMenuAsksTheViewToUndo() {
        let (view, link, runner) = settledView()
        view.string = "abc"
        link.changed()
        runner.answer(runner.last.ticket, rev: 2, "abc", undo: true, binds: bound)
        XCTAssertTrue(view.validateUserInterfaceItem(MenuItem(action: #selector(GoatNSTextView.undo(_:)))))
        XCTAssertFalse(view.validateUserInterfaceItem(MenuItem(action: #selector(GoatNSTextView.redo(_:)))))
        view.undo(nil)
        XCTAssertEqual(runner.last.event, .pressed(base: 2, chord: "Mod-z", time: 0))
    }

    func testTheViewFallsBackToItsOwnUndoWhenGoatIsGone() {
        let (view, link, runner) = settledView()
        XCTAssertTrue(link.active)
        XCTAssertTrue(view.undoManager is GoatUndoManager)
        runner.events?.failed()
        XCTAssertFalse(view.undoManager is GoatUndoManager)
    }

    func testApplyingADocKeepsTheFontAndRegistersNoUndo() throws {
        let (view, link, runner) = settledView("ab")
        view.setSelectedRange(NSRange(location: 2, length: 0))
        link.selected()
        runner.answer(runner.last.ticket, rev: 2, "abXY", anchor: 4, head: 4)
        XCTAssertEqual(view.string, "abXY")
        XCTAssertEqual(view.selectedRange(), NSRange(location: 4, length: 0))
        let font = try XCTUnwrap(view.textStorage?.attribute(.font, at: 3, effectiveRange: nil) as? NSFont)
        XCTAssertEqual(font, view.font)
        XCTAssertFalse(view.undoManager?.canUndo ?? true, "goat's history, not the text view's, holds the step")
    }

    func testAnAppliedDocIsNotReportedBackAsATypedChange() {
        let (view, link, runner) = settledView("ab")
        runner.answer(runner.last.ticket, rev: 2, "abXY")
        let before = runner.sent.count
        link.changed()
        link.selected()
        XCTAssertEqual(runner.sent.count, before, "the link already knows what goat's answer changed")
        XCTAssertEqual(view.string, "abXY")
    }
}

private final class MenuItem: NSObject, NSValidatedUserInterfaceItem {
    let action: Selector?
    var tag: Int { 0 }
    init(action: Selector?) { self.action = action }
}
#endif
