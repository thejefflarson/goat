// Runs the real engines, so only under `xcodebuild test` (see NativeEngineTests).
#if os(macOS) && canImport(GoatEngine)
import AppKit
import SwiftUI
import XCTest

@testable import GoatKit

@MainActor
final class NativeCompletionTests: XCTestCase {
    private let timeout: TimeInterval = 60
    /// The views hold these weakly.
    private var held: [AnyObject] = []

    private func wait(_ what: String, until reached: () -> Bool) async {
        let deadline = Date().addingTimeInterval(timeout)
        while !reached(), Date() < deadline {
            try? await Task.sleep(for: .milliseconds(10))
        }
        XCTAssertTrue(reached(), "never saw \(what)")
    }

    /// An editor as the app builds it, in a window, with both engines answering.
    private func editor(_ text: String) async -> (GoatNSTextView, DocumentLink) {
        let link = DocumentLink(runner: EditorEngineRunner())
        let style = StyleLink(runner: StyleEngineRunner())
        let (scroll, view) = CodeEditor.makeTextView()
        scroll.frame = NSRect(x: 0, y: 0, width: 600, height: 400)
        view.frame = scroll.bounds
        let window = NSWindow(
            contentRect: scroll.frame, styleMask: [.titled], backing: .buffered, defer: false)
        window.isReleasedWhenClosed = false
        window.contentView = scroll
        view.string = text
        view.setSelectedRange(NSRange(location: text.utf16.count, length: 0))
        view.offerCompletion(style)
        view.use(link)
        let coordinator = CodeEditor(text: .constant(text), problems: [], link: link, style: style).makeCoordinator()
        view.delegate = coordinator
        held = [link, style, window, coordinator]
        link.start()
        style.start()
        await wait("goat to answer the load") { link.active && style.canComplete }
        return (view, link)
    }

    private func type(_ text: String, in view: GoatNSTextView) {
        view.insertText(text, replacementRange: view.selectedRange())
    }

    private func rows(_ view: GoatNSTextView) -> [String] {
        view.completion?.popup.options.map(\.label) ?? []
    }

    func testAcceptingAfterAccentsAndEmojiIsOneUndoStepWithTheCaretAfterIt() async throws {
        let start = "# é 👩‍👩‍👧\nzebra = 1\nprint(\"é😀\")\n"
        let (view, link) = await editor(start)
        for letter in ["z", "e", "b"] { type(letter, in: view) }
        await wait("the suggestion") { rows(view) == ["zebra"] }
        XCTAssertNotNil(view.enclosingScrollView?.subviews.compactMap { $0 as? CompletionList }.first)

        XCTAssertTrue(view.completion?.press(.enter) ?? false)
        XCTAssertEqual(view.string, start + "zebra")
        XCTAssertEqual(view.selectedRange(), NSRange(location: (start + "zebra").utf16.count, length: 0))
        XCTAssertNil(view.enclosingScrollView?.subviews.compactMap { $0 as? CompletionList }.first)

        await wait("goat to record the steps") { link.canUndo }
        try await Task.sleep(for: .milliseconds(200))
        view.undoManager?.undo()
        await wait("only the completion to be undone") { view.string == start + "zeb" }
        view.undoManager?.redo()
        await wait("the completion to come back") { view.string == start + "zebra" }
    }

    func testTheEditorsOwnUndoTakesACompletionBackWhenGoatIsGone() async throws {
        let style = StyleLink(runner: StyleEngineRunner())
        let (scroll, view) = CodeEditor.makeTextView()
        view.allowsUndo = true
        let window = NSWindow(
            contentRect: NSRect(x: 0, y: 0, width: 600, height: 400), styleMask: [.titled], backing: .buffered,
            defer: false)
        window.isReleasedWhenClosed = false
        window.contentView = scroll
        view.string = "zebra = 1\nzeb"
        view.setSelectedRange(NSRange(location: view.string.utf16.count, length: 0))
        view.offerCompletion(style)
        held = [style, window]
        style.start()
        await wait("the engine") { style.canComplete }
        view.completion?.request()
        await wait("the suggestion") { rows(view) == ["zebra"] }
        view.completion?.accept()
        XCTAssertEqual(view.string, "zebra = 1\nzebra")
        view.undoManager?.undo()
        XCTAssertEqual(view.string, "zebra = 1\nzeb")
    }
}
#endif
