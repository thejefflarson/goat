#if os(macOS)
import AppKit
import SwiftUI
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

    func testABindingFarBehindABurstOfTypingKeepsTheTextAndItsSuggestions() throws {
        let runner = FakeStyleRunner()
        let style = StyleLink(runner: runner)
        style.start()
        runner.events?.ready()
        var bound = ""
        let editor = CodeEditor(text: Binding(get: { bound }, set: { bound = $0 }), problems: [], style: style)
        let coordinator = editor.makeCoordinator()
        let (scroll, view) = CodeEditor.makeTextView()
        view.delegate = coordinator
        coordinator.attach(view)

        let burst = String(repeating: "\n", count: 14) + "forw"
        var delivered: [String] = []
        for key in burst {
            view.insertText(String(key), replacementRange: view.selectedRange())
            delivered.append(bound)
        }
        for late in [delivered[0], delivered[0], bound] { coordinator.adopt(late, into: view) }
        XCTAssertEqual(view.string, burst)

        let asked = try XCTUnwrap(runner.completions.last)
        runner.events?.completions(
            asked.ticket, RawCompletions(from: 14, options: [RawOption(kind: "function", label: "forward", detail: "")]))
        XCTAssertEqual(view.completion?.popup.phase, .list)
        withExtendedLifetime(scroll) {}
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


@MainActor
final class EditorStyleViewTests: XCTestCase {
    /// A text view showing `text`, and a style link whose highlighter has answered with `spans`.
    private func styled(_ text: String, _ spans: [RawSpan]) -> (GoatNSTextView, StyleLink) {
        let (_, view) = CodeEditor.makeTextView()
        view.string = text
        let runner = FakeStyleRunner()
        let style = StyleLink(runner: runner)
        style.start()
        runner.events?.ready()
        style.request(text)
        runner.events?.spans(runner.sent[0].ticket, spans)
        return (view, style)
    }

    private func color(_ view: GoatNSTextView, at index: Int) -> NSColor? {
        view.layoutManager?.temporaryAttribute(.foregroundColor, atCharacterIndex: index, effectiveRange: nil) as? NSColor
    }

    func testSpansColourTheTextWithoutEditingItsStorage() {
        let (view, style) = styled("if x", [RawSpan(from: 0, to: 2, kind: "keyword")])
        let storage = view.textStorage!
        let edits = EditCounter()
        storage.delegate = edits
        let before = NSAttributedString(attributedString: storage)
        view.show(style)
        XCTAssertNotNil(color(view, at: 0))
        XCTAssertNotNil(color(view, at: 1))
        XCTAssertNil(color(view, at: 3), "the name is left alone")
        XCTAssertEqual(edits.count, 0, "painting is not an edit of the text storage")
        XCTAssertTrue(storage.isEqual(to: before), "text and attributes are the storage's own")
        XCTAssertFalse(view.undoManager?.canUndo ?? false)
    }

    func testAnUnrelatedPaintLeavesNothingBehind() {
        let (view, style) = styled("if x", [RawSpan(from: 0, to: 2, kind: "keyword")])
        view.show(style)
        view.string = "x"
        let runner = FakeStyleRunner()
        let other = StyleLink(runner: runner)
        other.start()
        runner.events?.ready()
        other.request("x")
        runner.events?.spans(runner.sent[0].ticket, [])
        view.show(other)
        XCTAssertNil(color(view, at: 0))
    }

    func testSpansForOtherTextAreNotPainted() {
        let (view, style) = styled("if x", [RawSpan(from: 0, to: 2, kind: "keyword")])
        view.string = "if xyz"
        view.show(style)
        XCTAssertNil(color(view, at: 0), "offsets of an older text would land in the wrong place")
    }

    func testTheColourFollowsTheAppearance() throws {
        let (view, style) = styled("if", [RawSpan(from: 0, to: 2, kind: "keyword")])
        view.show(style)
        let painted = try XCTUnwrap(color(view, at: 0))
        func resolved(_ name: NSAppearance.Name) -> NSColor {
            var found = painted
            NSAppearance(named: name)!.performAsCurrentDrawingAppearance { found = painted.usingColorSpace(.sRGB)! }
            return found
        }
        let light = resolved(.aqua)
        let dark = resolved(.darkAqua)
        XCTAssertNotEqual(light, dark)
        XCTAssertEqual(light.redComponent, 0x4a / 255.0, accuracy: 0.01)
        XCTAssertEqual(dark.redComponent, 0xb4 / 255.0, accuracy: 0.01)
    }

    func testTheProblemsRotorStepsThroughTheProblems() throws {
        let (view, _) = styled("a b c", [])
        view.problems = [
            Problem(range: NSRange(location: 0, length: 1), label: "first"),
            Problem(range: NSRange(location: 4, length: 1), label: "second"),
        ]
        view.offerProblemsRotor()
        let rotor = try XCTUnwrap(view.accessibilityCustomRotors().first)
        XCTAssertEqual(rotor.label, "Problems")
        let delegate = try XCTUnwrap(rotor.itemSearchDelegate)
        let forward = NSAccessibilityCustomRotor.SearchParameters()
        forward.searchDirection = .next
        let first = try XCTUnwrap(delegate.rotor(rotor, resultFor: forward))
        XCTAssertEqual(first.targetRange, NSRange(location: 0, length: 1))
        XCTAssertEqual(first.customLabel, "first")
        forward.currentItem = first
        XCTAssertEqual(delegate.rotor(rotor, resultFor: forward)?.targetRange, NSRange(location: 4, length: 1))
    }

    func testRevealPutsTheCaretOnTheProblem() {
        let (view, _) = styled("a b c", [])
        view.reveal(NSRange(location: 2, length: 1))
        XCTAssertEqual(view.selectedRange(), NSRange(location: 2, length: 1))
    }

    func testEnterGoesToTheProgramWhenItBindsIt() throws {
        let runner = FakeRunner()
        let link = DocumentLink(runner: runner, now: { 0 }, after: { _, _ in })
        let (_, view) = CodeEditor.makeTextView()
        view.string = "ab"
        view.use(link)
        link.start()
        runner.events?.ready()
        runner.answer(runner.last.ticket, rev: 1, "ab", binds: [RawBind(chord: "Enter", label: "New line")])
        let enter = try XCTUnwrap(
            NSEvent.keyEvent(
                with: .keyDown, location: .zero, modifierFlags: [], timestamp: 0, windowNumber: 0, context: nil,
                characters: "\r", charactersIgnoringModifiers: "\r", isARepeat: false, keyCode: 36))
        view.keyDown(with: enter)
        XCTAssertEqual(runner.last.event, .pressed(base: 1, chord: "Enter", time: 0))
        XCTAssertEqual(view.string, "ab", "the key did not type a newline of its own")
    }

    func testTheMenuShowsEachChordAsItsKey() {
        let toggle = ChordKey("Mod-/")!.shortcut
        XCTAssertEqual(toggle.key.character, "/")
        XCTAssertEqual(toggle.modifiers, .command)
        let move = ChordKey("Alt-Shift-Up")!.shortcut
        XCTAssertEqual(move.key.character, KeyEquivalent.upArrow.character)
        XCTAssertEqual(move.modifiers, [.option, .shift])
    }
}

private final class EditCounter: NSObject, NSTextStorageDelegate {
    var count = 0
    func textStorage(
        _ textStorage: NSTextStorage, didProcessEditing editedMask: NSTextStorageEditActions, range: NSRange,
        changeInLength delta: Int
    ) { count += 1 }
}

private final class MenuItem: NSObject, NSValidatedUserInterfaceItem {
    let action: Selector?
    var tag: Int { 0 }
    init(action: Selector?) { self.action = action }
}
#endif
