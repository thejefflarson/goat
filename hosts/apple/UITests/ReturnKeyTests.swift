import UIKit
import XCTest

/// Return in the real editor, from the on-screen keyboard and from a hardware one.
final class ReturnKeyTests: XCTestCase {
    private var app = XCUIApplication()

    /// A line that opens a block, so a Return after it indents by two more spaces.
    private static let opener = "qq("

    private func launch(_ arguments: [String] = []) -> XCUIElement {
        app = XCUIApplication()
        app.launchArguments = ["-goat-ui-smoke"] + arguments
        app.launch()
        let editor = app.textViews["goat code"]
        XCTAssertTrue(editor.waitForExistence(timeout: 60), "editor did not open")
        // Not before both engines are up: a tap while they load may not give the editor the keyboard.
        let history = app.staticTexts["history"]
        XCTAssertTrue(history.waitForExistence(timeout: 60), "no history element")
        let answering = NSPredicate(format: "value != 'off'")
        let runnable = NSPredicate(format: "isEnabled == true")
        wait(
            for: [
                expectation(for: answering, evaluatedWith: history),
                expectation(for: runnable, evaluatedWith: app.buttons["Run"]),
            ], timeout: 60)
        editor.tap()
        XCTAssertTrue(app.keyboards.firstMatch.waitForExistence(timeout: 30), "no on-screen keyboard")
        let focused = NSPredicate(format: "hasKeyboardFocus == true")
        wait(for: [expectation(for: focused, evaluatedWith: editor)], timeout: 30)
        return editor
    }

    private func text(_ editor: XCUIElement) -> String { editor.value as? String ?? "" }

    private func wait(_ editor: XCUIElement, for expected: String, _ message: String) {
        let predicate = NSPredicate { element, _ in (element as? XCUIElement)?.value as? String == expected }
        _ = XCTWaiter.wait(for: [expectation(for: predicate, evaluatedWith: editor)], timeout: 30)
        XCTAssertEqual(text(editor), expected, message)
    }

    /// Types the opener and returns the text once all of it is there.
    private func typeOpener(into editor: XCUIElement) -> String {
        editor.typeText(Self.opener)
        let typed = NSPredicate { element, _ in
            ((element as? XCUIElement)?.value as? String ?? "").contains(Self.opener)
        }
        wait(for: [expectation(for: typed, evaluatedWith: editor)], timeout: 30)
        return text(editor)
    }

    private func tapOnScreenReturn() {
        let key = app.keyboards.buttons.matching(NSPredicate(format: "identifier ==[c] 'return'")).firstMatch
        XCTAssertTrue(key.waitForExistence(timeout: 30), "no on-screen Return key:\n\(app.debugDescription)")
        key.tap()
    }

    /// A key press, which the on-screen keyboard never sends. `XCUIKeyboardKey.return` does
    /// not arrive as Return on iOS; a newline character does.
    private func pressHardwareReturn(_ editor: XCUIElement) {
        editor.typeKey("\n", modifierFlags: [])
    }

    /// `text` with a newline after the opener, indented one step past the opener's line.
    private func indented(_ text: String) -> String {
        guard let found = text.range(of: Self.opener) else {
            XCTFail("the opener was not typed: \(text)")
            return text
        }
        let line = text[..<found.upperBound].split(separator: "\n", omittingEmptySubsequences: false).last ?? ""
        let pad = String(repeating: " ", count: line.prefix { $0 == " " }.count + 2)
        return text.replacingCharacters(in: found.upperBound..<found.upperBound, with: "\n" + pad)
    }

    private func assertReturnIndentsAndOneUndoTakesItBack(_ pressReturn: (XCUIElement) -> Void) {
        let editor = launch()
        let before = typeOpener(into: editor)
        pressReturn(editor)
        wait(editor, for: indented(before), "Return did not indent")
        app.buttons["undoLikeShake"].tap()
        wait(editor, for: before, "one undo did not take back the newline and its indent")
    }

    func testOnScreenReturnIndentsAndOneUndoTakesItBack() {
        assertReturnIndentsAndOneUndoTakesItBack { _ in tapOnScreenReturn() }
    }

    func testHardwareReturnIndentsAndOneUndoTakesItBack() {
        assertReturnIndentsAndOneUndoTakesItBack { pressHardwareReturn($0) }
    }

    func testOnScreenReturnUsesTheActiveSuggestion() {
        let editor = launch()
        editor.typeText(" forw")
        XCTAssertTrue(
            app.tables["suggestions"].waitForExistence(timeout: 60), "no suggestions in \(text(editor).debugDescription)")
        var expected = text(editor)
        guard let word = expected.range(of: " forw") else { return XCTFail("the word was not typed: \(expected)") }
        expected.replaceSubrange(word, with: " forward")
        tapOnScreenReturn()
        wait(editor, for: expected, "Return did not use the suggestion")
        XCTAssertFalse(app.tables["suggestions"].exists, "the list stayed up")
    }

    func testAPastedNewlineIsNotIndented() {
        // iOS ignores a pasteboard write from an app in the background.
        XCUIApplication(bundleIdentifier: Bundle.main.bundleIdentifier ?? "").activate()
        UIPasteboard.general.string = "\n"
        let editor = launch()
        // Below the last line, so that the caret is at the end of the document both times.
        let end = editor.coordinate(withNormalizedOffset: CGVector(dx: 0.5, dy: 0.9))
        end.tap()
        let before = typeOpener(into: editor)
        XCTAssertTrue(before.hasSuffix(Self.opener), "the caret was not at the end: \(before)")
        end.press(forDuration: 1)
        let paste = app.menuItems["Paste"]
        XCTAssertTrue(paste.waitForExistence(timeout: 30), "no Paste in the menu:\n\(app.debugDescription)")
        paste.tap()
        wait(editor, for: before + "\n", "the pasted newline was changed")
    }

    private static let japanese = [
        "-AppleLanguages", "(ja)", "-AppleKeyboards", "(\"ja_JP-Romaji@sw=QWERTY-Japanese;hw=Automatic\")",
    ]

    /// Leaves "か" composing. iOS sometimes shows the kana layout, with a key for it, although
    /// the launch arguments ask for the one with Latin letters.
    private func composeKa() {
        let kana = app.keyboards.keys["か"]
        let latin = app.keyboards.keys["k"]
        let either = NSPredicate { _, _ in (kana.exists && kana.isHittable) || (latin.exists && latin.isHittable) }
        let shown = XCTWaiter.wait(for: [expectation(for: either, evaluatedWith: app)], timeout: 30)
        XCTAssertEqual(shown, .completed, "no Japanese keyboard:\n\(app.debugDescription)")
        if kana.exists { return kana.tap() }
        latin.tap()
        app.keyboards.keys["a"].tap()
    }

    private func assertReturnOnlyConfirmsMarkedText(_ pressReturn: (XCUIElement) -> Void) {
        let editor = launch(Self.japanese)
        let before = text(editor)
        composeKa()
        let composed = NSPredicate { element, _ in
            ((element as? XCUIElement)?.value as? String ?? "").contains("か")
        }
        wait(for: [expectation(for: composed, evaluatedWith: editor)], timeout: 30)
        let composing = text(editor)
        XCTAssertNotEqual(composing, before)
        pressReturn(editor)
        wait(editor, for: composing, "the confirming Return did more than confirm")
        pressReturn(editor)
        let next = NSPredicate { element, _ in
            ((element as? XCUIElement)?.value as? String ?? "").contains("か\n")
        }
        wait(for: [expectation(for: next, evaluatedWith: editor)], timeout: 30)
    }

    func testOnScreenReturnOnlyConfirmsMarkedText() {
        assertReturnOnlyConfirmsMarkedText { _ in tapOnScreenReturn() }
    }

    func testHardwareReturnOnlyConfirmsMarkedText() {
        assertReturnOnlyConfirmsMarkedText { pressHardwareReturn($0) }
    }
}
