import XCTest

final class EditorSmokeTests: XCTestCase {
    func testRunDrawsTheStarterProgram() {
        let app = XCUIApplication()
        app.launchArguments = ["-goat-ui-smoke"]
        app.launch()

        XCTAssertTrue(app.textViews["goat code"].waitForExistence(timeout: 30), "editor did not open")

        // By identifier: the web page also labels its own canvas "drawing".
        let canvas = app.otherElements["canvas"]
        XCTAssertTrue(canvas.waitForExistence(timeout: 30), "canvas missing")

        let run = app.buttons["Run"]
        wait(for: [expectation(for: NSPredicate(format: "isEnabled == true"), evaluatedWith: run)], timeout: 60)
        run.tap()

        wait(for: [expectation(for: NSPredicate(format: "value == 'finished'"), evaluatedWith: canvas)], timeout: 60)
        XCTAssertFalse(app.staticTexts.matching(NSPredicate(format: "label BEGINSWITH 'problem:'")).firstMatch.exists)
    }
}

final class PlayModeTests: XCTestCase {
    func testPlayShowsTheCanvasFullScreenAndCloseReturnsToTheEditor() {
        let app = XCUIApplication()
        app.launchArguments = ["-goat-ui-smoke"]
        app.launch()

        let editor = app.textViews["goat code"]
        XCTAssertTrue(editor.waitForExistence(timeout: 30), "editor did not open")
        let play = app.buttons["Play"]
        wait(for: [expectation(for: NSPredicate(format: "isEnabled == true"), evaluatedWith: play)], timeout: 60)
        play.tap()

        let canvas = app.otherElements["canvas"]
        XCTAssertTrue(canvas.waitForExistence(timeout: 30), "canvas missing in Play")
        XCTAssertFalse(editor.exists, "the editor is still showing in Play")
        wait(for: [expectation(for: NSPredicate(format: "value == 'finished'"), evaluatedWith: canvas)], timeout: 60)
        XCTAssertEqual(canvas.frame, app.windows.firstMatch.frame, "the canvas does not fill the screen")

        // A touch brings the Close button back if it has faded.
        canvas.tap()
        let close = app.buttons["closePlay"]
        XCTAssertTrue(close.waitForExistence(timeout: 10), "no Close button")
        close.tap()

        XCTAssertTrue(editor.waitForExistence(timeout: 10), "the editor did not come back")
        XCTAssertTrue(app.otherElements["canvas"].waitForExistence(timeout: 10))
        XCTAssertFalse(close.exists)
    }

    func testSwipingDownLeavesPlay() {
        let app = XCUIApplication()
        app.launchArguments = ["-goat-ui-smoke"]
        app.launch()
        let play = app.buttons["Play"]
        XCTAssertTrue(play.waitForExistence(timeout: 30))
        wait(for: [expectation(for: NSPredicate(format: "isEnabled == true"), evaluatedWith: play)], timeout: 60)
        play.tap()

        let canvas = app.otherElements["canvas"]
        XCTAssertTrue(canvas.waitForExistence(timeout: 30))
        canvas.swipeDown()
        XCTAssertTrue(app.textViews["goat code"].waitForExistence(timeout: 10), "swipe did not leave Play")
    }
}

/// Goes through the real document browser, with no `-goat-ui-smoke` shortcut: Create
/// Document must produce a file in local Documents and open the editor on it.
final class CreateDocumentTests: XCTestCase {
    func testCreateDocumentOpensTheEditor() {
        let app = XCUIApplication()
        app.launch()

        // The control is a button labelled "Create Document" on an empty browser and
        // "Add" in the navigation bar otherwise; accept either.
        let candidates = [
            app.buttons["Create Document"],
            app.navigationBars.buttons["Add"],
            app.buttons["Add"],
        ]
        let deadline = Date().addingTimeInterval(30)
        var create: XCUIElement?
        while create == nil, Date() < deadline {
            create = candidates.first { $0.exists && $0.isHittable }
            if create == nil { Thread.sleep(forTimeInterval: 0.5) }
        }
        guard let create else {
            attachTree(of: app, named: "browser without a create button")
            return XCTFail("no Create Document control in the browser")
        }
        create.tap()

        let editor = app.textViews["goat code"]
        if !editor.waitForExistence(timeout: 30) {
            attachTree(of: app, named: "after tapping create")
            XCTFail("the editor did not open after creating a document")
        }
    }

    private func attachTree(of app: XCUIApplication, named name: String) {
        let attachment = XCTAttachment(string: app.debugDescription)
        attachment.name = name
        attachment.lifetime = .keepAlways
        add(attachment)
        print("ELEMENT TREE (\(name)):\n\(app.debugDescription)")
    }
}

/// Types into the real editor and undoes it. Goat owns the document and its history, so the
/// editor's "history" element (shown under `-goat-ui-smoke`) reports what goat can undo and
/// redo. XCUITest cannot shake a device, so the Undo and Redo buttons shown under the same
/// argument ask the text view's `undoManager`, which is what shake, the Edit menu, the
/// three-finger gestures and the shortcut bar ask.
final class EditorUndoTests: XCTestCase {
    private var app = XCUIApplication()

    private func launch() -> (editor: XCUIElement, history: XCUIElement) {
        app = XCUIApplication()
        app.launchArguments = ["-goat-ui-smoke"]
        app.launch()
        let editor = app.textViews["goat code"]
        XCTAssertTrue(editor.waitForExistence(timeout: 30), "editor did not open")
        let history = app.staticTexts["history"]
        XCTAssertTrue(history.waitForExistence(timeout: 30), "goat is not answering")
        return (editor, history)
    }

    private func wait(_ element: XCUIElement, value: String, _ message: String) {
        wait(
            for: [expectation(for: NSPredicate(format: "value == %@", value), evaluatedWith: element)], timeout: 30)
        XCTAssertEqual(element.value as? String, value, message)
    }

    private func text(_ editor: XCUIElement) -> String { editor.value as? String ?? "" }

    func testTypingIsAStepInGoatsHistoryAndUndoTakesItBack() {
        let (editor, history) = launch()
        wait(history, value: "none", "a fresh document has no history")

        editor.tap()
        editor.typeText("zzz")
        wait(history, value: "undo", "typing is goat's undo step")
        XCTAssertTrue(text(editor).contains("zzz"))

        app.buttons["undoLikeShake"].tap()
        wait(history, value: "redo", "goat's history moved to redo")
        XCTAssertFalse(text(editor).contains("zzz"), "the undo reached the text")

        app.buttons["redoLikeShake"].tap()
        wait(history, value: "undo", "goat's history moved back")
        XCTAssertTrue(text(editor).contains("zzz"), "the redo reached the text")
    }

    func testTypingAfterAnUndoEndsTheRedo() {
        let (editor, history) = launch()
        editor.tap()
        editor.typeText("q")
        wait(history, value: "undo", "typing is goat's undo step")
        app.buttons["undoLikeShake"].tap()
        wait(history, value: "redo", "goat's history moved to redo")
        editor.typeText("r")
        wait(history, value: "undo", "new typing ends the redo")
    }
}

/// Completion in the real editor, by touch: typing opens the list over the window, clear of
/// the keyboard, a row is chosen with a tap or Return, and one undo takes it back.
final class CompletionTests: XCTestCase {
    private var app = XCUIApplication()

    private func launch() -> XCUIElement {
        app = XCUIApplication()
        app.launchArguments = ["-goat-ui-smoke"]
        app.launch()
        let editor = app.textViews["goat code"]
        XCTAssertTrue(editor.waitForExistence(timeout: 60), "editor did not open")
        XCTAssertTrue(app.staticTexts["history"].waitForExistence(timeout: 60), "goat is not answering")
        return editor
    }

    private func text(_ editor: XCUIElement) -> String { editor.value as? String ?? "" }

    private func wait(_ editor: XCUIElement, _ message: String, until matches: @escaping (String) -> Bool) {
        let predicate = NSPredicate { element, _ in matches((element as? XCUIElement)?.value as? String ?? "") }
        wait(for: [expectation(for: predicate, evaluatedWith: editor)], timeout: 60)
        XCTAssertTrue(matches(text(editor)), "\(message): \(text(editor))")
    }

    private func count(_ word: String, in editor: XCUIElement) -> Int {
        text(editor).components(separatedBy: word).count - 1
    }

    /// goat makes the new line, so its answer can come after the next letter, and an answer
    /// that changes the text closes the list: the word is typed once the lines are in.
    private func type(_ word: String, after returns: Int, in editor: XCUIElement) {
        let lines = count("\n", in: editor) + returns
        editor.typeText(String(repeating: "\n", count: returns))
        wait(editor, "Return made no line") { $0.components(separatedBy: "\n").count - 1 == lines }
        editor.typeText(word)
    }

    private func attachScreen(_ name: String) {
        let attachment = XCTAttachment(screenshot: XCUIScreen.main.screenshot())
        attachment.name = name
        attachment.lifetime = .keepAlways
        add(attachment)
    }

    func testATappedSuggestionIsUsedAndOneUndoTakesItBack() {
        let editor = launch()
        editor.tap()
        let before = count("forward", in: editor)
        type("forw", after: 1, in: editor)
        let row = app.tables["suggestions"].cells.matching(NSPredicate(format: "label BEGINSWITH 'forward'"))
            .firstMatch
        XCTAssertTrue(row.waitForExistence(timeout: 60), "no suggestion in \(text(editor).debugDescription)")
        XCTAssertTrue(row.isHittable, "the list is covered")
        if app.keyboards.firstMatch.exists {
            XCTAssertLessThanOrEqual(row.frame.maxY, app.keyboards.firstMatch.frame.minY, "behind the keyboard")
        }
        attachScreen("completion popup")
        row.tap()
        wait(editor, "the row was not used") { $0.components(separatedBy: "forward").count - 1 == before + 1 }
        XCTAssertFalse(app.tables["suggestions"].exists, "the list stayed up")

        app.buttons["undoLikeShake"].tap()
        wait(editor, "undo did not take back the completion") {
            $0.components(separatedBy: "forward").count - 1 == before
        }
        XCTAssertEqual(count("forw", in: editor), before + 1, "the typed word is still there")
    }

    func testTheListStaysAboveTheKeyboardForALineNearIt() {
        let editor = launch()
        editor.tap()
        let typed = String(repeating: "\n", count: 14) + "forw"
        type("forw", after: 14, in: editor)
        let row = app.tables["suggestions"].cells.firstMatch
        XCTAssertTrue(row.waitForExistence(timeout: 60), "no suggestion in \(text(editor).debugDescription)")
        XCTAssertTrue(text(editor).contains(typed), "typing was lost: \(text(editor).debugDescription)")
        XCTAssertTrue(row.isHittable, "the list is covered")
        let keyboard = app.keyboards.firstMatch
        let floor = keyboard.exists ? keyboard.frame.minY : app.windows.firstMatch.frame.maxY
        XCTAssertLessThanOrEqual(row.frame.maxY, floor, "behind the keyboard")
        XCTAssertLessThanOrEqual(row.frame.maxX, app.windows.firstMatch.frame.maxX, "off the right edge")
        attachScreen("completion popup near the keyboard")
    }

    func testReturnUsesTheActiveSuggestion() {
        let editor = launch()
        editor.tap()
        let before = count("forward", in: editor)
        type("forw", after: 1, in: editor)
        XCTAssertTrue(
            app.tables["suggestions"].waitForExistence(timeout: 60), "no suggestions in \(text(editor).debugDescription)")
        editor.typeText("\n")
        wait(editor, "Return did not use the suggestion") {
            $0.components(separatedBy: "forward").count - 1 == before + 1
        }
        XCTAssertFalse(app.tables["suggestions"].exists, "the list stayed up")
    }
}
