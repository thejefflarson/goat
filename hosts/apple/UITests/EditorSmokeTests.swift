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
