import XCTest

@testable import GoatKit

private func units(_ text: String) -> [UInt16] { Array(text.utf16) }

private func options(_ labels: [String]) -> [CompletionOption] {
    labels.map { CompletionOption(kind: .variable, label: $0, detail: "") }
}

/// A popup that asked, and the answer it gets for `text` with the caret at its end.
private func answer(
    _ popup: CompletionPopup, _ text: String, from: Int?, _ labels: [String] = [], explicit: Bool = false,
    ready: Bool = true
) -> CompletionPopup {
    let asked = popup.asking()
    return asked.arrive(
        .init(
            ticket: asked.ticket, text: units(text), caret: units(text).count, explicit: explicit, ready: ready,
            from: from, options: options(labels)))
}

private func opened(_ labels: [String] = ["alpha", "beta", "gamma"]) -> CompletionPopup {
    answer(CompletionPopup(), "a", from: 0, labels)
}

/// The cases of `web/popup.test.ts`, over the Swift popup.
final class CompletionPopupTests: XCTestCase {
    func testTypingALetterOpensTheListWithTheFirstOptionActive() {
        let popup = opened()
        XCTAssertEqual(popup.phase, .list)
        XCTAssertEqual(popup.active, 0)
        XCTAssertEqual(popup.options.map(\.label), ["alpha", "beta", "gamma"])
    }

    func testTypingOpensOnlyAfterALetterADotOrADoubleColon() {
        XCTAssertFalse(CompletionPopup.opensOnTyping(units("x = "), from: 4, caret: 4))
        XCTAssertTrue(CompletionPopup.opensOnTyping(units("p."), from: 2, caret: 2))
        XCTAssertFalse(CompletionPopup.opensOnTyping(units(".."), from: 2, caret: 2))
        XCTAssertTrue(CompletionPopup.opensOnTyping(units("T::"), from: 3, caret: 3))
        XCTAssertTrue(CompletionPopup.opensOnTyping(units("pe"), from: 0, caret: 2))
        XCTAssertEqual(answer(CompletionPopup(), "x = ", from: 4, ["a"]).phase, .closed)
        XCTAssertEqual(answer(CompletionPopup(), "x = ", from: 4, ["a"], explicit: true).phase, .list)
    }

    func testArrowsWrapAndPagesStopAtTheEnds() {
        var popup = answer(CompletionPopup(), "n", from: 0, (0..<20).map { "n\($0)" })
        func press(_ key: PopupKey) { popup = popup.press(key).popup }
        press(.up)
        XCTAssertEqual(popup.active, 19)
        press(.down)
        XCTAssertEqual(popup.active, 0)
        press(.pageDown)
        XCTAssertEqual(popup.active, CompletionPopup.maxRows)
        press(.pageDown)
        press(.pageDown)
        XCTAssertEqual(popup.active, 19)
        press(.pageUp)
        XCTAssertEqual(popup.active, 19 - CompletionPopup.maxRows)
        press(.pageUp)
        press(.pageUp)
        XCTAssertEqual(popup.active, 0)
    }

    func testEnterAcceptsAndAClosedPopupTakesNoKey() {
        XCTAssertTrue(opened().press(.enter).accept)
        for key in PopupKey.allCases {
            XCTAssertFalse(CompletionPopup().press(key).handled, "\(key)")
        }
    }

    func testEscapeKeepsTheWordQuietUntilAskedByKey() {
        let dismissed = opened().press(.escape).popup
        XCTAssertEqual(dismissed.phase, .closed)
        XCTAssertEqual(answer(dismissed, "al", from: 0, ["alpha"]).phase, .closed)
        XCTAssertEqual(answer(dismissed, "al", from: 0, ["alpha"], explicit: true).phase, .list)
    }

    func testAStaleAnswerIsDropped() {
        let asked = CompletionPopup().asking()
        let newer = asked.asking()
        let late = newer.arrive(
            .init(ticket: asked.ticket, text: units("a"), caret: 1, explicit: false, ready: true, from: 0,
                options: options(["alpha"])))
        XCTAssertEqual(late, newer)
    }

    func testANoteAnswersOnlyARequestByKey() {
        XCTAssertEqual(answer(CompletionPopup(), "a", from: nil).phase, .closed)
        XCTAssertEqual(answer(CompletionPopup(), "a", from: nil, explicit: true).note, "No suggestions here")
        XCTAssertEqual(
            answer(CompletionPopup(), "a", from: nil, explicit: true, ready: false).note, "goat is still starting…")
        let note = answer(CompletionPopup(), "a", from: nil, explicit: true)
        XCTAssertFalse(note.press(.enter).handled)
        XCTAssertTrue(note.press(.escape).handled)
    }

    func testAcceptingReplacesTheWordAndLeavesTheCaretAfterIt() {
        let popup = opened()
        let replacement = popup.accepted
        XCTAssertEqual(replacement, .init(range: NSRange(location: 0, length: 1), insert: "alpha"))
        let after = popup.afterAccept(replacement!)
        XCTAssertEqual(after.phase, .closed)
        XCTAssertEqual(after.caret, 5)
        XCTAssertEqual(after.dismissedFrom, 0)
    }

    func testTheCountIsSaidOnceAndAgainOnlyWhenItChanges() {
        let one = answer(CompletionPopup(), "a", from: 0, ["alpha"])
        XCTAssertEqual(
            CompletionPopup.announcement(from: CompletionPopup(), to: one), "1 suggestion. Enter to use it.")
        XCTAssertEqual(
            CompletionPopup.announcement(from: one, to: opened()),
            "3 suggestions. Up and down to choose, Enter to use one.")
        XCTAssertNil(CompletionPopup.announcement(from: opened(), to: opened()))
    }

    func testThePopupStaysInTheViewportAboveWhenBelowHasNoRoom() {
        let viewport = CGRect(x: 0, y: 0, width: 300, height: 200)
        let size = CGSize(width: 120, height: 90)
        func place(_ x: CGFloat, _ y: CGFloat) -> CGRect {
            CompletionPopup.place(size, at: CGRect(x: x, y: y, width: 1, height: 20), in: viewport, rowHeight: 22)
        }
        XCTAssertEqual(place(10, 10), CGRect(x: 10, y: 30, width: 120, height: 90))
        XCTAssertEqual(place(290, 170), CGRect(x: 180, y: 80, width: 120, height: 90))
        XCTAssertEqual(place(10, 60), CGRect(x: 10, y: 80, width: 120, height: 90))
    }

    func testAPopupTallerThanTheRoomShrinksRatherThanCoverTheLine() {
        let viewport = CGRect(x: 0, y: 40, width: 300, height: 120)
        let line = CGRect(x: 0, y: 90, width: 1, height: 20)
        let placed = CompletionPopup.place(CGSize(width: 100, height: 176), at: line, in: viewport, rowHeight: 22)
        XCTAssertEqual(placed, CGRect(x: 0, y: 110, width: 100, height: 50))
    }
}

@MainActor
private final class FakeCompleter: Completer {
    var canComplete = true
    var onCompletions: ((UInt64, RawCompletions) -> Void)?
    var asked: [(text: String, cursor: Int, ticket: UInt64)] = []

    func complete(_ text: String, cursor: Int, ticket: UInt64) { asked.append((text, cursor, ticket)) }

    func answer(from: Int?, _ labels: [String]) {
        onCompletions?(
            asked.last!.ticket,
            RawCompletions(from: from, options: labels.map { RawOption(kind: "variable", label: $0, detail: "") }))
    }
}

@MainActor
private final class FakeCompletionView: CompletionView {
    var isComposing = false
    var undoManager: UndoManager? { nil }
    var text = ""
    var selection = NSRange(location: 0, length: 0)
    var announced: [String] = []
    var shown = CompletionPopup()
    var replaced: [(NSRange, String)] = []

    func currentText() -> String { text }
    func currentSelection() -> NSRange { selection }
    func apply(range: NSRange, with insert: String, selecting: NSRange) {}
    func announce(_ label: String) { announced.append(label) }
    func reveal(_ range: NSRange) {}
    func showCompletions(_ popup: CompletionPopup) { shown = popup }
    func replaceByCompletion(_ range: NSRange, with label: String) {
        replaced.append((range, label))
        text = (text as NSString).replacingCharacters(in: range, with: label)
        selection = NSRange(location: range.location + label.utf16.count, length: 0)
    }

    func set(_ text: String) {
        self.text = text
        selection = NSRange(location: text.utf16.count, length: 0)
    }
}

@MainActor
final class CompletionControllerTests: XCTestCase {
    private var completer = FakeCompleter()
    private var view = FakeCompletionView()
    private var controller: CompletionController!

    override func setUp() async throws {
        completer = FakeCompleter()
        view = FakeCompletionView()
        controller = CompletionController(completer: completer, view: view)
    }

    private func type(_ text: String) {
        view.set(text)
        controller.selectionChanged()
        controller.textChanged(typed: true)
        controller.selectionChanged()
    }

    func testTheCursorIsSentInBytesAndTheReplyComesBackInUnits() {
        let text = "é = \"😀\"; va"
        type(text)
        XCTAssertEqual(completer.asked.last?.cursor, text.utf8.count)
        XCTAssertNotEqual(text.utf8.count, text.utf16.count)
        completer.answer(from: text.utf8.count - 2, ["value"])
        XCTAssertEqual(view.shown.from, text.utf16.count - 2)
        XCTAssertTrue(controller.press(.enter))
        XCTAssertEqual(view.text, "é = \"😀\"; value")
        XCTAssertEqual(view.selection.location, view.text.utf16.count)
    }

    func testARepliedTextThatHasMovedOnIsDropped() {
        type("v")
        view.set("v ")
        completer.answer(from: 0, ["value"])
        XCTAssertEqual(view.shown.phase, .closed)
    }

    func testARepliedCaretThatHasMovedIsDropped() {
        type("va")
        view.selection = NSRange(location: 1, length: 0)
        controller.selectionChanged()
        completer.answer(from: 0, ["value"])
        XCTAssertEqual(view.shown.phase, .closed)
    }

    func testMovingTheCaretClosesAnOpenList() {
        type("va")
        completer.answer(from: 0, ["value"])
        view.selection = NSRange(location: 0, length: 0)
        controller.selectionChanged()
        XCTAssertEqual(view.shown.phase, .closed)
    }

    func testNothingIsAskedOrShownWhileAnInputMethodComposes() {
        view.isComposing = true
        type("v")
        controller.request()
        XCTAssertTrue(completer.asked.isEmpty)
        XCTAssertEqual(view.shown.phase, .closed)
    }

    func testDeletingAsksOnlyWhileThePopupIsOpen() {
        view.set("va")
        controller.textChanged(typed: false)
        XCTAssertTrue(completer.asked.isEmpty)
        type("va")
        completer.answer(from: 0, ["value"])
        view.set("v")
        controller.textChanged(typed: false)
        XCTAssertEqual(completer.asked.count, 2)
    }

    func testEnterIsTheEditorsWhileTheListIsBehindTheText() {
        type("va")
        completer.answer(from: 0, ["value"])
        type("va ")
        XCTAssertFalse(controller.press(.enter))
        controller.accept(row: 0)
        XCTAssertTrue(view.replaced.isEmpty)
    }

    func testEscapeDropsAReplyStillOnItsWay() {
        type("v")
        completer.answer(from: 0, ["value"])
        type("va")
        XCTAssertTrue(controller.press(.escape))
        completer.answer(from: 0, ["value"])
        XCTAssertEqual(view.shown.phase, .closed)
    }

    func testAChosenRowIsUsed() {
        type("v")
        completer.answer(from: 0, ["value", "vector"])
        controller.accept(row: 1)
        XCTAssertEqual(view.text, "vector")
    }

    func testTheCountIsSaidOnceThenEachSuggestionAsItIsReached() {
        type("v")
        completer.answer(from: 0, ["value", "vector"])
        XCTAssertEqual(
            view.announced, ["2 suggestions. Up and down to choose, Enter to use one. value, 1 of 2"])
        controller.press(.down)
        XCTAssertEqual(view.announced.last, "vector, 2 of 2")
        type("ve")
        completer.answer(from: 0, ["value", "vector"])
        XCTAssertEqual(view.announced.count, 2)
    }

    func testARequestByKeyBeforeTheEngineIsReadySaysSo() {
        completer.canComplete = false
        view.set("v")
        controller.request()
        XCTAssertEqual(view.shown.note, CompletionPopup.starting)
        XCTAssertEqual(view.announced, [CompletionPopup.starting])
    }

    func testARequestByKeyWithASelectionDoesNothing() {
        view.text = "value"
        view.selection = NSRange(location: 0, length: 5)
        controller.request()
        XCTAssertTrue(completer.asked.isEmpty)
    }

    func testAnOffsetPastTheCaretFromTheEngineIsNotUsed() {
        type("v")
        completer.answer(from: 99, ["value"])
        XCTAssertEqual(view.shown.phase, .closed)
        type("va")
        completer.answer(from: -5, ["value"])
        XCTAssertEqual(view.shown.from, 0)
    }

    func testAnEngineMessageDecodes() throws {
        XCTAssertEqual(
            StyleMessage.decode(
                #"{"type":"completions","ticket":3,"from":null,"options":[]}"#),
            .completions(ticket: 3, found: RawCompletions(from: nil, options: [])))
        XCTAssertEqual(
            StyleMessage.decode(
                #"{"type":"completions","ticket":4,"from":1,"options":[{"kind":"field","label":"x","detail":""}]}"#),
            .completions(
                ticket: 4, found: RawCompletions(from: 1, options: [RawOption(kind: "field", label: "x", detail: "")])))
    }
}

/// Questions asked while the style engine is still starting, over the real `StyleLink`.
@MainActor
final class EarlyCompletionTests: XCTestCase {
    private var runner = FakeStyleRunner()
    private var view = FakeCompletionView()
    private var link: StyleLink!
    private var controller: CompletionController!

    override func setUp() async throws {
        runner = FakeStyleRunner()
        view = FakeCompletionView()
        link = StyleLink(runner: runner)
        controller = CompletionController(completer: link, view: view)
        link.start()
    }

    private func type(_ text: String) {
        view.set(text)
        controller.textChanged(typed: true)
    }

    private func answerNewest(_ labels: [String]) {
        guard let asked = runner.completions.last else { return }
        runner.events?.completions(
            asked.ticket,
            RawCompletions(from: 0, options: labels.map { RawOption(kind: "variable", label: $0, detail: "") }))
    }

    func testAQuestionTypedBeforeTheEngineIsReadyIsAnsweredOnceItIs() {
        type("v")
        type("va")
        XCTAssertTrue(runner.completions.isEmpty)
        runner.events?.ready()
        XCTAssertEqual(runner.completions.map(\.text), ["va"], "only the newest question is asked")
        XCTAssertEqual(runner.completions.map(\.cursor), [2])
        answerNewest(["value"])
        XCTAssertEqual(view.shown.phase, .list)
        XCTAssertEqual(view.shown.options.map(\.label), ["value"])
    }

    func testARequestByKeyShowsTheStartingNoteAndThenTheList() {
        view.set("v")
        controller.request()
        XCTAssertEqual(view.shown.note, CompletionPopup.starting)
        runner.events?.ready()
        answerNewest(["value"])
        XCTAssertEqual(view.shown.phase, .list)
    }

    func testAnEarlyQuestionWhoseCaretMovedIsNotAnswered() {
        type("va")
        view.selection = NSRange(location: 1, length: 0)
        runner.events?.ready()
        answerNewest(["value"])
        XCTAssertEqual(view.shown.phase, .closed)
    }

    func testAnEarlyQuestionOverAChangedTextIsNotAnswered() {
        type("va")
        view.text = "xy"
        runner.events?.ready()
        answerNewest(["value"])
        XCTAssertEqual(view.shown.phase, .closed)
    }

    func testEscapingTheStartingNoteDropsTheQuestion() {
        view.set("v")
        controller.request()
        XCTAssertTrue(controller.press(.escape))
        runner.events?.ready()
        answerNewest(["value"])
        XCTAssertEqual(view.shown.phase, .closed)
    }

    func testAStoppedEngineForgetsTheQuestionItWasHolding() {
        type("v")
        link.stop()
        link.start()
        runner.events?.ready()
        XCTAssertTrue(runner.completions.isEmpty)
    }
}
