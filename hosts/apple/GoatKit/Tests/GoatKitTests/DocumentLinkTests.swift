import XCTest

@testable import GoatKit

@MainActor
final class FakeRunner: DocumentRunner {
    var events: DocumentRunnerEvents?
    var sent: [(event: DocumentEvent, ticket: UInt64)] = []
    var starts = 0
    var stops = 0

    func start(_ events: DocumentRunnerEvents) {
        starts += 1
        self.events = events
    }

    func stop() { stops += 1 }

    func send(_ event: DocumentEvent, ticket: UInt64) { sent.append((event, ticket)) }

    var last: (event: DocumentEvent, ticket: UInt64) { sent[sent.count - 1] }

    func answer(_ ticket: UInt64, rev: Int, _ text: String, anchor: Int = 0, head: Int = 0, undo: Bool = false,
                redo: Bool = false, binds: [RawBind] = []) {
        events?.doc(ticket, RawDoc(rev: rev, text: text, anchor: anchor, head: head, canUndo: undo, canRedo: redo), binds)
    }
}

@MainActor
final class FakeView: DocumentView {
    var text: String
    var selection = NSRange(location: 0, length: 0)
    var isComposing = false
    var undoManager: UndoManager?
    var applied: [(range: NSRange, insert: String, selecting: NSRange)] = []
    var announced: [String] = []

    init(_ text: String) { self.text = text }

    func currentText() -> String { text }
    func currentSelection() -> NSRange { selection }

    func apply(range: NSRange, with insert: String, selecting: NSRange) {
        text = (text as NSString).replacingCharacters(in: range, with: insert)
        selection = selecting
        applied.append((range, insert, selecting))
    }

    func announce(_ label: String) { announced.append(label) }

    var revealed: [NSRange] = []
    func reveal(_ range: NSRange) { revealed.append(range) }

    /// The widget's own typing: `insert` replaces `range`, the caret lands after it.
    func type(_ insert: String, at range: NSRange) {
        text = (text as NSString).replacingCharacters(in: range, with: insert)
        selection = NSRange(location: range.location + (insert as NSString).length, length: 0)
    }
}

@MainActor
final class DocumentLinkTests: XCTestCase {
    private var runner = FakeRunner()
    private var view = FakeView("")
    private var link: DocumentLink!
    private var clock = 0
    private var delayed: [@MainActor () -> Void] = []

    private func make(_ text: String) {
        runner = FakeRunner()
        view = FakeView(text)
        link = DocumentLink(runner: runner, now: { [unowned self] in clock }, after: { [unowned self] _, run in delayed.append(run) })
        link.attach(view)
        link.start()
    }

    /// Starts the program and answers the load, as goat would.
    private func settle(_ text: String, rev: Int = 1) {
        make(text)
        runner.events?.ready()
        XCTAssertEqual(runner.last.event, .loaded(text))
        runner.answer(runner.last.ticket, rev: rev, text)
        XCTAssertTrue(link.active)
    }

    func testTheWidgetsTextIsLoadedWhenTheProgramIsReady() {
        make("héllo")
        XCTAssertFalse(link.active)
        XCTAssertTrue(runner.sent.isEmpty)
        runner.events?.ready()
        XCTAssertEqual(runner.sent.count, 1)
        XCTAssertEqual(runner.last.event, .loaded("héllo"))
        runner.answer(1, rev: 4, "héllo")
        XCTAssertTrue(link.active)
        XCTAssertEqual(runner.sent.count, 1, "nothing changed meanwhile, so nothing more is sent")
        XCTAssertTrue(view.applied.isEmpty)
    }

    func testAChangeIsReportedInUTF8BytesAgainstTheRevisionShown() {
        settle("héllo", rev: 4)
        view.type("!", at: NSRange(location: 2, length: 0))
        link.changed()
        XCTAssertEqual(
            runner.last.event, .changed(base: 4, from: 3, to: 3, text: "!", group: .type, time: 0))
    }

    func testAReplacementIsReportedWithTheBytesItRemoves() {
        settle("a€c")
        view.type("X", at: NSRange(location: 1, length: 1))
        link.changed(.paste)
        XCTAssertEqual(runner.last.event, .changed(base: 1, from: 1, to: 4, text: "X", group: .paste, time: 0))
    }

    func testOnlyTheAnswerToTheLastEventIsShown() {
        settle("ab")
        view.type("c", at: NSRange(location: 2, length: 0))
        link.changed()
        let first = runner.last.ticket
        view.type("d", at: NSRange(location: 3, length: 0))
        link.changed()
        let second = runner.last.ticket
        runner.answer(first, rev: 2, "abc")
        XCTAssertTrue(view.applied.isEmpty, "a reply that raced a later keystroke is dropped")
        runner.answer(second, rev: 3, "abcd")
        XCTAssertTrue(view.applied.isEmpty, "the widget already shows it")
        XCTAssertEqual(view.text, "abcd")
    }

    func testAnAnswerReplacesOnlyTheStretchBetweenTheSharedEnds() {
        settle("abcdef")
        view.selection = NSRange(location: 6, length: 0)
        link.selected()
        runner.answer(runner.last.ticket, rev: 2, "abXYef", anchor: 6, head: 6)
        XCTAssertEqual(view.applied.count, 1)
        XCTAssertEqual(view.applied[0].range, NSRange(location: 2, length: 2))
        XCTAssertEqual(view.applied[0].insert, "XY")
        XCTAssertEqual(view.applied[0].selecting, NSRange(location: 6, length: 0))
    }

    func testTheCaretOfAnAnswerIsInUnitsOfTheWidget() {
        settle("a😀b")
        view.type("x", at: NSRange(location: 0, length: 0))
        link.changed()
        runner.answer(runner.last.ticket, rev: 2, "xa😀bz", anchor: 6, head: 6)
        XCTAssertEqual(view.text, "xa😀bz")
        XCTAssertEqual(view.selection, NSRange(location: 4, length: 0), "byte 6 follows the emoji, which is two units")
    }

    func testAnAnswerMadeBeforeAMovedCaretNeverTakesTheCaretBack() {
        settle("abc")
        view.type("d", at: NSRange(location: 3, length: 0))
        link.changed()
        let ticket = runner.last.ticket
        view.selection = NSRange(location: 1, length: 0)
        runner.answer(ticket, rev: 2, "abcd", anchor: 4, head: 4)
        XCTAssertEqual(view.selection, NSRange(location: 1, length: 0))
        XCTAssertEqual(runner.last.event, .selected(base: 2, anchor: 1, head: 1))
    }

    func testNothingIsSentOrAppliedWhileAnInputMethodComposes() {
        settle("ab")
        view.type("c", at: NSRange(location: 2, length: 0))
        link.changed()
        let outstanding = runner.last.ticket
        view.isComposing = true
        view.type("ㄋ", at: NSRange(location: 3, length: 0))
        let before = runner.sent.count
        link.changed()
        link.selected()
        XCTAssertEqual(runner.sent.count, before)
        runner.answer(outstanding, rev: 2, "zz")
        XCTAssertTrue(view.applied.isEmpty)

        view.isComposing = false
        view.type("你", at: NSRange(location: 3, length: 1))
        link.changed()
        XCTAssertEqual(runner.sent.count, before + 1, "one change for the whole composition")
        XCTAssertEqual(runner.last.event, .changed(base: 1, from: 3, to: 3, text: "你", group: .ime, time: 0))
    }

    func testASelectionReportedBeforeItsTextChangeWaitsForTheChange() {
        settle("ab")
        view.type("c", at: NSRange(location: 2, length: 0))
        let before = runner.sent.count
        link.selected()
        XCTAssertEqual(runner.sent.count, before, "the text the caret belongs to is not reported yet")
        link.changed()
        link.selected()
        XCTAssertEqual(runner.sent.count, before + 2)
        XCTAssertEqual(runner.last.event, .selected(base: 1, anchor: 3, head: 3))
    }

    func testACompositionThatChangedNothingReportsTheSelectionInstead() {
        settle("ab")
        view.isComposing = true
        link.selected()
        view.isComposing = false
        view.selection = NSRange(location: 1, length: 0)
        link.selected()
        XCTAssertEqual(runner.last.event, .selected(base: 1, anchor: 1, head: 1))
    }

    func testAChordIsInterceptedOnlyWhenTheProgramBindsIt() {
        settle("ab")
        XCTAssertFalse(link.pressed("Mod-z"))
        view.type("c", at: NSRange(location: 2, length: 0))
        link.changed()
        runner.answer(runner.last.ticket, rev: 2, "abc", undo: true, binds: [RawBind(chord: "Mod-z", label: "Undo")])
        XCTAssertTrue(link.canUndo)
        XCTAssertTrue(link.pressed("Mod-z"))
        XCTAssertEqual(runner.last.event, .pressed(base: 2, chord: "Mod-z", time: 0))
        XCTAssertFalse(link.pressed("Mod-q"))
        runner.answer(runner.last.ticket, rev: 3, "ab", redo: true, binds: [RawBind(chord: "Mod-z", label: "Undo")])
        XCTAssertEqual(view.text, "ab")
        XCTAssertEqual(view.announced, ["Undo"])
        XCTAssertFalse(link.canUndo)
        XCTAssertTrue(link.canRedo)
    }

    func testAMalformedAnswerStopsTheProgram() {
        settle("ab")
        runner.answer(runner.last.ticket, rev: -1, "ab")
        XCTAssertFalse(link.active)
        XCTAssertEqual(link.status, DocumentLink.undoReset)
    }

    // MARK: Failure

    func testADeadProgramLeavesTheWidgetItsTextAndStartsOverFromIt() {
        settle("ab")
        view.type("c", at: NSRange(location: 2, length: 0))
        runner.events?.failed()
        XCTAssertFalse(link.active)
        XCTAssertEqual(link.status, DocumentLink.undoReset)
        XCTAssertEqual(view.text, "abc")
        XCTAssertEqual(delayed.count, 1)
        delayed.removeFirst()()
        XCTAssertEqual(runner.starts, 2)
        runner.events?.ready()
        XCTAssertEqual(runner.last.event, .loaded("abc"), "the typing the dead program never heard of is kept")
    }

    func testThreeFailuresInAMinuteEndTheRestarts() {
        settle("ab")
        for _ in 0..<2 {
            clock += 10_000
            runner.events?.failed()
            delayed.removeFirst()()
            runner.events?.ready()
            runner.answer(runner.last.ticket, rev: 1, "ab")
        }
        clock += 10_000
        runner.events?.failed()
        XCTAssertEqual(link.status, DocumentLink.shortcutsOff)
        XCTAssertTrue(delayed.isEmpty)
        XCTAssertEqual(runner.starts, 3)
        XCTAssertFalse(link.active)
    }

    func testFailuresMoreThanAMinuteApartDoNotAddUp() {
        settle("ab")
        for _ in 0..<4 {
            clock += 61_000
            runner.events?.failed()
            XCTAssertEqual(link.status, DocumentLink.undoReset)
            delayed.removeFirst()()
            runner.events?.ready()
            runner.answer(runner.last.ticket, rev: 1, "ab")
        }
        XCTAssertTrue(link.active)
    }

    func testTheFallbackMessagesAreTheWebsWords() {
        XCTAssertEqual(DocumentLink.undoReset, "Undo history reset: the editor had to restart, and your code is safe.")
        XCTAssertEqual(
            DocumentLink.shortcutsOff, "Editor shortcuts are off: the editor couldn't restart. Typing and undo still work.")
        XCTAssertEqual(
            DocumentLink.overCap, "Too much text: the editor holds up to 1 MB of code, so that change was taken back.")
    }

    // MARK: Cap

    func testATextOverTheCapIsNeverLoaded() {
        make(String(repeating: "é", count: 600_000))
        runner.events?.ready()
        XCTAssertTrue(runner.sent.isEmpty)
        XCTAssertFalse(link.active)
    }

    func testAnAnswerThatTakesTextOutOfAnOverCapWidgetSaysSo() {
        settle("ab")
        view.text = String(repeating: "é", count: 600_000)
        view.selection = NSRange(location: 0, length: 0)
        link.changed()
        runner.answer(runner.last.ticket, rev: 2, "ab")
        XCTAssertEqual(link.status, DocumentLink.overCap)
        XCTAssertEqual(view.text, "ab")
    }

    // MARK: Reopen

    func testReplacingTheWholeTextLoadsItAgain() {
        settle("ab")
        view.text = "new"
        link.loaded()
        XCTAssertFalse(link.active)
        XCTAssertEqual(runner.last.event, .loaded("new"))
    }

    func testAWidgetThatArrivesAfterTheProgramIsReadyIsLoaded() {
        runner = FakeRunner()
        link = DocumentLink(runner: runner, now: { 0 }, after: { _, _ in })
        link.start()
        runner.events?.ready()
        XCTAssertTrue(runner.sent.isEmpty)
        link.attach(FakeView("hi"))
        XCTAssertEqual(runner.last.event, .loaded("hi"))
    }
}

@MainActor
final class DocumentCommandsTests: XCTestCase {
    private func settled(_ binds: [RawBind]) -> (DocumentLink, FakeRunner, FakeView) {
        let runner = FakeRunner()
        let view = FakeView("ab")
        let link = DocumentLink(runner: runner, now: { 0 }, after: { _, _ in })
        link.attach(view)
        link.start()
        runner.events?.ready()
        runner.answer(runner.last.ticket, rev: 1, "ab", binds: binds)
        return (link, runner, view)
    }

    func testTheCommandsAreTheChordsTheProgramBindsWithTheirLabels() {
        let (link, _, _) = settled([
            RawBind(chord: "Mod-/", label: "Toggle comment"), RawBind(chord: "Enter", label: "New line"),
            RawBind(chord: "Mod-z", label: "Undo"),
        ])
        XCTAssertEqual(link.commands.map(\.label), ["Toggle comment", "New line", "Undo"])
        XCTAssertEqual(link.commands.map(\.isSystem), [false, false, true])
    }

    func testAChordTheHostWillNotInterceptIsNotACommand() {
        let (link, _, _) = settled([
            RawBind(chord: "a", label: "Typing"), RawBind(chord: "Mod-Escape", label: "Unknown key"),
            RawBind(chord: "Alt-Up", label: "Move line up"),
        ])
        XCTAssertEqual(link.commands.map(\.chord), ["Alt-Up"])
    }

    func testPressingACommandSendsItsChordAndSpeaksItsLabel() {
        let (link, runner, view) = settled([RawBind(chord: "Mod-/", label: "Toggle comment")])
        XCTAssertTrue(link.pressed("Mod-/"))
        XCTAssertEqual(runner.last.event, .pressed(base: 1, chord: "Mod-/", time: 0))
        runner.answer(runner.last.ticket, rev: 2, "ab", binds: [RawBind(chord: "Mod-/", label: "Toggle comment")])
        XCTAssertEqual(view.announced, ["Toggle comment"])
    }

    func testTheCommandsGoWhenTheProgramDies() {
        let (link, runner, _) = settled([RawBind(chord: "Mod-/", label: "Toggle comment")])
        runner.events?.failed()
        XCTAssertTrue(link.commands.isEmpty)
        XCTAssertFalse(link.pressed("Mod-/"))
    }

    func testARowOfTheProblemsPanelMovesTheCaret() {
        let (link, _, view) = settled([])
        link.reveal(NSRange(location: 1, length: 1))
        XCTAssertEqual(view.revealed, [NSRange(location: 1, length: 1)])
    }
}
