import XCTest

@testable import GoatKit

@MainActor
final class FakeStyleRunner: StyleRunner {
    var events: StyleRunnerEvents?
    var sent: [(text: String, ticket: UInt64)] = []
    var stops = 0

    func start(_ events: StyleRunnerEvents) { self.events = events }
    var completions: [(text: String, cursor: Int, ticket: UInt64)] = []
    func complete(_ text: String, cursor: Int, ticket: UInt64) { completions.append((text, cursor, ticket)) }
    func stop() { stops += 1 }
    func edited(_ text: String, ticket: UInt64) { sent.append((text, ticket)) }
}

final class StyleMessageTests: XCTestCase {
    func testTheMessagesTheEngineSendsDecode() {
        XCTAssertEqual(StyleMessage.decode(#"{"type":"ready"}"#), .ready)
        XCTAssertEqual(
            StyleMessage.decode(#"{"type":"spans","ticket":7,"spans":[{"from":0,"to":2,"kind":"keyword"}]}"#),
            .spans(ticket: 7, spans: [RawSpan(from: 0, to: 2, kind: "keyword")]))
        XCTAssertEqual(
            StyleMessage.decode(##"{"type":"theme","swatches":[{"role":"tag","light":"red","dark":"#fff"}]}"##),
            .theme([RawSwatch(role: "tag", light: "red", dark: "#fff")]))
        XCTAssertEqual(StyleMessage.decode(#"{"type":"theme_failed","message":"no"}"#), .themeFailed("no"))
        XCTAssertEqual(StyleMessage.decode(#"{"type":"failed","message":"x"}"#), .failed("x"))
    }

    func testAnythingElseDecodesToNothing() {
        XCTAssertNil(StyleMessage.decode(#"{"type":"mystery"}"#))
        XCTAssertNil(StyleMessage.decode(#"{"type":"spans","ticket":"7","spans":[]}"#))
        XCTAssertNil(StyleMessage.decode("not json"))
        XCTAssertNil(StyleMessage.decode(String(repeating: " ", count: StyleMessage.maxBodyBytes + 1)))
    }
}

final class StyledRangesTests: XCTestCase {
    private func span(_ from: Int, _ to: Int, _ kind: String = "keyword") -> RawSpan {
        RawSpan(from: from, to: to, kind: kind)
    }

    func testByteOffsetsBecomeUTF16Units() {
        // "é" is 2 bytes and 1 unit; "😀" is 4 bytes and 2 units.
        let text = "é😀x = 1"
        let ranges = StyledRanges.accept([span(0, 6, "string"), span(10, 11, "number")], in: text)
        XCTAssertEqual(
            ranges,
            [
                StyledRange(range: NSRange(location: 0, length: 3), role: .string),
                StyledRange(range: NSRange(location: 7, length: 1), role: .number),
            ])
    }

    func testASpanTheProgramGotWrongIsDropped() {
        let text = "héllo world"
        let spans = [
            span(0, 1, "bogus"),  // not a style role
            span(0, 1, "operator"),  // a role the theme has no colour for
            span(5, 3),  // empty or backwards
            span(0, 99),  // past the text
            span(1, 2),  // inside the two bytes of é
            span(7, 12),  // keyword over "world"
            span(8, 9),  // overlaps the one before
            span(-1, 2),  // before the text
        ]
        XCTAssertEqual(
            StyledRanges.accept(spans, in: text),
            [StyledRange(range: NSRange(location: 6, length: 5), role: .keyword)])
    }
}

@MainActor
final class StyleLinkTests: XCTestCase {
    private var runner = FakeStyleRunner()
    private var link: StyleLink!

    override func setUp() async throws {
        runner = FakeStyleRunner()
        link = StyleLink(runner: runner)
        link.start()
    }

    func testATextAskedForBeforeTheEngineIsReadyIsSentWhenItIs() {
        link.request("one")
        link.request("one two")
        XCTAssertTrue(runner.sent.isEmpty)
        runner.events?.ready()
        XCTAssertEqual(runner.sent.map(\.text), ["one two"])
    }

    func testAskingAgainForTheSameTextSendsNothing() {
        runner.events?.ready()
        link.request("if")
        link.request("if")
        XCTAssertEqual(runner.sent.count, 1)
    }

    func testOnlyTheAnswerToTheNewestTextIsShown() {
        runner.events?.ready()
        link.request("if")
        let first = runner.sent[0].ticket
        link.request("if 1")
        let second = runner.sent[1].ticket
        runner.events?.spans(first, [RawSpan(from: 0, to: 2, kind: "keyword")])
        XCTAssertTrue(link.ranges.isEmpty, "an older text's offsets would land in the wrong place")
        runner.events?.spans(second, [RawSpan(from: 0, to: 2, kind: "keyword"), RawSpan(from: 3, to: 4, kind: "number")])
        XCTAssertEqual(link.styledText, "if 1")
        XCTAssertEqual(link.ranges.map(\.role), [.keyword, .number])
    }

    func testTheEngineDyingLeavesTheTextUnstyled() {
        runner.events?.ready()
        link.request("if")
        runner.events?.spans(runner.sent[0].ticket, [RawSpan(from: 0, to: 2, kind: "keyword")])
        runner.events?.failed()
        XCTAssertTrue(link.ranges.isEmpty)
        XCTAssertEqual(runner.stops, 1)
    }

    func testAThemeTheEditorCanReadIsUsed() {
        runner.events?.theme([RawSwatch(role: "keyword", light: "#000000", dark: "#ffffff")])
        XCTAssertEqual(link.theme[.light, .keyword], RGB(hex: 0x000000))
        XCTAssertEqual(link.theme[.dark, .keyword], RGB(hex: 0xffffff))
        XCTAssertEqual(link.theme[.light, .string], Theme.standard[.light, .string], "other roles keep their colours")
        XCTAssertNil(link.status)
    }

    func testAHardToReadThemeIsRefusedAndSaysWhich() {
        runner.events?.theme([RawSwatch(role: "comment", light: "#f0f0f0", dark: "#101010")])
        XCTAssertEqual(link.theme, Theme.standard)
        let status = link.status ?? ""
        XCTAssertTrue(status.contains("light comment"), status)
        XCTAssertTrue(status.contains("dark comment"), status)
        XCTAssertTrue(status.contains("Your last theme is still in use."), status)
    }
}

final class ThemeTests: XCTestCase {
    func testTheStandardThemeIsReadableOnEverySurface() {
        for scheme in Scheme.allCases {
            for role in StyleRole.allCases {
                for (surface, background) in Theme.surfaces[scheme]! {
                    XCTAssertGreaterThanOrEqual(
                        Theme.standard[scheme, role].contrast(with: background), Theme.minimumContrast,
                        "\(scheme) \(role) on \(surface)")
                }
            }
        }
    }

    func testTheProgramsOwnThemeIsAccepted() {
        let swatches = [
            ("keyword", "#4a2fb8", "#b4a3ff"), ("literal", "#095a80", "#7dd3fc"), ("number", "#095a80", "#7dd3fc"),
            ("string", "#14602b", "#7ee787"), ("comment", "#505058", "#b8b8c4"), ("tag", "#80400a", "#ffb870"),
        ].map { RawSwatch(role: $0.0, light: $0.1, dark: $0.2) }
        XCTAssertEqual(Theme.accept(swatches), .accepted(Theme.standard, notes: []))
    }

    func testAColourTheHostCannotReadIsIgnoredWithANote() {
        let outcome = Theme.accept([RawSwatch(role: "tag", light: "url(x)", dark: "nosuchcolour")])
        guard case .accepted(let theme, let notes) = outcome else { return XCTFail("\(outcome)") }
        XCTAssertEqual(theme, Theme.standard)
        XCTAssertEqual(notes.count, 2)
        XCTAssertTrue(notes[0].contains("light tag"), notes[0])
    }

    func testARoleThatDoesNotExistIsIgnored() {
        XCTAssertEqual(
            Theme.accept([RawSwatch(role: "wallpaper", light: "#000", dark: "#fff")]),
            .accepted(Theme.standard, notes: []))
    }

    func testANamedColourIsReadWhenItIsDarkEnough() {
        guard case .accepted(let theme, _) = Theme.accept([RawSwatch(role: "keyword", light: "purple", dark: "yellow")])
        else { return XCTFail("rejected") }
        XCTAssertEqual(theme[.light, .keyword].red, 128.0 / 255, accuracy: 0.01)
        XCTAssertEqual(theme[.dark, .keyword], RGB(hex: 0xffff00))
    }
}

final class ProblemRotorTests: XCTestCase {
    private let problems = [
        Problem(range: NSRange(location: 4, length: 2), label: "b"),
        Problem(range: NSRange(location: 0, length: 1), label: "a"),
        Problem(range: NSRange(location: 9, length: 3), label: "c"),
    ]

    func testTheRotorWalksTheProblemsInReadingOrder() {
        XCTAssertEqual(problems.rotorStep(from: nil, forward: true)?.label, "a")
        XCTAssertEqual(problems.rotorStep(from: nil, forward: false)?.label, "c")
        XCTAssertEqual(problems.rotorStep(from: NSRange(location: 0, length: 1), forward: true)?.label, "b")
        XCTAssertEqual(problems.rotorStep(from: NSRange(location: 4, length: 2), forward: true)?.label, "c")
        XCTAssertEqual(problems.rotorStep(from: NSRange(location: 4, length: 2), forward: false)?.label, "a")
        XCTAssertNil(problems.rotorStep(from: NSRange(location: 9, length: 3), forward: true))
        XCTAssertNil(problems.rotorStep(from: NSRange(location: 0, length: 1), forward: false))
        XCTAssertNil([Problem]().rotorStep(from: nil, forward: true))
    }

    func testProblemsAreLabelledAndPlacedInTheText() {
        let text = "a = 1\nb = oops\n"
        let diagnostics = [
            Diagnostic(line: 2, column: 5, length: 4, message: "unknown name"),
            Diagnostic(line: 0, column: 0, length: 0, message: "no place"),
            Diagnostic(line: 1, column: 1, length: 1, message: "first"),
        ]
        let problems = [Problem](diagnostics, in: text)
        XCTAssertEqual(problems.map(\.label), ["1:1: first", "2:5: unknown name"])
        XCTAssertEqual(problems.map(\.range), [NSRange(location: 0, length: 1), NSRange(location: 10, length: 4)])
    }
}

final class ChordKeyTests: XCTestCase {
    func testChordsOfTheDocumentProgramParse() {
        XCTAssertEqual(ChordKey("Enter")?.key, .enter)
        XCTAssertEqual(ChordKey("Alt-Shift-Up")?.key, .up)
        let toggle = ChordKey("Mod-/")
        XCTAssertEqual(toggle?.key, .character("/"))
        XCTAssertEqual(toggle?.command, true)
        let redo = ChordKey("Mod-Shift-z")
        XCTAssertEqual([redo?.command, redo?.shift, redo?.option, redo?.control], [true, true, false, false])
    }

    func testAChordThisHostCannotMapIsNil() {
        XCTAssertNil(ChordKey(""))
        XCTAssertNil(ChordKey("Mod-"))
        XCTAssertNil(ChordKey("Hyper-z"))
        XCTAssertNil(ChordKey("Mod-Escape"))
    }

    func testOnlyEnterAndModOrAltChordsAreIntercepted() {
        XCTAssertTrue(ChordKey("Enter")?.isInterceptable == true)
        XCTAssertTrue(ChordKey("Mod-l")?.isInterceptable == true)
        XCTAssertTrue(ChordKey("Alt-Up")?.isInterceptable == true)
        XCTAssertFalse(ChordKey("Shift-Up")?.isInterceptable == true)
        XCTAssertFalse(ChordKey("a")?.isInterceptable == true)
    }
}
