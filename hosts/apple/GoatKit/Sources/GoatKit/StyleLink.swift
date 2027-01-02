import Foundation
import os

/// A stretch of the widget's text, in UTF-16 units, painted in one style role.
struct StyledRange: Equatable {
    var range: NSRange
    var role: StyleRole
}

enum StyledRanges {
    /// The highlighter's spans over `text` as ranges of UTF-16 units. The program is goat
    /// code and its words are not trusted: a kind that is not a style role never becomes a
    /// colour, and a span that is malformed, out of range, out of order or that cuts a
    /// character in two is dropped.
    static func accept(_ spans: [RawSpan], in text: String) -> [StyledRange] {
        let length = text.utf8.count
        var cursor = ByteCursor(text)
        var end = 0
        var accepted: [StyledRange] = []
        for span in spans {
            guard let role = StyleRole(rawValue: span.kind), span.from >= end, span.to > span.from,
                span.to <= length
            else { continue }
            end = span.to
            guard let start = cursor.units(atByte: span.from), let stop = cursor.units(atByte: span.to)
            else { continue }
            accepted.append(StyledRange(range: NSRange(location: start, length: stop - start), role: role))
        }
        return accepted
    }
}

/// A forward walk over a text's scalars that turns UTF-8 byte offsets into UTF-16 units.
private struct ByteCursor {
    private var scalars: String.UnicodeScalarView.Iterator
    private var byte = 0
    private var unit = 0

    init(_ text: String) { scalars = text.unicodeScalars.makeIterator() }

    /// The units before byte `target`, or nil when it lies inside a character or behind the
    /// cursor.
    mutating func units(atByte target: Int) -> Int? {
        guard target >= byte else { return nil }
        while byte < target, let scalar = scalars.next() {
            byte += scalar.utf8.count
            unit += scalar.utf16.count
        }
        return byte == target ? unit : nil
    }
}

struct StyleRunnerEvents {
    var ready: () -> Void
    var theme: ([RawSwatch]) -> Void
    var themeFailed: (String) -> Void
    var spans: (_ ticket: UInt64, _ spans: [RawSpan]) -> Void
    var completions: (_ ticket: UInt64, _ found: RawCompletions) -> Void
    var failed: () -> Void
}

/// Runs the theme program once and the highlighter on each text: each text goes in with a
/// ticket, and the spans that answer carry the ticket of the text they answer.
@MainActor
protocol StyleRunner: AnyObject {
    func start(_ events: StyleRunnerEvents)
    func stop()
    func edited(_ text: String, ticket: UInt64)
    func complete(_ text: String, cursor: Int, ticket: UInt64)
}

/// The editor's colours and syntax spans. They are rendering attributes of the text view and
/// never part of its text, so showing them registers nothing with an undo manager.
@MainActor
final class StyleLink: ObservableObject, Completer {
    @Published private(set) var theme = Theme.standard
    /// The styled ranges of `styledText`; empty until the highlighter has answered, and for
    /// good if it dies.
    @Published private(set) var ranges: [StyledRange] = []
    /// A theme the editor refused or part of one it ignored, in the theme's own words.
    @Published private(set) var status: String?

    /// The text `ranges` describe.
    private(set) var styledText = ""

    private let runner: StyleRunner
    private let log = Logger(subsystem: "com.thejefflarson.goat", category: "style")
    private var started = false
    private var ready = false
    private var sent: UInt64 = 0
    private var requested: String?
    private var waiting: String?
    private var waitingQuestion: (text: String, cursor: Int, ticket: UInt64)?
    var onCompletions: ((UInt64, RawCompletions) -> Void)?

    var canComplete: Bool { ready }

    func complete(_ text: String, cursor: Int, ticket: UInt64) {
        guard ready else {
            waitingQuestion = (text, cursor, ticket)
            return
        }
        runner.complete(text, cursor: cursor, ticket: ticket)
    }

    init(runner: StyleRunner) { self.runner = runner }

    func start() {
        guard !started else { return }
        started = true
        runner.start(
            StyleRunnerEvents(
                ready: { [weak self] in self?.becameReady() },
                theme: { [weak self] swatches in self?.themed(swatches) },
                themeFailed: { [weak self] message in
                    self?.log.error("the theme program stopped: \(message, privacy: .public)")
                },
                spans: { [weak self] ticket, spans in self?.answered(ticket, spans) },
                completions: { [weak self] ticket, found in self?.onCompletions?(ticket, found) },
                failed: { [weak self] in self?.failed() }))
    }

    func stop() {
        started = false
        ready = false
        waitingQuestion = nil
        runner.stop()
    }

    /// Asks for the spans of `text`. Asking again for the text last asked for does nothing.
    func request(_ text: String) {
        guard text != requested else { return }
        requested = text
        guard ready else {
            waiting = text
            return
        }
        send(text)
    }

    private func send(_ text: String) {
        sent += 1
        runner.edited(text, ticket: sent)
    }

    private func becameReady() {
        ready = true
        if let text = waiting ?? requested {
            waiting = nil
            send(text)
        }
        if let question = waitingQuestion {
            waitingQuestion = nil
            runner.complete(question.text, cursor: question.cursor, ticket: question.ticket)
        }
    }

    private func themed(_ swatches: [RawSwatch]) {
        switch Theme.accept(swatches) {
        case .accepted(let accepted, let notes):
            theme = accepted
            status = notes.isEmpty ? nil : notes.joined(separator: "\n")
        case .rejected(let message):
            status = message
        }
    }

    /// Only the answer to the newest text is shown; an older one's offsets would land in the
    /// wrong place.
    private func answered(_ ticket: UInt64, _ spans: [RawSpan]) {
        guard ticket == sent, let text = requested else { return }
        styledText = text
        ranges = StyledRanges.accept(spans, in: text)
    }

    /// The highlighter died: the text shows unstyled, as the widget's own.
    private func failed() {
        ready = false
        waitingQuestion = nil
        ranges = []
        styledText = ""
        runner.stop()
    }
}
