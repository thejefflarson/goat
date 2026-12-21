import Foundation

/// Where a change to the widget's text came from, as the document program names it.
enum ChangeGroup: String {
    case type, paste, drop, ime, format, complete
}

/// What the link tells the document program (editor/document.goat, ADR 0047).
/// Positions are 0-based UTF-8 byte offsets, and `base` is the revision of the last
/// `Doc` the widget showed.
enum DocumentEvent: Equatable {
    case loaded(String)
    case changed(base: Int, from: Int, to: Int, text: String, group: ChangeGroup, time: Int)
    case selected(base: Int, anchor: Int, head: Int)
    case pressed(base: Int, chord: String, time: Int)
}

/// What a runner reports back, each on the main actor.
struct DocumentRunnerEvents {
    var ready: () -> Void
    var doc: (_ ticket: UInt64, _ doc: RawDoc, _ binds: [RawBind]) -> Void
    var failed: () -> Void
}

/// Runs the document program: events go in with tickets, and each is answered by a
/// `Doc` carrying the ticket of the event it answers.
@MainActor
protocol DocumentRunner: AnyObject {
    func start(_ events: DocumentRunnerEvents)
    func stop()
    func send(_ event: DocumentEvent, ticket: UInt64)
}

/// What the link needs of the text widget. Positions are UTF-16 code units, as in
/// `NSRange`.
@MainActor
protocol DocumentView: AnyObject {
    /// An input method has marked text: nothing is sent or applied until it ends.
    var isComposing: Bool { get }
    /// What the system asks for undo and redo.
    var undoManager: UndoManager? { get }
    func currentText() -> String
    func currentSelection() -> NSRange
    /// Replaces `range` with `insert` and sets the selection, reporting nothing back.
    func apply(range: NSRange, with insert: String, selecting: NSRange)
    /// A command's label, spoken politely.
    func announce(_ label: String)
    /// Puts the caret on `range` and brings it into view.
    func reveal(_ range: NSRange)
}

/// The text widget's link to the document program. The program owns the editor's
/// text: the widget types natively and this reports every change to it, and shows
/// the program's answer only when it answers the last event sent. When the program
/// dies the widget keeps its own text and its own undo, and the link starts a fresh
/// program from the widget's text, so no character is lost.
@MainActor
final class DocumentLink: ObservableObject {
    /// A document the program owns holds at most this many UTF-8 bytes.
    static let capBytes = 1_048_576
    static let maxFailures = 3
    static let failureWindowMs = 60_000

    static let undoReset = "Undo history reset: the editor had to restart, and your code is safe."
    static let shortcutsOff = "Editor shortcuts are off: the editor couldn't restart. Typing and undo still work."
    static let overCap = "Too much text: the editor holds up to 1 MB of code, so that change was taken back."

    private static let maxBinds = 1000
    private static let maxLabel = 200

    /// The last message for the problems panel, if the editor fell back.
    @Published private(set) var status: String?
    @Published private(set) var canUndo = false
    @Published private(set) var canRedo = false
    /// The chords the program binds, each with its label, in the order it drew them.
    @Published private(set) var commands: [EditorCommand] = []

    weak var view: DocumentView?

    /// Undoes and redoes through the view's `undoManager`, as the Edit menu and shake do.
    /// The UI tests, which cannot shake a device, press the buttons that call these.
    func undoLikeTheSystem() { view?.undoManager?.undo() }
    func redoLikeTheSystem() { view?.undoManager?.redo() }

    /// Whether the app was launched for a UI test, which shows goat's history and these buttons.
    static var forUITests: Bool { ProcessInfo.processInfo.arguments.contains("-goat-ui-smoke") }

    /// What goat's history can do, for the UI tests to read: shown only when the app
    /// launches with `-goat-ui-smoke`. `off` means goat is not answering.
    var history: String? {
        guard Self.forUITests else { return nil }
        guard active else { return "off" }
        let steps = [canUndo ? "undo" : nil, canRedo ? "redo" : nil].compactMap { $0 }
        return steps.isEmpty ? "none" : steps.joined(separator: " ")
    }

    private let runner: DocumentRunner
    private let now: () -> Int
    private let after: (Int, @escaping @MainActor () -> Void) -> Void

    private var started = false
    private var alive = false
    private var stopped = false
    private var gaveUp = false
    private var settled = false
    private var composed = false
    private var sent: UInt64 = 0
    private var loadTicket: UInt64?
    private var base = 0
    private var known: [UInt16] = []
    /// The byte offset of `known`'s unit `markUnits`, which no edit has moved: the start
    /// of the last change, from which the next keystroke near it counts only a few characters.
    private var markUnits = 0
    private var markBytes = 0
    private var shown: Caret?
    private var binds: [String: String] = [:]
    private var labels: [UInt64: String] = [:]
    private var failures: [Int] = []

    /// The selection as the widget has it: `lo <= hi`, in UTF-16 units. The program's
    /// anchor and head collapse to this, since `NSRange` has no direction.
    struct Caret: Equatable {
        var lo: Int
        var hi: Int
        init(lo: Int, hi: Int) { (self.lo, self.hi) = (min(lo, hi), max(lo, hi)) }
        init(_ range: NSRange) { self.init(lo: range.location, hi: NSMaxRange(range)) }
        var range: NSRange { NSRange(location: lo, length: hi - lo) }
    }

    init(
        runner: DocumentRunner,
        now: @escaping () -> Int = { Int(ProcessInfo.processInfo.systemUptime * 1000) },
        after: @escaping (Int, @escaping @MainActor () -> Void) -> Void = { ms, run in
            Task { @MainActor in
                try? await Task.sleep(for: .milliseconds(ms))
                run()
            }
        }
    ) {
        self.runner = runner
        self.now = now
        self.after = after
    }

    /// Whether the program is answering: the widget's own behaviour stands in when it is not.
    var active: Bool { alive && settled }

    func start() {
        guard !started else { return }
        started = true
        launch()
    }

    /// The widget this link keeps in step. A widget that arrives after the program is
    /// ready is loaded then.
    func attach(_ view: DocumentView) {
        self.view = view
        loaded()
    }

    func stop() {
        stopped = true
        alive = false
        settled = false
        runner.stop()
    }

    /// The widget's text was replaced wholesale, as when a file is reopened.
    func loaded() {
        if alive { load() }
    }

    /// The widget's text changed. Nothing is sent while an input method is composing.
    func changed(_ group: ChangeGroup = .type) {
        guard active, let view else { return }
        if view.isComposing {
            composed = true
            return
        }
        let group = composed ? ChangeGroup.ime : group
        composed = false
        let text = Array(view.currentText().utf16)
        if text == known { return }
        let edit = DocumentOffsets.whole(DocumentOffsets.editBetween(known, text), in: known)
        let from = bytes(at: edit.from)
        let to = from + DocumentOffsets.utf8Length(known, end: edit.to, start: edit.from)
        markUnits = edit.from
        markBytes = from
        known = text
        let inserted = String(decoding: text[edit.from..<edit.from + edit.length], as: UTF16.self)
        send(.changed(base: base, from: from, to: to, text: inserted, group: group, time: now()))
    }

    /// The selection moved. A selection the program already has is not sent again.
    func selected() {
        guard active, let view else { return }
        if view.isComposing {
            composed = true
            return
        }
        if composed {
            composed = false
            if Array(view.currentText().utf16) != known { return changed(.ime) }
            return sendSelection(Caret(view.currentSelection()))
        }
        // UIKit reports a typed character's caret before the text change, and the change
        // reports the caret after it.
        guard Array(view.currentText().utf16) == known else { return }
        let caret = Caret(view.currentSelection())
        if caret != shown { sendSelection(caret) }
    }

    /// Moves the caret to `range`, as a row of the problems panel asks.
    func reveal(_ range: NSRange) { view?.reveal(range) }

    /// Sends `chord` to the program and returns true if the program binds it, so the
    /// caller should cancel the key's own effect.
    @discardableResult
    func pressed(_ chord: String) -> Bool {
        guard active, view?.isComposing == false, let label = binds[chord] else { return false }
        labels[send(.pressed(base: base, chord: chord, time: now()))] = label
        return true
    }

    // MARK: Program

    private func launch() {
        guard !stopped, !gaveUp else { return }
        runner.start(
            DocumentRunnerEvents(
                ready: { [weak self] in self?.ready() },
                doc: { [weak self] ticket, doc, binds in self?.answer(ticket, doc, binds) },
                failed: { [weak self] in self?.failed() }))
    }

    private func ready() {
        if gaveUp || stopped { return runner.stop() }
        alive = true
        load()
    }

    /// Hands the program the widget's text. A text over the cap would be refused and then
    /// replaced by the program's older one, so it stays the widget's own.
    private func load() {
        guard let view else { return }
        let text = Array(view.currentText().utf16)
        settled = false
        markUnits = 0
        markBytes = 0
        if isOverCap(text) {
            sent += 1
            loadTicket = nil
            return
        }
        known = text
        loadTicket = send(.loaded(String(decoding: text, as: UTF16.self)))
    }

    private func isOverCap(_ text: [UInt16]) -> Bool {
        text.count * 3 > Self.capBytes && DocumentOffsets.utf8Length(text) > Self.capBytes
    }

    @discardableResult
    private func send(_ event: DocumentEvent) -> UInt64 {
        sent += 1
        runner.send(event, ticket: sent)
        return sent
    }

    private func sendSelection(_ caret: Caret) {
        shown = caret
        send(.selected(base: base, anchor: bytes(at: caret.lo), head: bytes(at: caret.hi)))
    }

    private func bytes(at units: Int) -> Int {
        let start = markUnits <= units ? markUnits : 0
        return (start == 0 ? 0 : markBytes) + DocumentOffsets.utf8Length(known, end: units, start: start)
    }

    private func caret(of doc: RawDoc, in text: [UInt16]) -> Caret {
        Caret(
            lo: DocumentOffsets.unitsAt(text, bytes: doc.anchor), hi: DocumentOffsets.unitsAt(text, bytes: doc.head))
    }

    // MARK: Answers

    private static func accept(_ doc: RawDoc) -> Bool {
        doc.rev >= 0 && doc.anchor >= 0 && doc.head >= 0
    }

    /// The chords the program binds, each with its label: the program's words, so a chord
    /// or label that is not short text is dropped.
    private static func accept(_ binds: [RawBind]) -> [String: String] {
        var accepted: [String: String] = [:]
        for bind in binds.prefix(maxBinds) where !bind.chord.isEmpty && bind.label.utf16.count <= maxLabel {
            accepted[bind.chord] = bind.label
        }
        return accepted
    }

    /// The commands the menu and the shortcut list show: the accepted binds, a chord this host
    /// cannot map to a key left out. Published only when they change.
    private func bind(_ raw: [RawBind]) {
        var seen: Set<String> = []
        let next = raw.prefix(Self.maxBinds).compactMap { bind -> EditorCommand? in
            guard binds[bind.chord] == bind.label, seen.insert(bind.chord).inserted,
                let key = ChordKey(bind.chord), key.isInterceptable
            else { return nil }
            return EditorCommand(chord: bind.chord, label: bind.label, key: key)
        }
        if next != commands { commands = next }
    }

    private func answer(_ ticket: UInt64, _ raw: RawDoc, _ rawBinds: [RawBind]) {
        guard Self.accept(raw) else { return failed() }
        binds = Self.accept(rawBinds)
        bind(rawBinds)
        if let label = labels.removeValue(forKey: ticket) { view?.announce(label) }
        if ticket == loadTicket { return settle(ticket, raw) }
        guard settled, ticket == sent, view?.isComposing == false else { return }
        show(raw)
    }

    /// The program has the text it was loaded with. What the widget gained meanwhile, and
    /// where its caret is, go to the program; the widget's caret is not moved to goat's.
    private func settle(_ ticket: UInt64, _ doc: RawDoc) {
        settled = true
        base = doc.rev
        canUndo = doc.canUndo
        canRedo = doc.canRedo
        shown = caret(of: doc, in: Array(doc.text.utf16))
        guard ticket == sent, view?.isComposing == false else { return }
        changed()
        selected()
    }

    /// Makes the widget show `doc`, replacing only the stretch between the text they share
    /// at each end. The program learns where the caret is from `Selected`, so a Doc made
    /// before it heard of a caret the widget has since moved never takes the caret back.
    private func show(_ doc: RawDoc) {
        guard let view else { return }
        canUndo = doc.canUndo
        canRedo = doc.canRedo
        let current = Array(view.currentText().utf16)
        let selection = Caret(view.currentSelection())
        let moved = shown.map { $0 != selection } ?? false
        let target = Array(doc.text.utf16)
        if current != target {
            let edit = DocumentOffsets.whole(DocumentOffsets.editBetween(current, target), in: current)
            if isOverCap(current) { status = Self.overCap }
            known = target
            if markUnits > edit.from { markUnits = 0; markBytes = 0 }
            base = doc.rev
            let caret = caret(of: doc, in: target)
            shown = caret
            let inserted = String(decoding: target[edit.from..<edit.from + edit.length], as: UTF16.self)
            return view.apply(
                range: NSRange(location: edit.from, length: edit.to - edit.from), with: inserted, selecting: caret.range)
        }
        base = doc.rev
        if moved { return selected() }
        let want = Caret(lo: doc.anchor, hi: doc.head)
        if bytes(at: selection.lo) == want.lo, bytes(at: selection.hi) == want.hi { return }
        let caret = caret(of: doc, in: target)
        shown = caret
        view.apply(range: NSRange(location: selection.lo, length: 0), with: "", selecting: caret.range)
    }

    // MARK: Failure

    /// The program died: the widget carries on alone, and the program starts over from the
    /// widget's text unless it keeps dying.
    private func failed() {
        if stopped { return }
        alive = false
        settled = false
        labels.removeAll()
        binds = [:]
        commands = []
        runner.stop()
        let at = now()
        failures = failures.filter { at - $0 < Self.failureWindowMs } + [at]
        if failures.count >= Self.maxFailures { return giveUp() }
        status = Self.undoReset
        after(0) { [weak self] in self?.launch() }
    }

    private func giveUp() {
        gaveUp = true
        alive = false
        settled = false
        status = Self.shortcutsOff
    }
}
