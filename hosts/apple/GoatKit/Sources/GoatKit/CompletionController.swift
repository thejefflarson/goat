import Foundation

/// Answers what can be typed at a caret, off the main thread.
@MainActor
protocol Completer: AnyObject {
    var canComplete: Bool { get }
    var onCompletions: ((_ ticket: UInt64, _ found: RawCompletions) -> Void)? { get set }
    /// `cursor` counts UTF-8 bytes. Asked while `canComplete` is false, the newest question
    /// is answered once it is true.
    func complete(_ text: String, cursor: Int, ticket: UInt64)
}

/// What completion needs of the text widget beyond what goat's document does.
@MainActor
protocol CompletionView: DocumentView {
    /// Draws `popup`, or removes it when it is closed.
    func showCompletions(_ popup: CompletionPopup)
    /// Replaces `range` with `label` as one edit the widget reports as a completion, and
    /// leaves the caret after it.
    func replaceByCompletion(_ range: NSRange, with label: String)
}

/// Runs the popup over one text view: when it asks, what it does with the answer, and
/// what a key or a chosen row does. Answers come later than the question, so one for a
/// text or a caret that has moved on is dropped.
@MainActor
final class CompletionController {
    private(set) var popup = CompletionPopup()
    private let completer: Completer
    private weak var view: CompletionView?

    private struct Question {
        var ticket: UInt64
        var text: [UInt16]
        var caret: Int
        var explicit: Bool
    }

    private var asked: Question?
    /// The text as last heard of: a caret report over any other is from the middle of an edit.
    private var seen: [UInt16] = []
    /// The text the list on screen was made for.
    private var listed: [UInt16] = []

    init(completer: Completer, view: CompletionView) {
        self.completer = completer
        self.view = view
        seen = Array(view.currentText().utf16)
        completer.onCompletions = { [weak self] ticket, found in self?.answered(ticket, found) }
    }

    /// The widget's text changed; `typed` says by typing, which alone opens the popup.
    func textChanged(typed: Bool) {
        guard let view else { return }
        seen = Array(view.currentText().utf16)
        let selection = view.currentSelection()
        guard !view.isComposing, selection.length == 0 else { return close() }
        guard typed || popup.phase != .closed || asked != nil else { return }
        // The list on screen stays while its successor is asked for.
        popup.caret = selection.location
        ask(explicit: false, caret: selection.location)
    }

    /// Ctrl-Space or Alt-backquote.
    func request() {
        guard let view, !view.isComposing else { return }
        let selection = view.currentSelection()
        guard selection.length == 0 else { return }
        seen = Array(view.currentText().utf16)
        ask(explicit: true, caret: selection.location)
    }

    func selectionChanged() {
        // With nothing shown or asked for, a caret move costs no copy of the text.
        guard popup.phase != .closed || asked != nil else { return }
        guard let view, Array(view.currentText().utf16) == seen else { return }
        let selection = view.currentSelection()
        if let asked, selection != NSRange(location: asked.caret, length: 0) { cancel() }
        show(popup.caretMoved(to: selection.location, collapsed: selection.length == 0))
    }

    /// The widget's text was written by something other than the keyboard, as an undo is.
    func textReplaced() {
        guard let view else { return }
        let text = Array(view.currentText().utf16)
        guard text == seen else {
            seen = text
            return close()
        }
        selectionChanged()
    }

    func close() {
        cancel()
        show(popup.shut())
    }

    /// True if the key was the popup's, so the editor must not also act on it.
    @discardableResult
    func press(_ key: PopupKey) -> Bool {
        guard let view, !view.isComposing else { return false }
        if key == .enter, !isCurrent(view) { return false }
        let pressed = popup.press(key)
        guard pressed.handled else { return false }
        if pressed.accept {
            accept()
        } else {
            if key == .escape { cancel() }
            show(pressed.popup)
        }
        return true
    }

    /// Uses the active suggestion, or the one in `row`.
    func accept(row: Int? = nil) {
        guard let view, !view.isComposing, isCurrent(view) else { return }
        if let row, popup.options.indices.contains(row) { popup.active = row }
        guard let replacement = popup.accepted else { return }
        cancel()
        show(popup.afterAccept(replacement))
        view.replaceByCompletion(replacement.range, with: replacement.insert)
    }

    /// Whether the list still describes the text and caret on screen.
    private func isCurrent(_ view: CompletionView) -> Bool {
        popup.phase != .list
            || (view.currentSelection() == NSRange(location: popup.caret, length: 0)
                && Array(view.currentText().utf16) == listed)
    }

    private func cancel() {
        asked = nil
        popup = popup.asking()
    }

    private func ask(explicit: Bool, caret: Int) {
        popup = popup.asking()
        let question = Question(ticket: popup.ticket, text: seen, caret: caret, explicit: explicit)
        asked = question
        if !completer.canComplete { show(popup.arrive(answer(to: question, ready: false))) }
        completer.complete(
            String(decoding: seen, as: UTF16.self),
            cursor: DocumentOffsets.utf8Length(seen, end: caret), ticket: popup.ticket)
    }

    private func answer(to question: Question, ready: Bool) -> CompletionPopup.Answer {
        CompletionPopup.Answer(
            ticket: question.ticket, text: question.text, caret: question.caret, explicit: question.explicit,
            ready: ready, from: nil)
    }

    private func answered(_ ticket: UInt64, _ found: RawCompletions) {
        guard let question = asked, question.ticket == ticket, popup.ticket == ticket else { return }
        asked = nil
        guard let view, !view.isComposing, Array(view.currentText().utf16) == question.text,
            view.currentSelection() == NSRange(location: question.caret, length: 0)
        else { return }
        var reply = answer(to: question, ready: true)
        let from = found.from.map { DocumentOffsets.unitsAt(question.text, bytes: $0) }
        reply.from = from.flatMap { $0 <= question.caret ? $0 : nil }
        reply.options = found.options.compactMap { option in
            OptionKind(rawValue: option.kind).map {
                CompletionOption(kind: $0, label: option.label, detail: option.detail)
            }
        }
        listed = question.text
        show(popup.arrive(reply))
    }

    private func show(_ next: CompletionPopup) {
        let before = popup
        popup = next
        if let message = CompletionPopup.announcement(from: before, to: next) {
            view?.announce([message, next.spokenActive].compactMap { $0 }.joined(separator: " "))
        } else if before.phase == .list, before.active != next.active, let spoken = next.spokenActive {
            view?.announce(spoken)
        }
        view?.showCompletions(next)
    }
}
