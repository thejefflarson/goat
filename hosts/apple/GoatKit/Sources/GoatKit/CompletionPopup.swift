import Foundation

/// What a suggestion is, as the engine's `completions` message names it.
enum OptionKind: String {
    case variable, function, keyword, tag, field
}

struct CompletionOption: Equatable {
    var kind: OptionKind
    var label: String
    var detail: String
}

/// The keys the popup takes while it is open. Tab is never one of them.
enum PopupKey: CaseIterable {
    case up, down, pageUp, pageDown, enter, escape
}

/// The completion popup's state, as the web editor's `web/popup.ts` has it. Every position
/// is a UTF-16 code unit, the unit of `NSRange`.
struct CompletionPopup: Equatable {
    static let maxRows = 8
    static let starting = "goat is still starting…"
    static let noSuggestions = "No suggestions here"

    enum Phase: Equatable {
        case closed, list, note
    }

    /// The newest request; an answer to any other is stale.
    private(set) var ticket: UInt64 = 0
    private(set) var phase = Phase.closed
    /// Where the word being typed starts.
    private(set) var from = 0
    var caret = 0
    private(set) var options: [CompletionOption] = []
    var active = 0
    /// The start of the word Escape closed the popup on; implicit requests stay quiet there.
    private(set) var dismissedFrom: Int?
    private(set) var note = ""

    struct Answer {
        var ticket: UInt64
        var text: [UInt16]
        var caret: Int
        /// Asked for by key, not by typing.
        var explicit: Bool
        /// False while the engine is still starting.
        var ready: Bool
        /// Nil where nothing completes.
        var from: Int?
        var options: [CompletionOption] = []
    }

    struct Replacement: Equatable {
        var range: NSRange
        var insert: String
    }

    /// A new request, which also makes any answer still on its way stale.
    func asking() -> CompletionPopup {
        var next = self
        next.ticket += 1
        return next
    }

    /// Typing opens the list once a letter is typed, or a `.` or `::`; a request by key
    /// opens it anywhere.
    static func opensOnTyping(_ text: [UInt16], from: Int, caret: Int) -> Bool {
        let dot = UInt16(UInt8(ascii: "."))
        let colon = UInt16(UInt8(ascii: ":"))
        func unit(_ at: Int) -> UInt16? { text.indices.contains(at) ? text[at] : nil }
        let afterDot = unit(from - 1) == dot && unit(from - 2) != dot
        let afterTake = unit(from - 1) == colon && unit(from - 2) == colon
        return from != caret || afterDot || afterTake
    }

    func shut() -> CompletionPopup {
        var next = self
        next.phase = .closed
        next.options = []
        next.active = 0
        next.note = ""
        return next
    }

    private func noted(_ note: String, at caret: Int) -> CompletionPopup {
        var next = shut()
        next.phase = .note
        next.caret = caret
        next.note = note
        return next
    }

    func arrive(_ answer: Answer) -> CompletionPopup {
        guard answer.ticket == ticket else { return self }
        guard answer.ready else { return answer.explicit ? noted(Self.starting, at: answer.caret) : shut() }
        guard let from = answer.from, !answer.options.isEmpty else {
            return answer.explicit ? noted(Self.noSuggestions, at: answer.caret) : shut()
        }
        if !answer.explicit,
            !Self.opensOnTyping(answer.text, from: from, caret: answer.caret) || dismissedFrom == from
        {
            return shut()
        }
        var next = self
        next.active = phase == .list && self.from == from ? min(active, answer.options.count - 1) : 0
        next.phase = .list
        next.from = from
        next.caret = answer.caret
        next.options = answer.options
        if answer.explicit { next.dismissedFrom = nil }
        next.note = ""
        return next
    }

    func dismissed() -> CompletionPopup {
        guard phase != .closed else { return self }
        var next = shut()
        if phase == .list { next.dismissedFrom = from }
        return next
    }

    /// The caret left the word the popup was drawn for, or a selection appeared.
    func caretMoved(to caret: Int, collapsed: Bool) -> CompletionPopup {
        phase == .closed || (collapsed && caret == self.caret) ? self : shut()
    }

    /// What `key` does. A key that is not `handled` is the editor's.
    func press(_ key: PopupKey) -> (popup: CompletionPopup, handled: Bool, accept: Bool) {
        if phase == .closed { return (self, false, false) }
        if key == .escape { return (dismissed(), true, false) }
        if phase == .note { return (self, false, false) }
        let last = options.count - 1
        var next = self
        switch key {
        case .enter: return (self, true, true)
        case .down: next.active = active == last ? 0 : active + 1
        case .up: next.active = active == 0 ? last : active - 1
        case .pageDown: next.active = min(active + Self.maxRows, last)
        case .pageUp: next.active = max(active - Self.maxRows, 0)
        case .escape: break
        }
        return (next, true, false)
    }

    /// Exactly the word typed so far, up to the caret, becomes the chosen label.
    var accepted: Replacement? {
        guard phase == .list, options.indices.contains(active) else { return nil }
        return Replacement(range: NSRange(location: from, length: caret - from), insert: options[active].label)
    }

    func afterAccept(_ replacement: Replacement) -> CompletionPopup {
        var next = shut()
        next.caret = replacement.range.location + replacement.insert.utf16.count
        next.dismissedFrom = replacement.range.location
        return next
    }

    /// What is said when the popup's news changes, in the web editor's words.
    static func announcement(from before: CompletionPopup, to after: CompletionPopup) -> String? {
        if after.phase == .note { return before.phase == .note && before.note == after.note ? nil : after.note }
        if after.phase != .list { return nil }
        if before.phase == .list && before.options.count == after.options.count { return nil }
        let count = after.options.count
        return count == 1
            ? "1 suggestion. Enter to use it."
            : "\(count) suggestions. Up and down to choose, Enter to use one."
    }

    /// The active suggestion, as it is said when it is reached.
    var spokenActive: String? {
        guard phase == .list, options.indices.contains(active) else { return nil }
        let option = options[active]
        let name = option.detail.isEmpty ? option.label : "\(option.label), \(option.detail)"
        return "\(name), \(active + 1) of \(options.count)"
    }

    /// Where the popup goes: below the caret's line, above it when below has no room and
    /// above has more, no taller than that side and always inside `viewport`. Both
    /// rectangles are in a space whose y grows downwards.
    static func place(_ size: CGSize, at line: CGRect, in viewport: CGRect, rowHeight: CGFloat) -> CGRect {
        let below = viewport.maxY - line.maxY
        let above = line.minY - viewport.minY
        let flips = size.height > below && above > below
        let height = min(size.height, max(flips ? above : below, rowHeight), viewport.height)
        let width = min(size.width, viewport.width)
        let top = flips ? line.minY - height : line.maxY
        return CGRect(
            x: max(viewport.minX, min(line.minX, viewport.maxX - width)),
            y: max(viewport.minY, min(top, viewport.maxY - height)),
            width: width, height: height)
    }
}
