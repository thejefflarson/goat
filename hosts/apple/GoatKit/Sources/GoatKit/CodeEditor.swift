import Combine
import SwiftUI

#if os(macOS)
import AppKit
typealias PlatformColor = NSColor
#else
import UIKit
typealias PlatformColor = UIColor
#endif

/// Marks `ranges` in `storage` with a dashed red underline, first clearing
/// whatever the last call marked. An underline leaves the text colour alone and
/// does not rely on colour only; TextKit has no public wavy style.
@MainActor
func paint(_ storage: NSTextStorage, ranges: [NSRange]) {
    let whole = NSRange(location: 0, length: storage.length)
    storage.beginEditing()
    storage.removeAttribute(.underlineStyle, range: whole)
    storage.removeAttribute(.underlineColor, range: whole)
    for range in ranges where NSMaxRange(range) <= storage.length {
        storage.addAttributes([
            .underlineStyle: NSUnderlineStyle.thick.rawValue | NSUnderlineStyle.patternDash.rawValue,
            .underlineColor: PlatformColor.systemRed,
        ], range: range)
    }
    storage.endEditing()
}

/// Replaces `range` of `storage` with `insert` set in `attributes`, as goat's
/// document asks: nothing registers with an undo manager, and the text view hears
/// of no change, since the link already knows it.
@MainActor
private func replaceText(
    in storage: NSTextStorage, range: NSRange, with insert: String, attributes: [NSAttributedString.Key: Any],
    undoManagers: [UndoManager?]
) {
    let managers = undoManagers.compactMap { $0 }.filter(\.isUndoRegistrationEnabled)
    managers.forEach { $0.disableUndoRegistration() }
    // The text system may switch registration back on itself while it edits.
    defer { managers.filter { !$0.isUndoRegistrationEnabled }.forEach { $0.enableUndoRegistration() } }
    storage.replaceCharacters(in: range, with: NSAttributedString(string: insert, attributes: attributes))
}

/// The undo manager a text view hands the system while goat owns the document, and
/// the checkpoint it posts when goat's history changes so the menu and the iPad
/// shortcut bar refresh.
@MainActor
private final class DocumentBinding {
    let goatUndo: GoatUndoManager
    private var observers: Set<AnyCancellable> = []

    init(link: DocumentLink) {
        goatUndo = GoatUndoManager(link: link)
        link.$canUndo.combineLatest(link.$canRedo).dropFirst().sink { [goatUndo] _ in
            NotificationCenter.default.post(name: .NSUndoManagerCheckpoint, object: goatUndo)
        }.store(in: &observers)
    }
}

/// The texts the SwiftUI binding and the text view have recently held. The binding
/// catches up a moment after the view, so an update that carries one of them is an
/// echo of an older keystroke, not an edit from outside.
struct BindingEcho {
    private var seen: [Int]
    private static let remembered = 16

    init(_ text: String) { seen = [text.hashValue] }

    mutating func record(_ text: String) {
        seen.append(text.hashValue)
        if seen.count > Self.remembered { seen.removeFirst() }
    }

    /// Whether `text`, handed in by the binding, is a change from outside the view.
    mutating func isExternal(_ text: String, viewText: String) -> Bool {
        guard text != viewText, !seen.contains(text.hashValue) else { return false }
        record(text)
        return true
    }
}

/// Source code is not wrapped on macOS, where a window is wide and a long line scrolls,
/// and is wrapped on iOS, where a phone's width is not.
enum EditorWrap {
    #if os(macOS)
    static let wraps = false
    #else
    static let wraps = true
    #endif
}

#if os(macOS)
/// The text view of the macOS editor. While goat owns the document, the system's
/// undo goes to goat's history.
final class GoatNSTextView: NSTextView, DocumentView {
    private var binding: DocumentBinding?
    private weak var link: DocumentLink?
    private var pasted = false
    private var painter = StylePainter()
    private var rotors: [ProblemsRotor] = []
    var didApply: (() -> Void)?

    /// The problems the "Problems" rotor lists.
    var problems: [Problem] = []

    /// Colours the text from `style`, if its spans describe the text now shown.
    func show(_ style: StyleLink) {
        guard let layout = layoutManager, style.styledText == string else { return }
        painter.paint(style.ranges, theme: style.theme, in: layout, length: (string as NSString).length)
    }

    /// Lists the problems in a VoiceOver rotor called "Problems".
    func offerProblemsRotor() {
        let rotor = ProblemsRotor(view: self)
        rotors = [rotor]
        setAccessibilityCustomRotors([NSAccessibilityCustomRotor(label: "Problems", itemSearchDelegate: rotor)])
    }

    func reveal(_ range: NSRange) {
        setSelectedRange(range)
        scrollRangeToVisible(range)
        window?.makeFirstResponder(self)
    }

    private static let returnKeyCode: UInt16 = 36

    /// Enter is the one chord the Edit menu cannot carry: a menu key equivalent would take
    /// Return from an input method that is composing.
    override func keyDown(with event: NSEvent) {
        let plain = event.modifierFlags.intersection([.command, .control, .option, .shift]).isEmpty
        if plain, event.keyCode == Self.returnKeyCode, !hasMarkedText(), link?.pressed("Enter") == true {
            return
        }
        super.keyDown(with: event)
    }

    /// Where the change just made came from.
    func takeGroup() -> ChangeGroup {
        defer { pasted = false }
        return pasted ? .paste : .type
    }

    /// Keeps `link`'s document in this view and hands the system goat's undo while it answers.
    func use(_ link: DocumentLink) {
        self.link = link
        binding = DocumentBinding(link: link)
        link.attach(self)
    }

    override var undoManager: UndoManager? {
        link?.active == true ? binding?.goatUndo : super.undoManager
    }

    /// Edit > Undo and Redo reach the window's undo manager unless the first responder
    /// answers them, so the view answers with whichever manager it hands out.
    @objc(undo:) func undo(_ sender: Any?) { undoManager?.undo() }

    @objc(redo:) func redo(_ sender: Any?) { undoManager?.redo() }

    override func validateUserInterfaceItem(_ item: any NSValidatedUserInterfaceItem) -> Bool {
        switch item.action {
        case #selector(undo(_:)): undoManager?.canUndo ?? false
        case #selector(redo(_:)): undoManager?.canRedo ?? false
        default: super.validateUserInterfaceItem(item)
        }
    }

    var isComposing: Bool { hasMarkedText() }

    func currentText() -> String { string }

    func currentSelection() -> NSRange { selectedRange() }

    func apply(range: NSRange, with insert: String, selecting: NSRange) {
        guard let storage = textStorage else { return }
        let attributes: [NSAttributedString.Key: Any] = [
            .font: font ?? NSFont.monospacedSystemFont(ofSize: 14, weight: .regular),
            .foregroundColor: textColor ?? NSColor.textColor,
        ]
        replaceText(
            in: storage, range: range, with: insert, attributes: attributes,
            undoManagers: [binding?.goatUndo, super.undoManager])
        setSelectedRange(selecting)
        didApply?()
    }

    func announce(_ label: String) {
        NSAccessibility.post(
            element: self, notification: .announcementRequested,
            userInfo: [.announcement: label, .priority: NSAccessibilityPriorityLevel.medium.rawValue])
    }

    override func paste(_ sender: Any?) {
        pasted = true
        super.paste(sender)
    }
}

/// Feeds VoiceOver the problems in reading order, one at a time.
@MainActor
final class ProblemsRotor: NSObject, @preconcurrency NSAccessibilityCustomRotorItemSearchDelegate {
    private weak var view: GoatNSTextView?

    init(view: GoatNSTextView) { self.view = view }

    /// AppKit asks on the main thread.
    func rotor(
        _ rotor: NSAccessibilityCustomRotor, resultFor parameters: NSAccessibilityCustomRotor.SearchParameters
    ) -> NSAccessibilityCustomRotor.ItemResult? {
        guard let view else { return nil }
        let last = parameters.currentItem?.targetRange
        let current = last.flatMap { $0.location == NSNotFound ? nil : $0 }
        guard let problem = view.problems.rotorStep(from: current, forward: parameters.searchDirection == .next)
        else { return nil }
        let result = NSAccessibilityCustomRotor.ItemResult(targetElement: view)
        result.targetRange = problem.range
        result.customLabel = problem.label
        return result
    }
}

/// A plain-text editor for goat source. SwiftUI's `TextEditor` leaves the
/// system's smart quotes and dash substitution on, which would turn `"red"` into
/// curly quotes the parser rejects, so this wraps the platform text view.
struct CodeEditor: NSViewRepresentable {
    @Binding var text: String
    var problems: [Problem]
    var link: DocumentLink?
    var style: StyleLink?

    func makeCoordinator() -> Coordinator { Coordinator(self) }

    static func makeTextView() -> (scroll: NSScrollView, view: GoatNSTextView) {
        let scroll = NSScrollView()
        scroll.hasVerticalScroller = true
        scroll.hasHorizontalScroller = !EditorWrap.wraps
        scroll.drawsBackground = true
        // TextKit 1, whose layout manager carries the colours as temporary attributes.
        let view = GoatNSTextView(usingTextLayoutManager: false)
        view.frame = NSRect(origin: .zero, size: scroll.contentSize)
        view.isVerticallyResizable = true
        view.isHorizontallyResizable = !EditorWrap.wraps
        view.minSize = NSSize(width: 0, height: scroll.contentSize.height)
        view.maxSize = NSSize(width: CGFloat.greatestFiniteMagnitude, height: CGFloat.greatestFiniteMagnitude)
        view.autoresizingMask = [.width]
        view.textContainer?.widthTracksTextView = EditorWrap.wraps
        view.textContainer?.containerSize = NSSize(
            width: EditorWrap.wraps ? scroll.contentSize.width : CGFloat.greatestFiniteMagnitude,
            height: CGFloat.greatestFiniteMagnitude)
        scroll.documentView = view
        return (scroll, view)
    }

    func makeNSView(context: Context) -> NSScrollView {
        let (scroll, view) = Self.makeTextView()
        view.isRichText = false
        view.allowsUndo = true
        view.isAutomaticQuoteSubstitutionEnabled = false
        view.isAutomaticDashSubstitutionEnabled = false
        view.isAutomaticTextReplacementEnabled = false
        view.isAutomaticSpellingCorrectionEnabled = false
        view.isAutomaticLinkDetectionEnabled = false
        view.isAutomaticDataDetectionEnabled = false
        view.isContinuousSpellCheckingEnabled = false
        view.smartInsertDeleteEnabled = false
        view.font = .monospacedSystemFont(ofSize: 14, weight: .regular)
        view.textContainerInset = NSSize(width: 6, height: 8)
        view.setAccessibilityLabel("goat code")
        view.offerProblemsRotor()
        view.string = text
        view.delegate = context.coordinator
        context.coordinator.attach(view)
        return scroll
    }

    func updateNSView(_ scroll: NSScrollView, context: Context) {
        context.coordinator.parent = self
        let view = scroll.documentView as! GoatNSTextView
        context.coordinator.adopt(text, into: view)
        view.problems = problems
        if let storage = view.textStorage { paint(storage, ranges: problems.map(\.range)) }
        if let style {
            style.request(view.string)
            view.show(style)
        }
    }

    @MainActor
    final class Coordinator: NSObject, NSTextViewDelegate {
        var parent: CodeEditor
        private var echo: BindingEcho

        init(_ parent: CodeEditor) {
            self.parent = parent
            echo = BindingEcho(parent.text)
        }

        func attach(_ view: GoatNSTextView) {
            guard let link = parent.link else { return }
            view.didApply = { [weak self, weak view] in
                guard let self, let view else { return }
                self.echo.record(view.string)
                self.parent.text = view.string
            }
            view.use(link)
        }

        /// Shows `text` if it comes from outside the view.
        func adopt(_ text: String, into view: NSTextView) {
            guard echo.isExternal(text, viewText: view.string) else { return }
            view.string = text
            parent.link?.loaded()
        }

        func textDidChange(_ notification: Notification) {
            guard let view = notification.object as? NSTextView else { return }
            echo.record(view.string)
            parent.text = view.string
            parent.link?.changed((view as? GoatNSTextView)?.takeGroup() ?? .type)
            parent.link?.selected()
        }

        func textViewDidChangeSelection(_ notification: Notification) {
            parent.link?.selected()
        }
    }
}
#else
/// The text view of the iOS editor. While goat owns the document, shake to undo, the
/// three-finger gestures and the shortcut bar go to goat's history.
final class GoatUITextView: UITextView, DocumentView {
    private var binding: DocumentBinding?
    private weak var link: DocumentLink?
    private var pasted = false
    private var painter = StylePainter()
    var didApply: (() -> Void)?

    /// The problems the "Problems" rotor lists.
    var problems: [Problem] = []

    /// Colours the text from `style`, if its spans describe the text now shown.
    func show(_ style: StyleLink) {
        guard let layout = textLayoutManager, style.styledText == text else { return }
        painter.paint(style.ranges, theme: style.theme, in: layout, length: (text as NSString).length)
    }

    /// Lists the problems in a VoiceOver rotor called "Problems".
    func offerProblemsRotor() {
        accessibilityCustomRotors = [
            UIAccessibilityCustomRotor(name: "Problems") { [weak self] predicate in
                MainActor.assumeIsolated { self?.problemResult(for: predicate) }
            }
        ]
    }

    private func problemResult(for predicate: UIAccessibilityCustomRotorSearchPredicate)
        -> UIAccessibilityCustomRotorItemResult?
    {
        let current = predicate.currentItem.targetRange.map { range in
            NSRange(
                location: offset(from: beginningOfDocument, to: range.start),
                length: offset(from: range.start, to: range.end))
        }
        guard let problem = problems.rotorStep(from: current, forward: predicate.searchDirection == .next),
            let start = position(from: beginningOfDocument, offset: problem.range.location),
            let end = position(from: start, offset: problem.range.length),
            let range = textRange(from: start, to: end)
        else { return nil }
        return UIAccessibilityCustomRotorItemResult(targetElement: self, targetRange: range)
    }

    func reveal(_ range: NSRange) {
        becomeFirstResponder()
        selectedRange = range
        scrollRangeToVisible(range)
    }

    /// The chords the program binds, as keys on a hardware keyboard, each with the label that
    /// the shortcut list (hold Command) shows. Undo and redo are the system's own.
    override var keyCommands: [UIKeyCommand]? {
        let commands = (link?.commands ?? []).filter { !$0.isSystem }.map { command in
            let key = command.key
            let flags: [(Bool, UIKeyModifierFlags)] = [
                (key.command, .command), (key.control, .control), (key.option, .alternate), (key.shift, .shift),
            ]
            let modifiers = flags.reduce(into: UIKeyModifierFlags()) { if $1.0 { $0.insert($1.1) } }
            let input: String
            switch key.key {
            case .enter: input = "\r"
            case .up: input = UIKeyCommand.inputUpArrow
            case .down: input = UIKeyCommand.inputDownArrow
            case .character(let character): input = String(character)
            }
            let keyCommand = UIKeyCommand(
                title: "", action: #selector(commandPressed(_:)), input: input, modifierFlags: modifiers,
                propertyList: command.chord)
            keyCommand.discoverabilityTitle = command.label
            keyCommand.wantsPriorityOverSystemBehavior = true
            return keyCommand
        }
        return commands + (super.keyCommands ?? [])
    }

    @objc private func commandPressed(_ sender: UIKeyCommand) {
        if let chord = sender.propertyList as? String { link?.pressed(chord) }
    }

    /// Where the change just made came from.
    func takeGroup() -> ChangeGroup {
        defer { pasted = false }
        return pasted ? .paste : .type
    }

    /// Keeps `link`'s document in this view and hands the system goat's undo while it answers.
    func use(_ link: DocumentLink) {
        self.link = link
        binding = DocumentBinding(link: link)
        link.attach(self)
    }

    override var undoManager: UndoManager? {
        link?.active == true ? binding?.goatUndo : super.undoManager
    }

    var isComposing: Bool { markedTextRange != nil }

    func currentText() -> String { text }

    func currentSelection() -> NSRange { selectedRange }

    func apply(range: NSRange, with insert: String, selecting: NSRange) {
        let attributes: [NSAttributedString.Key: Any] = [
            .font: font ?? UIFont.monospacedSystemFont(ofSize: 15, weight: .regular),
            .foregroundColor: textColor ?? UIColor.label,
        ]
        replaceText(
            in: textStorage, range: range, with: insert, attributes: attributes,
            undoManagers: [binding?.goatUndo, super.undoManager])
        selectedRange = selecting
        didApply?()
    }

    func announce(_ label: String) {
        UIAccessibility.post(notification: .announcement, argument: label)
    }

    override func paste(_ sender: Any?) {
        pasted = true
        super.paste(sender)
    }
}

/// A plain-text editor for goat source. The platform text view is wrapped
/// because SwiftUI's `TextEditor` leaves smart quotes on, which would turn
/// `"red"` into curly quotes the parser rejects.
struct CodeEditor: UIViewRepresentable {
    @Binding var text: String
    var problems: [Problem]
    var link: DocumentLink?
    var style: StyleLink?

    func makeCoordinator() -> Coordinator { Coordinator(self) }

    func makeUIView(context: Context) -> UITextView {
        let view = GoatUITextView()
        view.textContainer.lineBreakMode = .byWordWrapping
        view.textContainer.widthTracksTextView = EditorWrap.wraps
        view.autocorrectionType = .no
        view.autocapitalizationType = .none
        view.smartQuotesType = .no
        view.smartDashesType = .no
        view.smartInsertDeleteType = .no
        view.spellCheckingType = .no
        view.keyboardDismissMode = .interactive
        view.adjustsFontForContentSizeCategory = true
        view.font = UIFontMetrics(forTextStyle: .body)
            .scaledFont(for: .monospacedSystemFont(ofSize: 15, weight: .regular))
        view.textContainerInset = UIEdgeInsets(top: 8, left: 6, bottom: 8, right: 6)
        view.accessibilityLabel = "goat code"
        view.offerProblemsRotor()
        view.text = text
        view.delegate = context.coordinator
        context.coordinator.attach(view)
        return view
    }

    func updateUIView(_ view: UITextView, context: Context) {
        context.coordinator.parent = self
        context.coordinator.adopt(text, into: view)
        paint(view.textStorage, ranges: problems.map(\.range))
        if let view = view as? GoatUITextView {
            view.problems = problems
            if let style {
                style.request(view.text)
                view.show(style)
            }
        }
    }

    @MainActor
    final class Coordinator: NSObject, UITextViewDelegate {
        var parent: CodeEditor
        private var echo: BindingEcho

        init(_ parent: CodeEditor) {
            self.parent = parent
            echo = BindingEcho(parent.text)
        }

        func attach(_ view: GoatUITextView) {
            guard let link = parent.link else { return }
            view.didApply = { [weak self, weak view] in
                guard let self, let view else { return }
                self.echo.record(view.text)
                self.parent.text = view.text
            }
            view.use(link)
        }

        /// Shows `text` if it comes from outside the view.
        func adopt(_ text: String, into view: UITextView) {
            guard echo.isExternal(text, viewText: view.text) else { return }
            view.text = text
            parent.link?.loaded()
        }

        func textViewDidChange(_ view: UITextView) {
            echo.record(view.text)
            parent.text = view.text
            parent.link?.changed((view as? GoatUITextView)?.takeGroup() ?? .type)
            parent.link?.selected()
        }

        func textViewDidChangeSelection(_ view: UITextView) {
            parent.link?.selected()
        }
    }
}
#endif
