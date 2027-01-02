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

/// The texts the text view has held since the last one the SwiftUI binding handed back.
/// The binding can lag by any number of keystrokes but never goes back, so an update
/// that carries one of these is an echo of the view's own typing, not an edit from outside.
struct BindingEcho {
    private var pending: [Int]

    init(_ text: String) { pending = [text.hashValue] }

    mutating func record(_ text: String) { pending.append(text.hashValue) }

    /// Whether `text`, handed in by the binding, is a change from outside the view.
    mutating func isExternal(_ text: String, viewText: String) -> Bool {
        if let passed = pending.firstIndex(of: text.hashValue) {
            pending.removeFirst(passed)
            return false
        }
        guard text != viewText else { return false }
        pending = [text.hashValue]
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
final class GoatNSTextView: NSTextView, CompletionView {
    private var binding: DocumentBinding?
    private weak var link: DocumentLink?
    private var pasted = false
    private var completing = false
    private var typed = false
    private(set) var completion: CompletionController?
    private var completionList: CompletionList?
    private var theme = Theme.standard
    private var painter = StylePainter()
    private var rotors: [ProblemsRotor] = []
    var didApply: (() -> Void)?

    /// The problems the "Problems" rotor lists.
    var problems: [Problem] = []

    /// Colours the text from `style`, if its spans describe the text now shown.
    func show(_ style: StyleLink) {
        theme = style.theme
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
    private static let spaceKeyCode: UInt16 = 49
    private static let backquoteKeyCode: UInt16 = 50
    private static let popupKeys: [UInt16: PopupKey] = [
        36: .enter, 76: .enter, 53: .escape, 125: .down, 126: .up, 116: .pageUp, 121: .pageDown,
    ]

    func offerCompletion(_ completer: Completer) {
        completion = CompletionController(completer: completer, view: self)
    }

    /// Takes the keys of the completion popup, and the two that open it. Tab is not one.
    private func completes(_ event: NSEvent) -> Bool {
        guard let completion, !hasMarkedText() else { return false }
        let held = event.modifierFlags.intersection([.command, .control, .option])
        if held.isEmpty, let key = Self.popupKeys[event.keyCode], completion.press(key) { return true }
        let asks = held.contains(.control) && event.keyCode == Self.spaceKeyCode
            || held.contains(.option) && event.keyCode == Self.backquoteKeyCode
        if asks { completion.request() }
        return asks
    }

    /// Enter is the one chord the Edit menu cannot carry: a menu key equivalent would take
    /// Return from an input method that is composing.
    override func keyDown(with event: NSEvent) {
        if completes(event) { return }
        let plain = event.modifierFlags.intersection([.command, .control, .option, .shift]).isEmpty
        if plain, event.keyCode == Self.returnKeyCode, !hasMarkedText(), link?.pressed("Enter") == true {
            return
        }
        super.keyDown(with: event)
    }

    /// Where the change just made came from.
    func takeGroup() -> ChangeGroup {
        defer { pasted = false }
        return completing ? .complete : pasted ? .paste : .type
    }

    /// Whether the change just made was typed, which alone opens the popup.
    func takeTyped() -> Bool {
        defer { typed = false }
        return typed
    }

    override func insertText(_ string: Any, replacementRange: NSRange) {
        let inserted = (string as? NSAttributedString)?.string ?? string as? String ?? ""
        typed = !hasMarkedText() && !inserted.isEmpty && inserted != "\n"
        super.insertText(string, replacementRange: replacementRange)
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
        completion?.textReplaced()
    }

    func announce(_ label: String) {
        NSAccessibility.post(
            element: NSApp.mainWindow ?? self, notification: .announcementRequested,
            userInfo: [.announcement: label, .priority: NSAccessibilityPriorityLevel.medium.rawValue])
    }

    override func paste(_ sender: Any?) {
        pasted = true
        super.paste(sender)
    }

    // MARK: Completion

    func replaceByCompletion(_ range: NSRange, with label: String) {
        completing = true
        defer { completing = false }
        breakUndoCoalescing()
        insertText(label, replacementRange: range)
        setSelectedRange(NSRange(location: range.location + label.utf16.count, length: 0))
        breakUndoCoalescing()
    }

    func showCompletions(_ popup: CompletionPopup) {
        guard popup.phase != .closed, let container = enclosingScrollView else {
            completionList?.removeFromSuperview()
            completionList = nil
            return
        }
        let list = completionList ?? CompletionList()
        if completionList == nil {
            list.onChoose = { [weak self] row in self?.completion?.accept(row: row) }
            list.onMove = { [weak self] in self?.placeCompletions() }
            completionList = list
            container.addSubview(list)
        }
        list.show(popup, theme: theme)
        placeCompletions()
    }

    /// Below or above the line the word starts on, inside the editor.
    private func placeCompletions() {
        guard let list = completionList, let container = list.superview, let window, let completion else { return }
        let popup = completion.popup
        let start = NSRange(location: popup.phase == .list ? popup.from : popup.caret, length: 0)
        let screen = firstRect(forCharacterRange: start, actualRange: nil)
        var line = container.convert(window.convertFromScreen(screen), from: nil)
        let viewport = container.bounds
        // Placement measures downwards.
        if !container.isFlipped { line.origin.y = viewport.maxY - line.maxY }
        var frame = CompletionPopup.place(
            list.naturalSize, at: line, in: viewport, rowHeight: CompletionList.rowHeight)
        if !container.isFlipped { frame.origin.y = viewport.maxY - frame.maxY }
        list.frame = frame
        list.needsLayout = true
    }

    override func resignFirstResponder() -> Bool {
        completion?.close()
        return super.resignFirstResponder()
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
            if let style = parent.style { view.offerCompletion(style) }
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
            (view as? GoatNSTextView)?.completion?.textReplaced()
        }

        func textDidChange(_ notification: Notification) {
            guard let view = notification.object as? NSTextView else { return }
            echo.record(view.string)
            parent.text = view.string
            let goat = view as? GoatNSTextView
            parent.link?.changed(goat?.takeGroup() ?? .type)
            parent.link?.selected()
            goat?.completion?.textChanged(typed: goat?.takeTyped() ?? false)
        }

        func textViewDidChangeSelection(_ notification: Notification) {
            parent.link?.selected()
            (notification.object as? GoatNSTextView)?.completion?.selectionChanged()
        }
    }
}
#else
/// The text view of the iOS editor. While goat owns the document, shake to undo, the
/// three-finger gestures and the shortcut bar go to goat's history.
final class GoatUITextView: UITextView, CompletionView {
    private var binding: DocumentBinding?
    private weak var link: DocumentLink?
    private var pasted = false
    private var completing = false
    private var typed = false
    private(set) var completion: CompletionController?
    private var completionList: CompletionList?
    private var theme = Theme.standard
    private var painter = StylePainter()
    var didApply: (() -> Void)?

    /// The problems the "Problems" rotor lists.
    var problems: [Problem] = []

    /// Colours the text from `style`, if its spans describe the text now shown.
    func show(_ style: StyleLink) {
        theme = style.theme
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
        let popup = completionCommands
        let taken = Set(popup.map { "\($0.modifierFlags.rawValue) \($0.input ?? "")" })
        let others = commands.filter { !taken.contains("\($0.modifierFlags.rawValue) \($0.input ?? "")") }
        return popup + others + (super.keyCommands ?? [])
    }

    func offerCompletion(_ completer: Completer) {
        completion = CompletionController(completer: completer, view: self)
    }

    private static let popupInputs: [(PopupKey, String)] = [
        (.up, UIKeyCommand.inputUpArrow), (.down, UIKeyCommand.inputDownArrow),
        (.pageUp, UIKeyCommand.inputPageUp), (.pageDown, UIKeyCommand.inputPageDown),
        (.enter, "\r"), (.escape, UIKeyCommand.inputEscape),
    ]

    /// The keys of a hardware keyboard that open the popup, and those it takes while it is
    /// open. Tab is not one.
    private var completionCommands: [UIKeyCommand] {
        guard let completion, !isComposing else { return [] }
        var keys: [(String, UIKeyModifierFlags)] = [(" ", .control), ("`", .alternate)]
        switch completion.popup.phase {
        case .closed: break
        case .note: keys.append((UIKeyCommand.inputEscape, []))
        case .list: keys += Self.popupInputs.map { ($0.1, []) }
        }
        return keys.map { input, flags in
            let command = UIKeyCommand(input: input, modifierFlags: flags, action: #selector(completionKey(_:)))
            command.wantsPriorityOverSystemBehavior = true
            return command
        }
    }

    @objc private func completionKey(_ sender: UIKeyCommand) {
        guard sender.modifierFlags.intersection([.control, .alternate]).isEmpty else {
            completion?.request()
            return
        }
        guard let key = Self.popupInputs.first(where: { $0.1 == sender.input })?.0 else { return }
        // A list that no longer fits the text leaves Enter to the editor.
        if completion?.press(key) != true, key == .enter, link?.pressed("Enter") != true {
            insertText("\n")
        }
    }

    @objc private func commandPressed(_ sender: UIKeyCommand) {
        if let chord = sender.propertyList as? String { link?.pressed(chord) }
    }

    /// Where the change just made came from.
    func takeGroup() -> ChangeGroup {
        defer { pasted = false }
        return completing ? .complete : pasted ? .paste : .type
    }

    /// Whether the change just made was typed, which alone opens the popup.
    func takeTyped() -> Bool {
        defer { typed = false }
        return typed
    }

    /// What the keyboard is about to put in. False for a Return that the popup or goat took:
    /// the on-screen keyboard reports it only as a newline to type. Neither takes one while
    /// an input method is composing.
    func allowsTyping(_ replacement: String) -> Bool {
        if replacement == "\n", !pasted, completion?.press(.enter) == true || link?.pressed("Enter") == true {
            return false
        }
        typed = !pasted && !isComposing && !replacement.isEmpty && replacement != "\n"
        return true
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
        completion?.textReplaced()
    }

    /// Queued, so that the keyboard's echo of the letter just typed does not cut it off.
    func announce(_ label: String) {
        UIAccessibility.post(
            notification: .announcement,
            argument: NSAttributedString(string: label, attributes: [.accessibilitySpeechQueueAnnouncement: true]))
    }

    override func paste(_ sender: Any?) {
        pasted = true
        super.paste(sender)
    }

    // MARK: Completion

    func replaceByCompletion(_ range: NSRange, with label: String) {
        guard let start = position(from: beginningOfDocument, offset: range.location),
            let end = position(from: start, offset: range.length), let target = textRange(from: start, to: end)
        else { return }
        completing = true
        defer { completing = false }
        replace(target, withText: label)
        selectedRange = NSRange(location: range.location + label.utf16.count, length: 0)
    }

    /// The list lies over the window, not inside the text view, whose pane can be only a few
    /// lines high above the keyboard.
    func showCompletions(_ popup: CompletionPopup) {
        guard popup.phase != .closed, let window else {
            completionList?.removeFromSuperview()
            completionList = nil
            return
        }
        let list = completionList ?? CompletionList()
        if completionList == nil {
            list.onChoose = { [weak self] row in self?.completion?.accept(row: row) }
            list.onMove = { [weak self] in self?.placeCompletions() }
            completionList = list
            window.addSubview(list)
        }
        list.show(popup, theme: theme)
        placeCompletions()
    }

    /// Below or above the line the word starts on, clear of the keyboard.
    private func placeCompletions() {
        guard let list = completionList, let window, let completion,
            let start = position(
                from: beginningOfDocument,
                offset: completion.popup.phase == .list ? completion.popup.from : completion.popup.caret)
        else { return }
        var viewport = window.bounds.inset(by: window.safeAreaInsets)
        if let root = window.rootViewController?.view {
            let keyboard = root.convert(root.keyboardLayoutGuide.layoutFrame, to: window)
            viewport.size.height = max(0, min(viewport.maxY, keyboard.minY) - viewport.minY)
        }
        list.frame = CompletionPopup.place(
            list.naturalSize, at: convert(caretRect(for: start), to: window), in: viewport,
            rowHeight: list.rowHeight)
    }

    override func layoutSubviews() {
        super.layoutSubviews()
        placeCompletions()
    }

    override func didMoveToWindow() {
        super.didMoveToWindow()
        if window == nil { completion?.close() }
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
            if let style = parent.style { view.offerCompletion(style) }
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
            (view as? GoatUITextView)?.completion?.textReplaced()
        }

        func textViewDidChange(_ view: UITextView) {
            echo.record(view.text)
            parent.text = view.text
            let goat = view as? GoatUITextView
            parent.link?.changed(goat?.takeGroup() ?? .type)
            parent.link?.selected()
            goat?.completion?.textChanged(typed: goat?.takeTyped() ?? false)
        }

        func textView(_ view: UITextView, shouldChangeTextIn range: NSRange, replacementText text: String) -> Bool {
            (view as? GoatUITextView)?.allowsTyping(text) ?? true
        }

        func textViewDidEndEditing(_ view: UITextView) {
            (view as? GoatUITextView)?.completion?.close()
        }

        func textViewDidChangeSelection(_ view: UITextView) {
            parent.link?.selected()
            (view as? GoatUITextView)?.completion?.selectionChanged()
        }
    }
}
#endif
