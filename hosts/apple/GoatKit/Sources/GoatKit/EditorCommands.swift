#if os(macOS)
import SwiftUI

/// What the front editor window offers the Edit menu: the chords its document program binds,
/// and the press of one.
struct EditorMenu {
    var commands: [EditorCommand]
    var press: (String) -> Void
}

private struct EditorMenuKey: FocusedValueKey {
    typealias Value = EditorMenu
}

extension FocusedValues {
    var editorMenu: EditorMenu? {
        get { self[EditorMenuKey.self] }
        set { self[EditorMenuKey.self] = newValue }
    }
}

extension ChordKey {
    /// The key and modifiers a menu item shows and answers to.
    var shortcut: (key: KeyEquivalent, modifiers: EventModifiers) {
        var modifiers: EventModifiers = []
        if command { modifiers.insert(.command) }
        if control { modifiers.insert(.control) }
        if option { modifiers.insert(.option) }
        if shift { modifiers.insert(.shift) }
        switch key {
        case .enter: return (.return, modifiers)
        case .up: return (.upArrow, modifiers)
        case .down: return (.downArrow, modifiers)
        case .character(let character): return (KeyEquivalent(character), modifiers)
        }
    }
}

/// Edit > the editor's commands, each titled with the label the document program gave its
/// chord. A press goes to the program, which answers it; VoiceOver speaks the label.
public struct EditorCommands: Commands {
    @FocusedValue(\.editorMenu) private var menu

    public init() {}

    public var body: some Commands {
        CommandGroup(after: .undoRedo) {
            let commands = (menu?.commands ?? []).filter { !$0.isSystem && $0.key.key != .enter }
            if !commands.isEmpty {
                Divider()
                ForEach(commands, id: \.chord) { command in
                    let shortcut = command.key.shortcut
                    Button(command.label) { menu?.press(command.chord) }
                        .keyboardShortcut(shortcut.key, modifiers: shortcut.modifiers)
                }
            }
        }
    }
}
#endif
