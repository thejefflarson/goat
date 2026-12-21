import Foundation

/// A chord of the document program (`Vocab::document`): its modifiers in the order `Mod`,
/// `Ctrl`, `Alt`, `Shift`, then its key, joined by `-`.
struct ChordKey: Equatable {
    enum Key: Equatable {
        case enter, up, down
        case character(Character)
    }

    var key: Key
    /// `Mod` is the command key.
    var command = false
    var control = false
    var option = false
    var shift = false

    /// nil for a chord this host cannot map to a key.
    init?(_ chord: String) {
        var parts = chord.split(separator: "-", omittingEmptySubsequences: false).map(String.init)
        guard let name = parts.popLast() else { return nil }
        switch name {
        case "Enter": key = .enter
        case "Up": key = .up
        case "Down": key = .down
        default:
            guard name.count == 1, let character = name.first else { return nil }
            key = .character(character)
        }
        for modifier in parts {
            switch modifier {
            case "Mod": command = true
            case "Ctrl": control = true
            case "Alt": option = true
            case "Shift": shift = true
            default: return nil
            }
        }
    }

    /// A host intercepts only Enter and chords that hold `Mod` or `Alt`: every
    /// other press is typing, which goat never receives.
    var isInterceptable: Bool { key == .enter || command || option }
}

/// A chord the document program binds and the words that name it.
struct EditorCommand: Equatable {
    var chord: String
    var label: String
    var key: ChordKey

    /// Undo and redo come through the text view's `undoManager`, so the Edit menu and the iPad
    /// shortcut bar already carry them.
    static let systemChords: Set<String> = [GoatUndoManager.undoChord, GoatUndoManager.redoChord, "Mod-y"]

    var isSystem: Bool { Self.systemChords.contains(chord) }
}
