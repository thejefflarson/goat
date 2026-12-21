import Foundation

/// The undo manager a text view hands the system while goat owns the document
/// (ADR 0047). It records nothing: undo and redo press goat's own chords, and
/// `canUndo` and `canRedo` report goat's history. The Edit menu, shake to undo, the
/// three-finger gestures and the iPad shortcut bar all go through `undoManager`, so
/// all of them reach goat. UIKit and AppKit call these on the main thread.
final class GoatUndoManager: UndoManager {
    static let undoChord = "Mod-z"
    static let redoChord = "Mod-Shift-z"

    private weak var link: DocumentLink?

    init(link: DocumentLink) {
        self.link = link
        super.init()
        disableUndoRegistration()
    }

    override var canUndo: Bool { MainActor.assumeIsolated { link?.canUndo ?? false } }
    override var canRedo: Bool { MainActor.assumeIsolated { link?.canRedo ?? false } }

    override func undo() {
        MainActor.assumeIsolated { _ = link?.pressed(Self.undoChord) }
    }

    override func redo() {
        MainActor.assumeIsolated { _ = link?.pressed(Self.redoChord) }
    }

    override var undoMenuItemTitle: String { "Undo" }
    override var redoMenuItemTitle: String { "Redo" }
}
