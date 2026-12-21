#if os(macOS)
import AppKit
import SwiftUI
import UniformTypeIdentifiers

/// What the front editor window offers the File menu: whether its program can be
/// exported now, and the export.
public struct ExportMenu {
    public var canExport: Bool
    public var exportApp: () -> Void
}

private struct ExportMenuKey: FocusedValueKey {
    typealias Value = ExportMenu
}

extension FocusedValues {
    var exportMenu: ExportMenu? {
        get { self[ExportMenuKey.self] }
        set { self[ExportMenuKey.self] = newValue }
    }
}

/// File > Export App…
public struct ExportCommands: Commands {
    @FocusedValue(\.exportMenu) private var menu

    public init() {}

    public var body: some Commands {
        CommandGroup(after: .saveItem) {
            Button("Export App…") { menu?.exportApp() }
                .disabled(menu?.canExport != true)
        }
    }
}

@MainActor
enum ExportFlow {
    /// Saves the program as `Name.app`: machine code when this Mac can build it, the
    /// player otherwise, and says why when it falls back.
    static func export(name: String, program: String) {
        let panel = NSSavePanel()
        panel.allowedContentTypes = [.applicationBundle]
        panel.nameFieldStringValue = name + ".app"
        panel.message = "Save your program as an app that runs without goat."
        guard panel.runModal() == .OK, let destination = panel.url else { return }
        // The scope must stay open until the build's children, codesign among them, exit.
        let scoped = destination.startAccessingSecurityScopedResource()
        let finish = { if scoped { destination.stopAccessingSecurityScopedResource() } }
        switch ExportMode.choose(
            toolchain: NativeToolchain.installed(), runtime: ExportMode.runtimeURL())
        {
        case .player(let reason):
            exportPlayer(program: program, to: destination, because: reason)
            finish()
        case .native(let toolchain, let runtime):
            let progress = showProgress(name: name)
            Task {
                let result = await Task.detached {
                    Result {
                        try NativeBuild.run(
                            program: program, toolchain: toolchain, runtime: runtime,
                            to: destination)
                    }
                }.value
                progress.window.sheetParent?.endSheet(progress.window)
                switch result {
                case .success(.built): reveal(destination)
                case .success(let outcome):
                    exportPlayer(
                        program: program, to: destination, because: outcome.fallbackReason ?? "")
                case .failure(let error): show(error)
                }
                finish()
            }
        }
    }

    private static func exportPlayer(program: String, to destination: URL, because reason: String) {
        guard let template = PlayerExport.templateURL() else { return show(ExportError.missingPlayer) }
        do {
            try PlayerExport.export(program: program, template: template, to: destination)
            reveal(destination)
            let alert = NSAlert()
            alert.messageText = "Exported with the Goat player"
            alert.informativeText =
                "The app runs your program in the Goat player, not as machine code, because \(reason)."
            alert.runModal()
        } catch {
            show(error)
        }
    }

    private static func reveal(_ app: URL) {
        NSWorkspace.shared.activateFileViewerSelecting([app])
    }

    /// A sheet with a spinner on the front window; end it with `endSheet`.
    private static func showProgress(name: String) -> NSAlert {
        let alert = NSAlert()
        alert.messageText = "Building \(name).app"
        alert.informativeText = "Compiling your program to machine code. The first build takes longest."
        alert.addButton(withTitle: "Cancel").isHidden = true
        let spinner = NSProgressIndicator(frame: NSRect(x: 0, y: 0, width: 32, height: 32))
        spinner.style = .spinning
        spinner.startAnimation(nil)
        alert.accessoryView = spinner
        if let window = NSApp.keyWindow {
            alert.beginSheetModal(for: window)
        }
        return alert
    }

    private static func show(_ error: Error) {
        let alert = NSAlert()
        alert.messageText = "The app could not be exported"
        alert.informativeText = error.localizedDescription
        alert.alertStyle = .warning
        alert.runModal()
    }
}
#endif
