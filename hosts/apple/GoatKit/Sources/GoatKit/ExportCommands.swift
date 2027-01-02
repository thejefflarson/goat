#if os(macOS)
import AppKit
import SwiftUI
import UniformTypeIdentifiers

/// What the front editor window offers the File menu: whether its program can be
/// exported now, and the exports.
public struct ExportMenu {
    public var canExport: Bool
    public var exportApp: () -> Void
    public var exportXcodeProject: () -> Void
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

/// File > Export App… and File > Export Xcode Project for iPhone…
public struct ExportCommands: Commands {
    @FocusedValue(\.exportMenu) private var menu

    public init() {}

    public var body: some Commands {
        CommandGroup(after: .saveItem) {
            Button("Export App…") { menu?.exportApp() }
                .disabled(menu?.canExport != true)
            Button("Export Xcode Project for iPhone…") { menu?.exportXcodeProject() }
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

    /// Saves the program as a folder holding an Xcode project, which the person
    /// signs with their own team and runs on their phone.
    static func exportXcodeProject(name: String, program: String) {
        let panel = NSSavePanel()
        panel.nameFieldStringValue = name
        panel.message = "Save a folder with an Xcode project that runs your program on iPhone and iPad."
        guard panel.runModal() == .OK, let folder = panel.url else { return }
        let scoped = folder.startAccessingSecurityScopedResource()
        defer { if scoped { folder.stopAccessingSecurityScopedResource() } }
        let outcome = XcodeExport.run(program: program, runtimes: .carried(), to: folder)
        guard case .written(let project) = outcome else {
            return show("The Xcode project could not be exported", outcome.problem ?? "")
        }
        reveal(project)
        let alert = NSAlert()
        alert.messageText = "Xcode project saved"
        alert.informativeText = """
            To run it on your iPhone:
            1. Open \(project.lastPathComponent) in Xcode.
            2. Under Signing & Capabilities, choose your team.
            3. Choose your iPhone at the top of the window and press Run.
            """
        alert.runModal()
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
        show("The app could not be exported", error.localizedDescription)
    }

    private static func show(_ title: String, _ message: String) {
        let alert = NSAlert()
        alert.messageText = title
        alert.informativeText = message
        alert.alertStyle = .warning
        alert.runModal()
    }
}
#endif
