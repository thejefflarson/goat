// SwiftPM's `swift test` has no GoatEngine module; only the Xcode project links it.
#if canImport(GoatEngine)
import Foundation
import GoatEngine
import os

/// What the editor engine's thread hands the main actor: messages queued in order (a
/// task per message could be reordered).
private final class EditorMailbox: @unchecked Sendable {
    weak var runner: EditorEngineRunner?
    private let lock = NSLock()
    private var queued: [DocumentMessage] = []
    private let log = Logger(subsystem: "com.thejefflarson.goat", category: "editor")

    func control(_ json: String) {
        guard let message = DocumentMessage.decode(json) else {
            log.error("dropped an editor message that did not decode")
            return
        }
        lock.lock()
        queued.append(message)
        let first = queued.count == 1
        lock.unlock()
        if first {
            Task { @MainActor [weak self] in
                guard let self else { return }
                self.runner?.drain(self)
            }
        }
    }

    func take() -> [DocumentMessage] {
        lock.lock()
        defer { lock.unlock() }
        defer { queued = [] }
        return queued
    }
}

/// The C editor engine. Freed when released, which waits for a callback in flight, so
/// the callbacks never wait on the main actor.
private final class NativeEditor: @unchecked Sendable {
    private let handle: OpaquePointer

    init?(mailbox: EditorMailbox) {
        let context = Unmanaged.passRetained(mailbox)
        let callbacks = goat_engine_callbacks(
            context: context.toOpaque(),
            control: { context, json, len in
                let mailbox = Unmanaged<EditorMailbox>.fromOpaque(context!).takeUnretainedValue()
                mailbox.control(String(decoding: UnsafeBufferPointer(start: json, count: len), as: UTF8.self))
            },
            frame: nil,
            closed: { context in Unmanaged<EditorMailbox>.fromOpaque(context!).release() })
        guard let handle = goat_editor_new(callbacks) else {
            context.release()
            return nil
        }
        self.handle = handle
    }

    deinit { goat_editor_free(handle) }

    func send(_ event: DocumentEvent, ticket: UInt64) {
        switch event {
        case .loaded(var text):
            text.withUTF8 { goat_editor_loaded(handle, ticket, $0.baseAddress, $0.count) }
        case .changed(let base, let from, let to, var text, let group, let time):
            var group = group.rawValue
            text.withUTF8 { text in
                group.withUTF8 { group in
                    var change = goat_editor_change(
                        base: Int64(base), from: Int64(from), to: Int64(to), time: Int64(time),
                        text: text.baseAddress, text_len: text.count,
                        group: group.baseAddress, group_len: group.count)
                    goat_editor_changed(handle, ticket, &change)
                }
            }
        case .selected(let base, let anchor, let head):
            goat_editor_selected(handle, ticket, Int64(base), Int64(anchor), Int64(head))
        case .pressed(let base, var chord, let time):
            chord.withUTF8 { goat_editor_pressed(handle, ticket, Int64(base), $0.baseAddress, $0.count, Int64(time)) }
        }
    }
}

/// Runs the document program on the editor engine's thread, apart from the thread that
/// runs the user's program.
@MainActor
final class EditorEngineRunner: DocumentRunner {
    private var native: NativeEditor?
    private var mailbox: EditorMailbox?
    private var events: DocumentRunnerEvents?
    private let log = Logger(subsystem: "com.thejefflarson.goat", category: "editor")

    func start(_ events: DocumentRunnerEvents) {
        stop()
        self.events = events
        let mailbox = EditorMailbox()
        mailbox.runner = self
        self.mailbox = mailbox
        native = NativeEditor(mailbox: mailbox)
        if native == nil { events.failed() }
    }

    func stop() {
        native = nil
        mailbox = nil
    }

    func send(_ event: DocumentEvent, ticket: UInt64) {
        native?.send(event, ticket: ticket)
    }

    fileprivate func drain(_ from: EditorMailbox) {
        guard from === mailbox else { return }
        for message in from.take() {
            guard from === mailbox, let events else { return }
            switch message {
            case .ready:
                events.ready()
            case .doc(let ticket, let doc, let binds):
                events.doc(ticket, doc, binds)
            case .failed(let reason):
                log.error("the document program stopped: \(reason, privacy: .public)")
                events.failed()
            }
        }
    }
}
#endif
