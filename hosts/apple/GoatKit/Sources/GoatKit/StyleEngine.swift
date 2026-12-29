// SwiftPM's `swift test` has no GoatEngine module; only the Xcode project links it.
#if canImport(GoatEngine)
import Foundation
import GoatEngine
import os

/// What the style engine's thread hands the main actor: messages queued in order (a task per
/// message could be reordered).
private final class StyleMailbox: @unchecked Sendable {
    weak var runner: StyleEngineRunner?
    private let lock = NSLock()
    private var queued: [StyleMessage] = []
    private let log = Logger(subsystem: "com.thejefflarson.goat", category: "style")

    func control(_ json: String) {
        guard let message = StyleMessage.decode(json) else {
            log.error("dropped a style message that did not decode")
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

    func take() -> [StyleMessage] {
        lock.lock()
        defer { lock.unlock() }
        defer { queued = [] }
        return queued
    }
}

/// The C style engine. Freed when released, which waits for a callback in flight, so the
/// callbacks never wait on the main actor.
private final class NativeStyle: @unchecked Sendable {
    private let handle: OpaquePointer

    init?(mailbox: StyleMailbox) {
        let context = Unmanaged.passRetained(mailbox)
        let callbacks = goat_engine_callbacks(
            context: context.toOpaque(),
            control: { context, json, len in
                let mailbox = Unmanaged<StyleMailbox>.fromOpaque(context!).takeUnretainedValue()
                mailbox.control(String(decoding: UnsafeBufferPointer(start: json, count: len), as: UTF8.self))
            },
            frame: nil,
            closed: { context in Unmanaged<StyleMailbox>.fromOpaque(context!).release() })
        guard let handle = goat_style_new(callbacks) else {
            context.release()
            return nil
        }
        self.handle = handle
    }

    deinit { goat_style_free(handle) }

    func edited(_ text: String, ticket: UInt64) {
        var text = text
        text.withUTF8 { goat_style_edited(handle, ticket, $0.baseAddress, $0.count) }
    }

    /// The engine copies the text before returning.
    func complete(_ text: String, cursor: Int, ticket: UInt64) {
        var text = text
        text.withUTF8 { goat_style_complete(handle, ticket, $0.baseAddress, $0.count, cursor) }
    }
}

/// Runs the theme, the highlighter and completion on the style engine's thread, apart from the thread
/// that runs the user's program and the one that runs the document program.
@MainActor
final class StyleEngineRunner: StyleRunner {
    private var native: NativeStyle?
    private var mailbox: StyleMailbox?
    private var events: StyleRunnerEvents?

    func start(_ events: StyleRunnerEvents) {
        stop()
        self.events = events
        let mailbox = StyleMailbox()
        mailbox.runner = self
        self.mailbox = mailbox
        native = NativeStyle(mailbox: mailbox)
        if native == nil { events.failed() }
    }

    func stop() {
        native = nil
        mailbox = nil
    }

    func edited(_ text: String, ticket: UInt64) {
        native?.edited(text, ticket: ticket)
    }

    func complete(_ text: String, cursor: Int, ticket: UInt64) {
        native?.complete(text, cursor: cursor, ticket: ticket)
    }

    fileprivate func drain(_ from: StyleMailbox) {
        guard from === mailbox else { return }
        for message in from.take() {
            guard from === mailbox, let events else { return }
            switch message {
            case .ready: events.ready()
            case .theme(let swatches): events.theme(swatches)
            case .themeFailed(let reason): events.themeFailed(reason)
            case .spans(let ticket, let spans): events.spans(ticket, spans)
            case .completions(let ticket, let found): events.completions(ticket, found)
            case .failed: events.failed()
            }
        }
    }
}
#endif
