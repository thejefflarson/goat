import Foundation

/// A span as the highlighter drew it: the program's words, not yet checked. `from` and
/// `to` are 0-based UTF-8 byte offsets, `to` exclusive.
struct RawSpan: Decodable, Equatable {
    var from: Int
    var to: Int
    var kind: String
}

/// A colour for one style role on a light page and a dark one, as the theme drew it.
struct RawSwatch: Decodable, Equatable {
    var role: String
    var light: String
    var dark: String
}

/// A suggestion as the engine sent it.
struct RawOption: Decodable, Equatable {
    var kind: String
    var label: String
    var detail: String
}

/// What can be typed at a caret. `from` is the UTF-8 byte offset where the word being
/// typed starts, nil where nothing completes.
struct RawCompletions: Equatable {
    var from: Int?
    var options: [RawOption]
}

/// What the style engine (goat_engine.h, `goat_style_*`) reports.
enum StyleMessage: Equatable {
    case ready
    case theme([RawSwatch])
    case themeFailed(String)
    case spans(ticket: UInt64, spans: [RawSpan])
    case completions(ticket: UInt64, found: RawCompletions)
    case failed(String)

    static let maxBodyBytes = 8 * 1024 * 1024

    /// Anything oversized, malformed or unrecognized decodes to nil.
    static func decode(_ json: String) -> StyleMessage? {
        guard json.utf8.count <= maxBodyBytes else { return nil }
        return try? JSONDecoder().decode(StyleMessage.self, from: Data(json.utf8))
    }
}

extension StyleMessage: Decodable {
    private enum Keys: String, CodingKey {
        case type, ticket, spans, swatches, message, from, options
    }

    init(from decoder: Decoder) throws {
        let values = try decoder.container(keyedBy: Keys.self)
        switch try values.decode(String.self, forKey: .type) {
        case "ready":
            self = .ready
        case "theme":
            self = .theme(try values.decode([RawSwatch].self, forKey: .swatches))
        case "theme_failed":
            self = .themeFailed(try values.decode(String.self, forKey: .message))
        case "spans":
            self = .spans(
                ticket: try values.decode(UInt64.self, forKey: .ticket),
                spans: try values.decode([RawSpan].self, forKey: .spans))
        case "completions":
            self = .completions(
                ticket: try values.decode(UInt64.self, forKey: .ticket),
                found: RawCompletions(
                    from: try values.decodeIfPresent(Int.self, forKey: .from),
                    options: try values.decode([RawOption].self, forKey: .options)))
        case "failed":
            self = .failed(try values.decode(String.self, forKey: .message))
        case let other:
            throw DecodingError.dataCorruptedError(
                forKey: .type, in: values, debugDescription: "unknown message type \(other)")
        }
    }
}
