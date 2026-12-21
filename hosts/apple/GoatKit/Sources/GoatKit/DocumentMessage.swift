import Foundation

/// A `Doc` as the editor engine drew it: the program's words, not yet checked.
struct RawDoc: Decodable, Equatable {
    var rev: Int
    var text: String
    var anchor: Int
    var head: Int
    var canUndo: Bool
    var canRedo: Bool
}

/// A chord the document program handles and the words that name it.
struct RawBind: Decodable, Equatable {
    var chord: String
    var label: String
}

/// What the editor engine (goat_engine.h, `goat_editor_*`) reports.
enum DocumentMessage: Equatable {
    case ready
    case doc(ticket: UInt64, doc: RawDoc, binds: [RawBind])
    case failed(String)

    static let maxBodyBytes = 8 * 1024 * 1024

    /// Anything oversized, malformed or unrecognized decodes to nil.
    static func decode(_ json: String) -> DocumentMessage? {
        guard json.utf8.count <= maxBodyBytes else { return nil }
        return try? JSONDecoder().decode(DocumentMessage.self, from: Data(json.utf8))
    }
}

extension DocumentMessage: Decodable {
    private enum Keys: String, CodingKey {
        case type, ticket, rev, text, anchor, head, binds, message
        case canUndo = "can_undo"
        case canRedo = "can_redo"
    }

    init(from decoder: Decoder) throws {
        let values = try decoder.container(keyedBy: Keys.self)
        switch try values.decode(String.self, forKey: .type) {
        case "ready":
            self = .ready
        case "failed":
            self = .failed(try values.decode(String.self, forKey: .message))
        case "doc":
            let doc = RawDoc(
                rev: try values.decode(Int.self, forKey: .rev),
                text: try values.decode(String.self, forKey: .text),
                anchor: try values.decode(Int.self, forKey: .anchor),
                head: try values.decode(Int.self, forKey: .head),
                canUndo: try values.decode(Bool.self, forKey: .canUndo),
                canRedo: try values.decode(Bool.self, forKey: .canRedo))
            self = .doc(
                ticket: try values.decode(UInt64.self, forKey: .ticket), doc: doc,
                binds: try values.decode([RawBind].self, forKey: .binds))
        case let other:
            throw DecodingError.dataCorruptedError(
                forKey: .type, in: values, debugDescription: "unknown message type \(other)")
        }
    }
}
