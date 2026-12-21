import CoreGraphics
import Foundation
import GoatCanvas

/// The style roles the editor paints, as `editor/theme.goat` names them.
enum StyleRole: String, CaseIterable, Hashable {
    case keyword, literal, number, string, comment, tag
}

/// A colour as red, green and blue in 0...1.
struct RGB: Equatable {
    var red: Double
    var green: Double
    var blue: Double

    init(red: Double, green: Double, blue: Double) {
        (self.red, self.green, self.blue) = (red, green, blue)
    }

    /// `#rrggbb`.
    init(hex code: UInt32) {
        self.init(
            red: Double(code >> 16 & 0xff) / 255, green: Double(code >> 8 & 0xff) / 255,
            blue: Double(code & 0xff) / 255)
    }

    /// The opaque colour `text` names, or nil when it names none.
    init?(parsing text: String) {
        guard let color = Color.parse(text), color.alpha == 1, let parts = color.components, parts.count >= 3
        else { return nil }
        self.init(red: Double(parts[0]), green: Double(parts[1]), blue: Double(parts[2]))
    }

    /// WCAG 2.x relative luminance.
    var luminance: Double {
        func linear(_ channel: Double) -> Double {
            channel <= 0.03928 ? channel / 12.92 : pow((channel + 0.055) / 1.055, 2.4)
        }
        return 0.2126 * linear(red) + 0.7152 * linear(green) + 0.0722 * linear(blue)
    }

    func contrast(with other: RGB) -> Double {
        let (high, low) = (max(luminance, other.luminance), min(luminance, other.luminance))
        return (high + 0.05) / (low + 0.05)
    }
}

enum Scheme: String, CaseIterable {
    case light, dark
}

/// The colours of the editor's style roles on a light page and a dark one. The theme
/// program says what they are; the host decides how to paint them.
struct Theme: Equatable {
    var palettes: [Scheme: [StyleRole: RGB]]

    subscript(scheme: Scheme, role: StyleRole) -> RGB {
        get { palettes[scheme]?[role] ?? Self.standard.palettes[scheme]![role]! }
        set { palettes[scheme, default: [:]][role] = newValue }
    }

    /// What the editor paints before the theme program has answered, and what a role falls
    /// back to when the theme leaves it out or gives it a colour the host drops. It is the
    /// colours of `editor/theme.goat`.
    static let standard = Theme(palettes: [
        .light: [
            .keyword: RGB(hex: 0x4a2fb8), .literal: RGB(hex: 0x095a80), .number: RGB(hex: 0x095a80),
            .string: RGB(hex: 0x14602b), .comment: RGB(hex: 0x505058), .tag: RGB(hex: 0x80400a),
        ],
        .dark: [
            .keyword: RGB(hex: 0xb4a3ff), .literal: RGB(hex: 0x7dd3fc), .number: RGB(hex: 0x7dd3fc),
            .string: RGB(hex: 0x7ee787), .comment: RGB(hex: 0xb8b8c4), .tag: RGB(hex: 0xffb870),
        ],
    ])

    /// What code sits on, by colour scheme: the page and the selection. The same surfaces
    /// the web editor checks.
    static let surfaces: [Scheme: [String: RGB]] = [
        .light: ["panel": RGB(hex: 0xffffff), "selection": RGB(hex: 0xc9c9ce)],
        .dark: ["panel": RGB(hex: 0x222226), "selection": RGB(hex: 0x3d3d5c)],
    ]

    /// WCAG AA for text.
    static let minimumContrast = 4.5

    private static let maxColorLength = 32

    enum Outcome: Equatable {
        case accepted(Theme, notes: [String])
        case rejected(String)
    }

    /// The theme the program's swatches describe. A swatch for a role that does not exist is
    /// dropped, and so is one colour that is not an allowed colour the host can read; that
    /// role then keeps its default in that palette. A colour that is hard to read on the
    /// editor's background rejects the whole theme.
    static func accept(_ swatches: [RawSwatch]) -> Outcome {
        var theme = Theme.standard
        var written: [String: String] = [:]
        var notes: [String] = []
        for swatch in swatches {
            guard let role = StyleRole(rawValue: swatch.role) else { continue }
            for (scheme, color) in [(Scheme.light, swatch.light), (.dark, swatch.dark)] {
                guard let rgb = allowed(color) else {
                    notes.append(
                        "Ignored the \(scheme.rawValue) \(role.rawValue) colour \"\(color.prefix(maxColorLength))\": "
                            + "use a name like \"purple\" or a code like \"#4a2fb8\".")
                    continue
                }
                theme[scheme, role] = rgb
                written["\(scheme.rawValue) \(role.rawValue)"] = color
            }
        }
        var problems: [String] = []
        for scheme in Scheme.allCases {
            for role in StyleRole.allCases {
                let worst = surfaces[scheme]!.sorted { $0.key < $1.key }.lazy
                    .map { ($0.key, theme[scheme, role].contrast(with: $0.value)) }
                    .first { $0.1 < minimumContrast }
                guard let (surface, ratio) = worst else { continue }
                let wording = written["\(scheme.rawValue) \(role.rawValue)"] ?? role.rawValue
                problems.append(
                    "The \(scheme.rawValue) \(role.rawValue) colour \"\(wording)\" is hard to read on the "
                        + "\(surface) (\(String(format: "%.1f", ratio)) to 1; it needs \(minimumContrast) to 1). "
                        + "Try a \(scheme == .light ? "darker" : "lighter") one.")
            }
        }
        guard problems.isEmpty else {
            return .rejected((problems + ["Your last theme is still in use."]).joined(separator: "\n"))
        }
        return .accepted(theme, notes: notes)
    }

    /// The program's words are untrusted: only a short name or code is read as a colour.
    private static func allowed(_ text: String) -> RGB? {
        let word = CharacterSet(charactersIn: "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789#")
        guard (1...maxColorLength).contains(text.utf8.count),
            text.unicodeScalars.allSatisfy(word.contains)
        else { return nil }
        return RGB(parsing: text)
    }
}
