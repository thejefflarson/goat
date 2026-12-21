import Foundation

/// A problem the checker reported, placed in the text: what the "Problems" rotor lists and
/// what a row of the problems panel moves the caret to.
struct Problem: Equatable {
    var range: NSRange
    var label: String
}

extension Array where Element == Problem {
    /// The problems of `diagnostics` that have a place in `text`, in reading order.
    init(_ diagnostics: [Diagnostic], in text: String) {
        self = diagnostics.compactMap { diagnostic in
            diagnostic.range(in: text).map { range in
                Problem(
                    range: range,
                    label: diagnostic.line > 0
                        ? "\(diagnostic.line):\(diagnostic.column): \(diagnostic.message)" : diagnostic.message)
            }
        }
        .sorted { $0.range.location < $1.range.location }
    }

    /// The problem the "Problems" rotor lands on next, moving `forward` or back from `current`
    /// (the range of the rotor's last item, or the caret): the one after it, the one before it,
    /// and none past either end.
    func rotorStep(from current: NSRange?, forward: Bool) -> Problem? {
        let sorted = self.sorted { $0.range.location < $1.range.location }
        guard let current else { return forward ? sorted.first : sorted.last }
        return forward
            ? sorted.first { $0.range.location > current.location }
            : sorted.last { $0.range.location < current.location }
    }
}
