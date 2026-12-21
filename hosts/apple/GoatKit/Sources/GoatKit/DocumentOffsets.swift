import Foundation

/// A single edit turning one text into another: `from..<to` of the old text
/// becomes `length` units of the new text starting at `from`. Every position is a
/// UTF-16 code unit, the unit of `NSRange`.
struct UnitEdit: Equatable {
    var from: Int
    var to: Int
    var length: Int
}

enum DocumentOffsets {
    private static func isHigh(_ unit: UInt16) -> Bool { unit & 0xFC00 == 0xD800 }
    private static func isLow(_ unit: UInt16) -> Bool { unit & 0xFC00 == 0xDC00 }

    /// The bytes UTF-8 takes for `units[start..<end]`. A lone surrogate counts as the
    /// three bytes of U+FFFD, as `String` writes it.
    static func utf8Length(_ units: [UInt16], end: Int? = nil, start: Int = 0) -> Int {
        let end = min(end ?? units.count, units.count)
        var bytes = 0
        var i = start
        while i < end {
            let unit = units[i]
            if unit < 0x80 {
                bytes += 1
            } else if unit < 0x800 {
                bytes += 2
            } else if isHigh(unit), i + 1 < end, isLow(units[i + 1]) {
                bytes += 4
                i += 1
            } else {
                bytes += 3
            }
            i += 1
        }
        return bytes
    }

    /// The UTF-16 offset of byte `target`: a position inside a character moves on to
    /// its end, and one past the end is clamped to it.
    static func unitsAt(_ units: [UInt16], bytes target: Int) -> Int {
        var bytes = 0
        var i = 0
        while i < units.count, bytes < target {
            let unit = units[i]
            if unit < 0x80 {
                bytes += 1
            } else if unit < 0x800 {
                bytes += 2
            } else if isHigh(unit), i + 1 < units.count, isLow(units[i + 1]) {
                bytes += 4
                i += 1
            } else {
                bytes += 3
            }
            i += 1
        }
        return i
    }

    /// The smallest single edit that turns `before` into `after`: they are compared
    /// from both ends, so only the stretch between the text they share is replaced.
    static func editBetween(_ before: [UInt16], _ after: [UInt16]) -> UnitEdit {
        let shortest = min(before.count, after.count)
        var from = 0
        while from < shortest, before[from] == after[from] { from += 1 }
        let room = shortest - from
        var tail = 0
        while tail < room, before[before.count - 1 - tail] == after[after.count - 1 - tail] { tail += 1 }
        return UnitEdit(from: from, to: before.count - tail, length: after.count - tail - from)
    }

    /// `edit`, widened so that neither end falls inside a surrogate pair: a cut inside
    /// a character has no byte offset.
    static func whole(_ edit: UnitEdit, in before: [UInt16]) -> UnitEdit {
        func inside(_ at: Int) -> Bool {
            at > 0 && at < before.count && isHigh(before[at - 1]) && isLow(before[at])
        }
        let front = inside(edit.from) ? 1 : 0
        let back = inside(edit.to) ? 1 : 0
        return UnitEdit(from: edit.from - front, to: edit.to + back, length: edit.length + front + back)
    }
}
