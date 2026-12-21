import SwiftUI

#if os(macOS)
import AppKit
#else
import UIKit
#endif

extension Theme {
    /// The colour of `role`, which follows the appearance the text is drawn in.
    func color(_ role: StyleRole) -> PlatformColor {
        let (light, dark) = (self[.light, role], self[.dark, role])
        #if os(macOS)
        return NSColor(name: nil) { appearance in
            let isDark = appearance.bestMatch(from: [.darkAqua, .aqua]) == .darkAqua
            return (isDark ? dark : light).platformColor
        }
        #else
        return UIColor { traits in (traits.userInterfaceStyle == .dark ? dark : light).platformColor }
        #endif
    }
}

extension RGB {
    fileprivate var platformColor: PlatformColor {
        PlatformColor(red: red, green: green, blue: blue, alpha: 1)
    }
}

/// Shows syntax colours as rendering attributes of the text layout: they colour the glyphs and
/// leave the text storage alone, so nothing is edited and nothing registers with an undo
/// manager. AppKit's TextKit 1 calls them temporary attributes of the layout manager; UIKit has
/// only TextKit 2's rendering attributes.
struct StylePainter {
    private var painted: (ranges: [StyledRange], theme: Theme, length: Int)?

    private func colors(_ theme: Theme) -> [StyleRole: PlatformColor] {
        Dictionary(uniqueKeysWithValues: StyleRole.allCases.map { ($0, theme.color($0)) })
    }

    private func isCurrent(_ ranges: [StyledRange], _ theme: Theme, _ length: Int) -> Bool {
        guard let painted else { return false }
        return painted.ranges == ranges && painted.theme == theme && painted.length == length
    }

    #if os(macOS)
    /// Paints `ranges` in the colours of `theme`, unless it has just painted exactly that over a
    /// text of this length. `ranges` that run past the text are dropped.
    mutating func paint(_ ranges: [StyledRange], theme: Theme, in layout: NSLayoutManager, length: Int) {
        if isCurrent(ranges, theme, length) { return }
        painted = (ranges, theme, length)
        layout.removeTemporaryAttribute(.foregroundColor, forCharacterRange: NSRange(location: 0, length: length))
        let colors = colors(theme)
        for styled in ranges where NSMaxRange(styled.range) <= length {
            layout.addTemporaryAttribute(.foregroundColor, value: colors[styled.role]!, forCharacterRange: styled.range)
        }
    }
    #else
    mutating func paint(_ ranges: [StyledRange], theme: Theme, in layout: NSTextLayoutManager, length: Int) {
        if isCurrent(ranges, theme, length) { return }
        painted = (ranges, theme, length)
        let content = layout.textContentManager
        let colors = colors(theme)
        layout.removeRenderingAttribute(.foregroundColor, for: layout.documentRange)
        for styled in ranges where NSMaxRange(styled.range) <= length {
            guard let content, let start = content.location(content.documentRange.location, offsetBy: styled.range.location),
                let end = content.location(start, offsetBy: styled.range.length),
                let range = NSTextRange(location: start, end: end)
            else { continue }
            layout.addRenderingAttribute(.foregroundColor, value: colors[styled.role]!, for: range)
        }
    }
    #endif
}
