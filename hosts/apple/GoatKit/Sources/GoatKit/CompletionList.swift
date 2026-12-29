import SwiftUI

#if os(macOS)
import AppKit
#else
import UIKit
#endif

/// The colours of one row: a keyword or a tag takes its token colour, and increased
/// contrast drops every colour but the label's own.
private func nameColor(_ kind: OptionKind, theme: Theme, plain: PlatformColor, highContrast: Bool) -> PlatformColor {
    switch kind {
    case .keyword where !highContrast: theme.color(.keyword)
    case .tag where !highContrast: theme.color(.tag)
    default: plain
    }
}

#if os(macOS)
private final class CompletionRow: NSTableRowView {
    /// The text view keeps the focus, so the table never would draw its selection as active.
    override var isEmphasized: Bool {
        get { true }
        set {}
    }
}

/// The popup: a list of rows, or one line of text. It never takes the keyboard from the
/// text view.
final class CompletionList: NSView, NSTableViewDataSource, NSTableViewDelegate {
    static let rowHeight: CGFloat = 22
    private static let font = NSFont.monospacedSystemFont(ofSize: 13, weight: .regular)

    private let table = NSTableView()
    private let scroll = NSScrollView()
    private let note = NSTextField(labelWithString: "")
    private var popup = CompletionPopup()
    private var theme = Theme.standard
    var onChoose: ((Int) -> Void)?
    /// The editor scrolled or changed size, so the popup belongs somewhere else.
    var onMove: (() -> Void)?

    override var isFlipped: Bool { true }

    private var highContrast: Bool { NSWorkspace.shared.accessibilityDisplayShouldIncreaseContrast }

    init() {
        super.init(frame: .zero)
        wantsLayer = true
        let column = NSTableColumn(identifier: NSUserInterfaceItemIdentifier("suggestion"))
        column.resizingMask = .autoresizingMask
        table.addTableColumn(column)
        table.columnAutoresizingStyle = .uniformColumnAutoresizingStyle
        table.headerView = nil
        table.style = .plain
        table.intercellSpacing = .zero
        table.rowHeight = Self.rowHeight
        table.backgroundColor = .clear
        table.refusesFirstResponder = true
        table.allowsEmptySelection = true
        table.dataSource = self
        table.delegate = self
        table.target = self
        table.action = #selector(chosen)
        table.setAccessibilityLabel("suggestions")
        scroll.documentView = table
        scroll.hasVerticalScroller = true
        scroll.autohidesScrollers = true
        scroll.drawsBackground = false
        scroll.autoresizingMask = [.width, .height]
        note.autoresizingMask = [.width]
        addSubview(scroll)
        addSubview(note)
    }

    required init?(coder: NSCoder) { nil }

    override func viewDidMoveToSuperview() {
        super.viewDidMoveToSuperview()
        NotificationCenter.default.removeObserver(self)
        guard let editor = superview as? NSScrollView else { return }
        editor.contentView.postsBoundsChangedNotifications = true
        editor.postsFrameChangedNotifications = true
        NotificationCenter.default.addObserver(
            self, selector: #selector(moved), name: NSView.boundsDidChangeNotification, object: editor.contentView)
        NotificationCenter.default.addObserver(
            self, selector: #selector(moved), name: NSView.frameDidChangeNotification, object: editor)
    }

    @objc private func moved() { onMove?() }

    override var wantsUpdateLayer: Bool { true }

    override func updateLayer() {
        layer?.backgroundColor = NSColor.textBackgroundColor.cgColor
        layer?.borderColor = (highContrast ? NSColor.labelColor : NSColor.separatorColor).cgColor
        layer?.borderWidth = highContrast ? 2 : 1
        layer?.cornerRadius = 6
        layer?.masksToBounds = true
    }

    override func resetCursorRects() { addCursorRect(bounds, cursor: .arrow) }

    func show(_ popup: CompletionPopup, theme: Theme) {
        let listed = popup.phase == .list
        let changed = popup.options != self.popup.options || theme != self.theme
        self.popup = popup
        self.theme = theme
        scroll.isHidden = !listed
        note.isHidden = listed
        note.stringValue = popup.note
        note.font = Self.font
        if changed { table.reloadData() }
        if listed {
            table.selectRowIndexes([popup.active], byExtendingSelection: false)
            table.enumerateAvailableRowViews { [weak self] _, row in self?.colour(row: row) }
        }
        needsDisplay = true
    }

    /// The size the popup would take with room for all of it.
    var naturalSize: CGSize {
        let attributes: [NSAttributedString.Key: Any] = [.font: Self.font]
        let em = ("0" as NSString).size(withAttributes: attributes).width
        let widest = popup.phase == .note
            ? (popup.note as NSString).size(withAttributes: attributes).width
            : popup.options.map {
                (($0.label + "  " + $0.detail) as NSString).size(withAttributes: attributes).width
            }.max() ?? 0
        let width = max(24 * em, min(ceil(widest) + 32, 60 * em))
        let rows = popup.phase == .note ? 1 : min(popup.options.count, CompletionPopup.maxRows)
        return CGSize(width: width, height: CGFloat(rows) * Self.rowHeight + 4)
    }

    override func layout() {
        super.layout()
        scroll.frame = bounds.insetBy(dx: 2, dy: 2)
        note.frame = CGRect(x: 8, y: 4, width: max(0, bounds.width - 16), height: Self.rowHeight - 4)
        table.sizeLastColumnToFit()
        if popup.phase == .list { table.scrollRowToVisible(popup.active) }
    }

    @objc private func chosen() {
        if table.clickedRow >= 0 { onChoose?(table.clickedRow) }
    }

    func numberOfRows(in tableView: NSTableView) -> Int { popup.options.count }

    func tableView(_ tableView: NSTableView, rowViewForRow row: Int) -> NSTableRowView? { CompletionRow() }

    func tableView(_ tableView: NSTableView, viewFor tableColumn: NSTableColumn?, row: Int) -> NSView? {
        let option = popup.options[row]
        let label = NSTextField(labelWithString: option.label)
        let detail = NSTextField(labelWithString: option.detail)
        label.font = Self.font
        detail.font = Self.font
        detail.lineBreakMode = .byTruncatingTail
        detail.alignment = .right
        label.setContentCompressionResistancePriority(.required, for: .horizontal)
        detail.setContentCompressionResistancePriority(.defaultLow, for: .horizontal)
        let stack = NSStackView(views: [label, detail])
        stack.distribution = .fill
        stack.spacing = 12
        stack.edgeInsets = NSEdgeInsets(top: 0, left: 6, bottom: 0, right: 6)
        // The detail takes what is left, so that it ends at the right edge.
        detail.setContentHuggingPriority(NSLayoutConstraint.Priority(1), for: .horizontal)
        return stack
    }

    func tableView(_ tableView: NSTableView, didAdd rowView: NSTableRowView, forRow row: Int) {
        colour(row: row)
    }

    private func colour(row: Int) {
        guard popup.options.indices.contains(row),
            let stack = table.view(atColumn: 0, row: row, makeIfNecessary: false) as? NSStackView
        else { return }
        let fields = stack.views.compactMap { $0 as? NSTextField }
        guard fields.count == 2 else { return }
        if row == popup.active {
            fields.forEach { $0.textColor = .alternateSelectedControlTextColor }
        } else {
            fields[0].textColor = nameColor(
                popup.options[row].kind, theme: theme, plain: .labelColor, highContrast: highContrast)
            fields[1].textColor = highContrast ? .labelColor : theme.color(.comment)
        }
    }
}
#else
private final class CompletionCell: UITableViewCell {
    /// The web popup's accent and the colour of its text, on a light page and a dark one.
    private static let accent = UIColor { traits in
        traits.userInterfaceStyle == .dark
            ? UIColor(red: 0x9b / 255, green: 0x86 / 255, blue: 1, alpha: 1)
            : UIColor(red: 0x5b / 255, green: 0x3f / 255, blue: 0xd1 / 255, alpha: 1)
    }
    private static let onAccent = UIColor { traits in
        traits.userInterfaceStyle == .dark
            ? UIColor(red: 0x17 / 255, green: 0x17 / 255, blue: 0x1a / 255, alpha: 1) : .white
    }

    private let name = UILabel()
    private let detail = UILabel()
    private let stack = UIStackView()

    override init(style: UITableViewCell.CellStyle, reuseIdentifier: String?) {
        super.init(style: style, reuseIdentifier: reuseIdentifier)
        for label in [name, detail] {
            label.font = CompletionList.font
            label.adjustsFontForContentSizeCategory = true
        }
        detail.lineBreakMode = .byTruncatingTail
        name.setContentCompressionResistancePriority(.required, for: .horizontal)
        stack.addArrangedSubview(name)
        stack.addArrangedSubview(detail)
        stack.spacing = 12
        stack.translatesAutoresizingMaskIntoConstraints = false
        contentView.addSubview(stack)
        NSLayoutConstraint.activate([
            stack.leadingAnchor.constraint(equalTo: contentView.leadingAnchor, constant: 10),
            stack.trailingAnchor.constraint(equalTo: contentView.trailingAnchor, constant: -10),
            stack.centerYAnchor.constraint(equalTo: contentView.centerYAnchor),
        ])
        isAccessibilityElement = true
        // The table resets a cell's selection, so the active row is painted, not selected.
        selectionStyle = .none
    }

    required init?(coder: NSCoder) { nil }

    func show(_ option: CompletionOption, active: Bool, theme: Theme) {
        let highContrast = traitCollection.accessibilityContrast == .high
        let stacked = traitCollection.preferredContentSizeCategory.isAccessibilityCategory
        stack.axis = stacked ? .vertical : .horizontal
        stack.spacing = stacked ? 0 : 12
        detail.textAlignment = stacked ? .natural : .right
        name.text = option.label
        detail.text = option.detail
        detail.isHidden = option.detail.isEmpty
        backgroundColor = active ? Self.accent : .clear
        name.textColor = active
            ? Self.onAccent : nameColor(option.kind, theme: theme, plain: .label, highContrast: highContrast)
        detail.textColor = active ? Self.onAccent : highContrast ? .label : theme.color(.comment)
        accessibilityLabel = option.detail.isEmpty ? option.label : "\(option.label), \(option.detail)"
        accessibilityTraits = active ? [.button, .selected] : .button
    }
}

/// The popup: a list of rows, or one line of text. Touching it never takes the keyboard
/// from the text view.
final class CompletionList: UIView, UITableViewDataSource, UITableViewDelegate {
    static var font: UIFont {
        UIFontMetrics(forTextStyle: .body).scaledFont(for: .monospacedSystemFont(ofSize: 15, weight: .regular))
    }

    private let table = UITableView(frame: .zero, style: .plain)
    private let note = UILabel()
    private var popup = CompletionPopup()
    private var theme = Theme.standard
    var onChoose: ((Int) -> Void)?
    /// The keyboard moved, so the popup belongs somewhere else.
    var onMove: (() -> Void)?

    private var stacked: Bool { traitCollection.preferredContentSizeCategory.isAccessibilityCategory }

    /// At least the height of a finger.
    var rowHeight: CGFloat { max(44, ceil(Self.font.lineHeight * (stacked ? 2 : 1)) + 12) }

    init() {
        super.init(frame: .zero)
        backgroundColor = .secondarySystemBackground
        layer.cornerRadius = 8
        layer.masksToBounds = true
        table.dataSource = self
        table.delegate = self
        table.register(CompletionCell.self, forCellReuseIdentifier: "suggestion")
        table.backgroundColor = .clear
        table.separatorStyle = .none
        table.accessibilityLabel = "suggestions"
        table.accessibilityIdentifier = "suggestions"
        note.numberOfLines = 0
        note.adjustsFontForContentSizeCategory = true
        addSubview(table)
        addSubview(note)
        NotificationCenter.default.addObserver(
            self, selector: #selector(restyle), name: UIContentSizeCategory.didChangeNotification, object: nil)
        NotificationCenter.default.addObserver(
            self, selector: #selector(moved), name: UIResponder.keyboardDidChangeFrameNotification, object: nil)
    }

    @objc private func moved() { onMove?() }

    required init?(coder: NSCoder) { nil }

    @objc private func restyle() {
        table.reloadData()
        superview?.setNeedsLayout()
    }

    func show(_ popup: CompletionPopup, theme: Theme) {
        self.popup = popup
        self.theme = theme
        let listed = popup.phase == .list
        table.isHidden = !listed
        note.isHidden = listed
        note.font = Self.font
        note.text = popup.note
        let highContrast = traitCollection.accessibilityContrast == .high
        layer.borderWidth = highContrast ? 2 : 1
        layer.borderColor = (highContrast ? UIColor.label : UIColor.separator)
            .resolvedColor(with: traitCollection).cgColor
        table.rowHeight = rowHeight
        table.reloadData()
        setNeedsLayout()
    }

    /// The size the popup would take with room for all of it.
    var naturalSize: CGSize {
        let attributes: [NSAttributedString.Key: Any] = [.font: Self.font]
        func width(_ text: String) -> CGFloat { (text as NSString).size(withAttributes: attributes).width }
        let widest = popup.phase == .note
            ? width(popup.note)
            : popup.options.map { stacked ? max(width($0.label), width($0.detail)) : width($0.label + "  " + $0.detail) }
                .max() ?? 0
        let rows = popup.phase == .note ? 1 : min(popup.options.count, CompletionPopup.maxRows)
        return CGSize(
            width: max(24 * width("0"), min(ceil(widest) + 36, 60 * width("0"))),
            height: CGFloat(rows) * rowHeight)
    }

    override func layoutSubviews() {
        super.layoutSubviews()
        table.frame = bounds
        note.frame = bounds.insetBy(dx: 10, dy: 4)
        if popup.phase == .list, popup.options.indices.contains(popup.active) {
            table.layoutIfNeeded()
            table.scrollToRow(at: IndexPath(row: popup.active, section: 0), at: .none, animated: false)
        }
    }

    func tableView(_ tableView: UITableView, numberOfRowsInSection section: Int) -> Int { popup.options.count }

    func tableView(_ tableView: UITableView, cellForRowAt indexPath: IndexPath) -> UITableViewCell {
        let cell = tableView.dequeueReusableCell(withIdentifier: "suggestion", for: indexPath)
        let active = indexPath.row == popup.active
        (cell as? CompletionCell)?.show(popup.options[indexPath.row], active: active, theme: theme)
        return cell
    }

    func tableView(_ tableView: UITableView, didSelectRowAt indexPath: IndexPath) { onChoose?(indexPath.row) }
}
#endif
