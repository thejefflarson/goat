import UIKit

/// The canvas: draws the latest picture scaled to fit and centered, and turns
/// touches and a hardware keyboard into goat events.
final class CanvasView: UIView {
    var link: Link?
    var shapes: [Shape] = [] {
        didSet { setNeedsDisplay() }
    }
    /// What a stopped program said, drawn over the picture.
    var message: String? {
        didSet { setNeedsDisplay() }
    }

    override var canBecomeFirstResponder: Bool { true }

    /// Where the picture sits in the view.
    private var fit: (scale: CGFloat, origin: CGPoint) {
        let scale = min(bounds.width / Painter.size.width, bounds.height / Painter.size.height)
        return (
            scale,
            CGPoint(
                x: (bounds.width - Painter.size.width * scale) / 2,
                y: (bounds.height - Painter.size.height * scale) / 2)
        )
    }

    override func draw(_ rect: CGRect) {
        guard let context = UIGraphicsGetCurrentContext() else { return }
        UIColor.systemBackground.setFill()
        context.fill(bounds)
        let (scale, origin) = fit
        context.saveGState()
        context.translateBy(x: origin.x, y: origin.y)
        context.scaleBy(x: scale, y: scale)
        context.setFillColor(UIColor.white.cgColor)
        context.fill(CGRect(origin: .zero, size: Painter.size))
        context.clip(to: CGRect(origin: .zero, size: Painter.size))
        Painter.paint(shapes, in: context)
        context.restoreGState()
        if let message { drawBanner(message, in: context) }
    }

    private func drawBanner(_ message: String, in context: CGContext) {
        let style = NSMutableParagraphStyle()
        style.lineBreakMode = .byWordWrapping
        let attributes: [NSAttributedString.Key: Any] = [
            .font: UIFont.monospacedSystemFont(ofSize: 12, weight: .regular),
            .foregroundColor: UIColor.white,
            .paragraphStyle: style,
        ]
        let width = bounds.width - 24
        let text = NSAttributedString(string: message, attributes: attributes)
        let height = ceil(text.boundingRect(with: CGSize(width: width, height: .greatestFiniteMagnitude), options: .usesLineFragmentOrigin, context: nil).height)
        let banner = CGRect(x: 0, y: max(0, bounds.height - height - 24), width: bounds.width, height: min(bounds.height, height + 24))
        context.setFillColor(red: 0.6, green: 0.1, blue: 0.1, alpha: 0.95)
        context.fill(banner)
        text.draw(in: banner.insetBy(dx: 12, dy: 12))
    }

    // MARK: Keyboard

    override func pressesBegan(_ presses: Set<UIPress>, with event: UIPressesEvent?) {
        forward(presses, down: true) { super.pressesBegan(presses, with: event) }
    }

    override func pressesEnded(_ presses: Set<UIPress>, with event: UIPressesEvent?) {
        forward(presses, down: false) { super.pressesEnded(presses, with: event) }
    }

    override func pressesCancelled(_ presses: Set<UIPress>, with event: UIPressesEvent?) {
        forward(presses, down: false) { super.pressesCancelled(presses, with: event) }
    }

    /// Sends the keys goat knows and hands the rest to UIKit.
    private func forward(_ presses: Set<UIPress>, down: Bool, otherwise passOn: () -> Void) {
        let named = presses.compactMap { press in press.key.flatMap(Self.keyName).map { ($0, press) } }
        for (name, _) in named { link?.key(name, down: down) }
        if named.count < presses.count { passOn() }
    }

    /// The browser's `KeyboardEvent.key` text for a key, which is what goat's
    /// event constructors decode.
    static func keyName(_ key: UIKey) -> String? {
        switch key.keyCode {
        case .keyboardLeftArrow: return "ArrowLeft"
        case .keyboardRightArrow: return "ArrowRight"
        case .keyboardDownArrow: return "ArrowDown"
        case .keyboardUpArrow: return "ArrowUp"
        case .keyboardReturnOrEnter, .keypadEnter: return "Enter"
        case .keyboardTab: return "Tab"
        case .keyboardDeleteOrBackspace: return "Backspace"
        case .keyboardEscape: return "Escape"
        default:
            let text = key.characters
            guard !text.isEmpty, !text.unicodeScalars.contains(where: { $0.value < 0x20 || (0xF700...0xF8FF).contains($0.value) })
            else { return nil }
            return text
        }
    }

    // MARK: Touch

    override func touchesBegan(_ touches: Set<UITouch>, with event: UIEvent?) {
        becomeFirstResponder()
        send(.down, touches)
    }

    override func touchesMoved(_ touches: Set<UITouch>, with event: UIEvent?) { send(.move, touches) }
    override func touchesEnded(_ touches: Set<UITouch>, with event: UIEvent?) { send(.up, touches) }
    override func touchesCancelled(_ touches: Set<UITouch>, with event: UIEvent?) { send(.up, touches) }

    private func send(_ kind: Link.Pointer, _ touches: Set<UITouch>) {
        guard let touch = touches.first else { return }
        let point = touch.location(in: self)
        let (scale, origin) = fit
        link?.pointer(kind, x: (point.x - origin.x) / scale, y: (point.y - origin.y) / scale)
    }
}

final class CanvasViewController: UIViewController {
    let canvas = CanvasView()

    override func loadView() { view = canvas }

    override func viewDidAppear(_ animated: Bool) {
        super.viewDidAppear(animated)
        canvas.becomeFirstResponder()
    }
}

final class AppDelegate: UIResponder, UIApplicationDelegate {
    func application(
        _ application: UIApplication, configurationForConnecting connectingSceneSession: UISceneSession,
        options: UIScene.ConnectionOptions
    ) -> UISceneConfiguration {
        let configuration = UISceneConfiguration(name: "Default", sessionRole: connectingSceneSession.role)
        configuration.delegateClass = SceneDelegate.self
        return configuration
    }
}

final class SceneDelegate: UIResponder, UIWindowSceneDelegate {
    var window: UIWindow?
    private let link = Link()
    /// A `--headless` run still to be started, in place of the window's program.
    private var headless = Headless.options(CommandLine.arguments)

    func scene(_ scene: UIScene, willConnectTo session: UISceneSession, options connectionOptions: UIScene.ConnectionOptions) {
        guard let windowScene = scene as? UIWindowScene else { return }
        let controller = CanvasViewController()
        let canvas = controller.canvas
        canvas.link = link
        let window = UIWindow(windowScene: windowScene)
        window.rootViewController = controller
        window.makeKeyAndVisible()
        self.window = window
        guard headless == nil else { return }

        link.onPicture = { shapes in
            DispatchQueue.main.async { canvas.shapes = shapes }
        }
        let stop = { (message: String) in
            FileHandle.standardError.write(Data("goat: \(message)\n".utf8))
            DispatchQueue.main.async { canvas.message = message }
        }
        link.onStopped = { message in stop(message) }
        link.onBadFrame = { message in stop("the picture could not be drawn: \(message)") }
        link.start()
    }

    /// `--headless` starts here, not in `main`: a process that exits before iOS
    /// has finished opening it makes the launch itself fail.
    func sceneDidBecomeActive(_ scene: UIScene) {
        guard let options = headless else { return }
        headless = nil
        Headless.start(options, link)
    }
}
