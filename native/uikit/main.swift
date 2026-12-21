import UIKit

if let options = Headless.options(CommandLine.arguments) {
    Headless.run(options)
}
exit(UIApplicationMain(CommandLine.argc, CommandLine.unsafeArgv, nil, NSStringFromClass(AppDelegate.self)))
