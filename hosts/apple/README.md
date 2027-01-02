# goat for macOS and iOS

A SwiftUI app with two targets (`Goat-macOS`, `Goat-iOS`) sharing one codebase.
The editor, Run control, file open/save, problem list and canvas are native. Programs run in
this process on the goat engine (`engine/`, ADR 0043): it compiles to the Pulley interpreter,
so the app needs no JIT entitlement, and its frames are drawn with Core Graphics by the same
`GoatCanvas` renderer `goat build --native` embeds.

```
hosts/apple/
  App/GoatApp.swift      @main; a DocumentGroup of .goat files on macOS, the document browser on iOS
  App/DocumentBrowser.swift   iOS only: UIDocumentBrowserViewController that creates into local Documents
  GoatKit/               shared code; a SwiftPM package (for `swift test`) and, via project.yml,
                         a framework per platform
    (Sources/GoatCanvas: Frame, Painter and Color, the one renderer; `goat build --native`
     embeds the same files via goat_native::appkit)
    Engine.swift           owns the C engine; run/stop/key/pointer in, EngineMessages and frames out
    EngineMessage.swift    the engine -> app control messages (JSON), including `reloaded`
    FrameSlot.swift        the latest picture, handed from the engine's thread to the canvas view
    CanvasHostView.swift   NSView / UIView that draws the frames and forwards keys and pointer
    CodeEditor.swift       NSTextView / UITextView with smart quotes off, error highlights
    DocumentLink.swift     the text view's link to the document program (ADR 0047): tickets, prefix/suffix apply, restart
    DocumentOffsets.swift  UTF-16 <-> UTF-8 offsets and the smallest edit between two texts
    DocumentMessage.swift  the editor engine -> app messages (JSON): ready, doc, failed
    EditorEngine.swift     owns the C editor engine; the link's runner
    GoatUndoManager.swift  the UndoManager a text view hands the system while goat owns the document
    EditorCommand.swift    a Bind chord as a key; EditorCommands.swift: the macOS Edit menu section
    StyleLink.swift        the theme and the syntax spans (rendering attributes only); StyleEngine.swift: the C style engine's runner
    StyleAttributes.swift  paints spans as temporary attributes of the layout manager
    Theme.swift            the six style roles' colours, checked for contrast; ProblemRotor.swift: the "Problems" rotor
    CompletionPopup.swift  the popup's state (web/popup.ts); CompletionController.swift: when it asks
                           and what a key does; CompletionList.swift: the AppKit and UIKit lists
    EditorScreen.swift     editor + canvas + problems panel + toolbar
  Player/PlayerApp.swift  GoatPlayer-macOS: the engine and canvas without the editor, for exported apps
                         (also carries AppIcon.icns from native/appkit, the goat head)
  project.yml            XcodeGen spec; the .xcodeproj is generated, not committed
  scripts/stage-engine.sh builds engine/ (goat_apple) into Frameworks/GoatEngine.xcframework
  engine/                the native goat engine behind include/goat_engine.h (ADR 0043)
```

## Build

```sh
hosts/apple/scripts/stage-engine.sh       # cargo, 4 Apple targets; builds Frameworks/GoatEngine.xcframework
cd hosts/apple && xcodegen generate       # brew install xcodegen
xcodebuild -project Goat.xcodeproj -scheme Goat-macOS -destination 'platform=macOS' build
xcodebuild -project Goat.xcodeproj -scheme Goat-iOS -destination 'generic/platform=iOS' CODE_SIGNING_ALLOWED=NO build
# ^ CODE_SIGNING_ALLOWED=NO is valid for simulator and CI only; it must not be used for real-device or distribution builds.
swift test --package-path GoatKit
# the same tests plus the engine tests inside the sandbox; ad-hoc signing makes the entitlements apply
xcodebuild test -project Goat.xcodeproj -scheme GoatKitTests-macOS -destination 'platform=macOS' \
  CODE_SIGN_IDENTITY=- CODE_SIGNING_ALLOWED=YES ENABLE_USER_SCRIPT_SANDBOXING=NO
```

`stage-engine.sh` builds `goat_apple` in release for `aarch64`/`x86_64-apple-darwin` (joined with
`lipo` into one macOS slice), `aarch64-apple-ios` and `aarch64-apple-ios-sim`, with
`MACOSX_DEPLOYMENT_TARGET=13.0` and `IPHONEOS_DEPLOYMENT_TARGET=17.0`. Install the targets first
(`rustup target add` each). The iOS simulator slice is arm64 only. The xcframework's headers carry a
module map, so Swift writes `import GoatEngine`. `check-staged.sh` fails the app builds when the
xcframework is missing or older than `engine/src`, `engine/include` or `engine/Cargo.toml` (a change
in the compiler crates it depends on is not detected; rerun the script). SwiftPM has no
`GoatEngine` module, so `swift test` builds and tests only what does not need the engine
(`Engine.swift` and `EditorScreen.swift` are compiled out); everything that runs the engine is
tested under `xcodebuild test`.

`NativeEngineTests` drives the real `Engine`: the starter program's pixels land on the
canvas view, Stop ends a spinning program and Run works again, and a second Run
keeps the model (`reloaded kept`). `EngineLinkTests` checks the raw C seam. Under
`xcodebuild test` they run inside `GoatTestHost-macOS`, a windowless app with `Goat-macOS`'s
sandbox entitlements. An unsigned build is unsandboxed, so it cannot catch a missing one.

`UITests/EditorSmokeTests` (scheme `Goat-iOS`, `xcodebuild test` against an iOS simulator)
launches the Debug app with `-goat-ui-smoke`, which opens the editor on the starter program
without the document browser, taps Run, and waits for the canvas (identifier `canvas`) to
report the value `finished`.

`PlayModeTests` (same file) taps Play on iOS, expects the canvas to fill the window with the editor
gone, and leaves by the Close button and by swiping down. Play runs the program and shows only its
canvas on black; leaving keeps the program running, so the editor shows the same picture. macOS has
no Play button (its canvas already sits beside the editor).

`scripts/check-doc-types.sh` (run in CI after `xcodegen generate`) fails if the
document type, the exported UTI and `UTType.goatSource` stop naming the same identifier.

Both editor apps carry the icon exported apps get, taken by path from `native/appkit/AppIcon.icns`
(macOS) and `native/uikit/Assets.xcassets` (iOS). `scripts/check-app-icons.sh MAC_APP IOS_APP`,
which CI runs on the two built apps, fails if either lacks it or its `Info.plist` does not name it.
Both files are rendered from `native/icon/AppIcon.svg`; after editing it, run `native/icon/render.sh`.

## Signing

Builds are unsigned unless you opt in. `project.yml` includes `Local.xcconfig` in every
configuration, and `xcodegen generate` copies `Local.xcconfig.example` (empty team) to
`Local.xcconfig` when it is missing, so a fresh checkout and CI stay unsigned.

To sign with your own Apple Development team, set `DEVELOPMENT_TEAM` in `Local.xcconfig`
(gitignored, so the Team ID never reaches this public repo) and regenerate the project.
The Team ID is the **OU** of your Apple Development certificate, *not* the value shown in
parentheses in the certificate's name — read it with
`security find-certificate -c "Apple Development" -p | openssl x509 -noout -subject -nameopt multiline | grep organizationalUnit`.
Automatic signing then needs your Apple ID in Xcode (Settings > Accounts), and for a device
build a registered device; headless `xcodebuild` also needs `-allowProvisioningUpdates` the
first time. Pass `CODE_SIGNING_ALLOWED=NO` to build unsigned while a team is set.

## Creating documents on iOS

`DocumentGroup` cannot choose where a new document goes, and the browser it wraps
moves the new file through the Files import step. That step failed with
`com.apple.DocumentManager` error 1 (the Files service could not resolve a bookmark
for the item it had just moved), and with iCloud Drive as the default location it
stalled on unsynced items and left the browser ignoring **+**.

On iOS the app therefore hosts its own `UIDocumentBrowserViewController`
(`App/DocumentBrowser.swift`). **Create Document** writes `Untitled.goat` (or
`Untitled 2.goat`, and so on) into the app's local Documents folder, "On My iPhone",
through `LocalDocuments.create`, and hands the URL back with import mode `.none`, so
the browser opens the file where it is. Nothing touches ubiquity, so creating does
not wait on iCloud. A `UIDocument` subclass loads and autosaves the text, and the
editor is presented over the browser with a Done button. macOS keeps `DocumentGroup`.

The browser still opens documents in place (`LSSupportsOpeningDocumentsInPlace`,
guarded by `check-doc-types.sh`), so files picked from iCloud Drive or other
providers are edited where they live.

`UITests/EditorSmokeTests` has a create test (`CreateDocumentTests`) that taps
**Create Document** in the real browser, without `-goat-ui-smoke`, and waits for the
editor.

## The engine seam

`Engine` owns a `goat_engine` (`engine/include/goat_engine.h`) and speaks to it:

- App to engine: `run(source:)`, `stop()`, `key(_:down:)` and `pointer(_:x:y:)`, none of which
  waits for the program. A second `run` while a program is running is a reload (ADR 0035).
- Engine to app: control messages as JSON (`EngineMessage`: `ready`, `diagnostics`, `output`,
  `state`, `reloaded`) and frames, on a thread the engine owns. Control messages queue in order
  and are handled on the main actor. A frame is decoded where it arrives and left in a
  `FrameSlot`, so a frame the canvas never got to draw is replaced by a newer one.
- `reloaded` shows under the problems panel: "Reloaded: your program's data was kept." or
  "...started over because ...", with the engine's reason.
- Nothing limits how long a program runs (ADR 0049). Stop, closing the editor and Run end a
  program that is spinning.
- Releasing the `Engine` frees the C engine, which waits for a callback in flight; callbacks
  never wait on the main actor, so that cannot deadlock.

The canvas draws the 400 by 300 picture centered at its own proportions; the keyboard goes to it
after a click or tap, with key names as `KeyboardEvent.key` has them. The canvas reports the
engine's phase as its accessibility value (`finished` once a run-once program drew).

## The editor's document

The text in the editor belongs to a goat program, `editor/document.goat` (ADR 0047), which the
engine embeds and runs on an editor engine thread of its own (`goat_editor_*`, separate from the
thread that runs the user's program). The text view types natively and `DocumentLink` reports every
change to the program; it shows the program's answer only when it answers the last event sent, by
replacing just the stretch between the text they share (`textStorage.replaceCharacters`, undo
registration off), and never while `hasMarkedText()` is true. While goat answers, the text view's
`undoManager` is `GoatUndoManager`, so the Edit menu, shake, the three-finger gestures and the iPad
shortcut bar undo and redo goat's history. If the program dies the view keeps its text and its own
undo, the program restarts from the view's text, and the problems panel says "Undo history reset"
(three deaths in a minute: "Editor shortcuts are off"). macOS does not wrap lines; iOS does.

### Key commands, colours and problems

The commands come from the latest `Bind` list, so the keys are whatever `editor/document.goat` binds.
On macOS they are a section of the Edit menu (`EditorCommands`, through a focused scene value), each
titled with its `Bind.label` and showing its key; plain Enter cannot be a menu key equivalent without
taking Return from an input method, so the text view's `keyDown` sends it. The iOS on-screen keyboard
reports Return only as a newline about to be typed, so the text view's delegate sends that as Enter
(a pasted newline is left alone). On iPad they are
`UIKeyCommand`s with the label as `discoverabilityTitle` (hold Command for the list). Undo and redo are
left out of both, since the view's `undoManager` already carries them. Pressing a command sends
`Pressed` and the program's answer speaks the label (`announce`: an accessibility announcement).

Syntax colours come from `StyleLink`, which asks the style engine (`goat_style_*`, a thread of its own)
for spans and for the theme (`editor/theme.goat`, run once). They are temporary attributes of the
text layout, never of the text storage, so they edit nothing and never reach an undo manager: on macOS
TextKit 1's temporary attributes (the view is made with `usingTextLayoutManager: false`), on iOS TextKit
2's rendering attributes, which UIKit has instead. A span that is malformed, out of order or
cuts a character is dropped, a colour that is hard to read refuses the whole theme and the problems
panel says which, and an answer to anything but the newest text is ignored.

The highlighter is the Rust lexer, not `editor/highlight.goat`: on Pulley the goat program takes 4 to
8 times the 16 ms a keystroke can wait (`cargo run --release -p goat_apple --example highlight_bench`;
numbers in ADR 0047). `Highlighter::Goat` keeps the program selectable, and a test holds the two to
the same spans.

The "Problems" rotor (`ProblemsRotor` on macOS, `UIAccessibilityCustomRotor` on iOS) steps through the
checker's problems in reading order, and each row of the problems panel is a button that moves the
caret there.

`DocumentLinkTests`, `StyleTests`, `EditorViewTests` and `DocumentOffsetsTests` run under `swift test` against a
fake runner and view. `NativeEditorTests` runs the real engine under `xcodebuild test`.
`EditorUndoTests` (UI tests, iOS simulator) types, shakes and undoes; launched with
`-goat-ui-smoke` the problems panel shows an element `history` that reads `none`, `undo`, `redo` or
`undo redo`, goat's own history.

## Running on a device

1. `rustup target add aarch64-apple-ios aarch64-apple-ios-sim aarch64-apple-darwin x86_64-apple-darwin`
   and `brew install xcodegen`.
2. `hosts/apple/scripts/stage-engine.sh` (a few minutes; it builds four slices).
3. `cp hosts/apple/Local.xcconfig.example hosts/apple/Local.xcconfig` and set
   `DEVELOPMENT_TEAM` in it (see Signing). The file is gitignored.
4. `cd hosts/apple && xcodegen generate && open Goat.xcodeproj`.
5. Pick the `Goat-iOS` scheme and your phone, then Run (Debug builds are fine for a frame-time
   number, but profile with Release for a fair one: Product > Scheme > Edit Scheme > Run >
   Build Configuration). The first launch needs the developer certificate trusted on the phone
   (Settings > General > VPN & Device Management) and Developer Mode on.

## Export App…

On macOS, File > Export App… saves the program as `Name.app`. It is enabled once the program
has run without problems and is unchanged since. A machine-code app is the default, the same one
`goat build -o Name.app` writes (ADR 0042, ADR 0043's 2026-12-19 amendment); the prebuilt Player
is the fallback.

**Native (default).** The editor calls the engine's `goat_native_export`, which runs
`goat_cli::native_build::bundle` in process: goat compiles the program to LLVM IR, `clang` and
`swiftc` link it with `libgoat_native.a` and the AppKit host, and the result gets the default icon
(`native/appkit/AppIcon.icns`) and an ad hoc signature. It builds in the app's temporary folder,
then copies the bundle to the chosen path and signs the copy there (`exportBundle`), so the
save panel's folder only ever receives a finished app. A sheet shows progress, since the first
build compiles the AppKit host (about as long as `goat build` takes; later builds reuse the
object from the app container's `Library/Caches/goat`).

The sandbox does not get in the way: a sandboxed app may spawn the Command Line Tools directly,
with no extra entitlement. It cannot resolve them through `xcrun` or `PATH`, so `NativeToolchain`
names `/Library/Developer/CommandLineTools/usr/bin/{clang,swiftc}` and the SDK
(`SDKs/MacOSX.sdk`) by full path, passed to `goat_native_export` as arguments (the process environment is
never touched). The
runtime library `libgoat_native.a` (both Mac architectures, staged by
`scripts/stage-engine.sh` into `Frameworks/`) sits in Goat's `Contents/Resources`
and is passed the same way.

**Player (fallback).** `GoatPlayer.app` is built beside Goat and embedded in Goat's
`Contents/Resources`; the export copies it, writes `program.goat` to its Resources, sets
`CFBundleName`, `CFBundleDisplayName` and `CFBundleIdentifier` (`local.goat.<slug>`;
`CFBundleExecutable` stays `GoatPlayer`), and signs the copy ad hoc, last, because the signature
seals every file. The player reads `program.goat` at launch and titles its window with the app's
name; a program error shows as one line under the canvas. The editor uses it, and says why in an
alert, when:

- the Mac has no Command Line Tools (`xcode-select --install` installs them);
- Goat carries no `libgoat_native.a`;
- the program is run-once (a turtle drawing with no `init`/`update`/`draw`), which has no window to
  put in a native app, so the player draws it;
- the native build fails (the alert quotes the tool's message).

Either way, an export replaces an app already at that path only if its bundle identifier starts
with `local.goat.`, and refuses anything else. The save panel's security scope stays open until
the build's children, `codesign` among them, exit.

Both kinds carry the same default icon as `goat build` bundles.

Tests: `GoatKit/Tests/GoatKitTests/NativeExportTests.swift` covers the choice and the fallback
reasons under `swift test`, and the real native build (inside the sandbox, with the test host's
copy of the runtime) under `xcodebuild test -scheme GoatKitTests-macOS`;
`engine/tests/native_export.rs` covers the engine call.

## Export Xcode Project for iPhone…

On macOS, File > Export Xcode Project for iPhone… saves a folder holding the project that
`goat build --target ios --xcode` writes, enabled under the same conditions as Export App…. To run
it, open `Name.xcodeproj` in Xcode, choose your team under Signing & Capabilities, choose the
iPhone and press Run. Writing the project needs no developer tools; building it needs Xcode. The
runtime libraries it carries are `libgoat_native-ios.a` and `libgoat_native-ios-sim.a` in Goat's
Resources, staged by `scripts/stage-engine.sh`.

Exporting over a previous export replaces it, including the team chosen in Xcode. A folder goat did
not write, or one with files added to it, is refused.

Tests: `XcodeExportTests.swift` writes the project inside the sandbox;
`engine/tests/native_export.rs` covers what may be replaced, and its ignored test builds a project
holding the staged runtimes with `xcodebuild` for both SDKs, which CI's `apple` job runs (after
`scripts/stage-engine.sh`, `cargo test -p goat_apple --release --target aarch64-apple-darwin
--test native_export -- --ignored`); `cli/tests/native_build.rs` covers the CLI's projects.

## iOS app, exported ahead of time (simulator and device)

`goat build --target ios-sim FILE -o Name.app` writes an iOS simulator app of an interactive
program: the same machine-code build as the Mac app (ADR 0043's 2026-12-19 amendment), linked with
the UIKit host (`native/uikit`) in place of the AppKit one. Live programs in the editor still run
on Pulley; this is the ahead-of-time path. The app is a flat bundle (`Name`, `Info.plist`) signed ad
hoc, and needs iOS 17 or later.

```
rustup target add aarch64-apple-ios-sim
cargo build -p goat_native --target aarch64-apple-ios-sim
cargo run -p goat_cli -- build --target ios-sim examples/canvas/catch.goat -o Catch.app
xcrun simctl boot "iPhone 17"          # once
xcrun simctl install booted Catch.app
xcrun simctl launch booted local.goat.catch
```

The runtime is found at `target/aarch64-apple-ios-sim/<profile>/libgoat_native.a` (the profile of
the `goat` you run), or at `$GOAT_TARGET_NATIVE_LIB`. The iOS SDK comes from
`xcrun --sdk iphonesimulator`, so Xcode (not only the Command Line Tools) is needed. Touches
become pointer events and a hardware keyboard sends keys, with the same names as on the Mac.

Check: `--headless N [--key NAME]...` also works, and prints the picture to the launching
terminal with `xcrun simctl launch --console booted local.goat.catch --headless 2`.
`cargo nextest run -p goat_cli the_app_draws_what_the_mac_binary_draws --run-ignored all` does
this and compares the output with the Mac binary's (the falling shape's height depends on wall
time and is not compared). It uses the first available iPhone simulator, or the device
`$GOAT_IOS_SIMULATOR_DEVICE` names. CI's `native-macos` job runs it. The other iOS tests only
build, link and verify the bundle, and skip when the SDK or rustup target is missing (in CI they
fail instead); `native/tests/uikit.rs` type-checks the host with warnings as errors.

### Device build and an Xcode project

`goat build --target ios FILE -o Name.app` is the same build for `aarch64-apple-ios` and the
iphoneos SDK (`rustup target add aarch64-apple-ios`, `cargo build -p goat_native --target
aarch64-apple-ios`; `$GOAT_TARGET_NATIVE_LIB` names the library as before). The bundle is signed
ad hoc, which a phone refuses: goat never touches your keychain, certificates or provisioning
profiles. It checks that the program links for a device. To run on one, export a project and let
Xcode sign it:

```
cargo build -p goat_native --target aarch64-apple-ios --target aarch64-apple-ios-sim
cargo run -p goat_cli -- build --target ios --xcode examples/canvas/catch.goat -o Catch
open Catch/Catch.xcodeproj
```

`Catch/` holds `Sources/` (the program's LLVM IR, its entry code, and the UIKit host), the app
icon (`Assets.xcassets`), and `Runtime/ios/libgoat_native.a` (plus `Runtime/ios-sim/` when that
library is built, so the same project also runs in the simulator). It is a plain Xcode project:
Xcode compiles the IR with a build rule, links the runtime for the SDK it builds, and signs.
Re-running the command replaces a folder goat made and refuses any other.

Your steps, once:

1. In Xcode, select the `Catch` target, then Signing & Capabilities: choose your Team.
2. Change the bundle identifier from `local.goat.catch` to one your team owns (for example
   `com.you.catch`).
3. Connect the phone (Developer Mode on, iOS 17 or later), choose it as the destination, Run.

`xcodebuild -project Catch.xcodeproj -scheme Catch -sdk iphonesimulator CODE_SIGNING_ALLOWED=NO
build` builds it unsigned for the simulator; the same with `-sdk iphoneos` builds for a device.
The default test suite does both on an exported project (it skips when Xcode, the SDKs or the
rustup targets are missing). The project's source is a snapshot: re-export after changing the
program or updating goat.

The icon is `native/uikit/Assets.xcassets`, one 1024-point image that `actool` scales; `goat
build --target ios` and `--target ios-sim` compile it into the bundle's `Assets.car`.

The iOS simulator test is still opt-in and CI has no simulator or device job yet (the architect's
decision on #1329: a job needs a runner image with an iOS runtime).

## Play mode on iOS

The toolbar's Play button runs the program and replaces the editor with the canvas alone, edge to
edge on black, with the status bar and home indicator hidden. Touches reach the program. A Close
button appears on any touch and fades after three seconds; swiping down also leaves. Leaving does
not stop the program, so the editor shows the same picture and Stop is one tap away. macOS has no
Play button: its canvas already sits beside the editor.

## App Store 2.5.2

Guideline 2.5.2 forbids an app from downloading or executing code that changes the app's
features. Goat runs only the program the user typed: source is always visible and editable in the
native editor, including while a program runs, and the engine never fetches anything (the apps
have no network entitlement). Programs are interpreted in this process (Pulley), so the apps need
no JIT entitlement. iOS has no export in the editor (the Mac editor writes the Xcode project, above); `goat build --target ios-sim`, `--target ios` and `--target ios --xcode` are the command-line paths. On macOS, Export App… writes an app that runs the same
program the user wrote, to a file the user chose.

Game-style programs read keys from the canvas, so click the picture before using
the arrow keys.

## Open decisions

Bundle id `com.thejefflarson.goat`, minimum macOS 13 / iOS 17, unsigned by default.
Distribution signing is not set up. The macOS sandbox carries only app-sandbox and
user-selected read-write files: the engine interprets (Pulley), so no JIT entitlement, and it
never touches the network, so no network entitlement. Hardened Runtime is on for notarization.

## Completion

The editor suggests names as the web editor does, from the checker's `query::complete`
(`goat_style_complete`, answered on the style engine's thread, so typing never waits). Typing a
letter, a `.` or `::` opens the list; Ctrl-Space or Alt-backquote opens it anywhere. Up, Down,
Page Up and Page Down move, Enter or a tap uses a suggestion, Escape closes it, and Tab is never
taken. A suggestion used is one step of goat's undo (the `complete` change group). An answer for
text or a caret that has since moved is dropped, and nothing shows while an input method is
composing. VoiceOver hears the count, then each suggestion as it is reached. On macOS the list
lies over the editor; on iOS over the window, clear of the on-screen keyboard. The newest question
asked while the style engine is still starting is answered once it is ready.
