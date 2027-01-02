# ADR 0043 — The Apple apps run goat in-process and export programs as apps

- Status: accepted (2026-11-23); the engine half is gated on spike S1
- Builds on: [ADR 0042](0042-a-second-backend-emits-llvm-ir-for-native-binaries.md)
  (the native backend), [ADR 0015](0015-host-owned-event-loop-contract.md),
  [ADR 0018](0018-native-first-test-drivers.md),
  [ADR 0021](0021-host-owned-preemption.md),
  [ADR 0035](0035-reload-keeps-data-and-rebinds-methods.md)
- Brief: [docs/ideas/apple-apps.md](../ideas/apple-apps.md)

## Context

`hosts/apple` is one SwiftUI app with macOS and iOS targets. Its editor, files
and problem list are native, but programs run in a `WKWebView` that loads
`goat_web.wasm`. That web view needs the JIT and network entitlements and an npm
staging step. Its watchdog kill path is untested, and Run never reloads.
`goat build --native` already makes an AppKit executable, but it writes a bare
Mach-O binary, and it needs clang and swiftc, which come from Apple's Command
Line Tools. Kids' Macs don't have those.

The owner wants a kid to turn a program into a real, double-clickable app, and
wants full macOS and iOS apps.

## Decision

1. **The engine.** The Apple apps run goat in-process on wasmtime's Pulley
   interpreter, on both macOS and iOS, and `WKWebView` leaves the Apple hosts.
   Pulley needs no executable memory, which iOS forbids and wasmtime's macOS
   JIT cannot yet allocate. The engine wraps `goat::runtime::Interactive`, so
   reload (ADR 0035) and epoch preemption (ADR 0021) are the code the
   conformance suite already covers. This is ADR 0042's "dev = wasm" path,
   hosted natively. The LLVM backend stays the release path. This decision is
   gated: spike S1 must show that goat's conformance suite passes under Pulley
   (tail calls and epoch interruption included), that it builds for iOS and the
   iOS simulator, and that frame time on an iPhone is under 8 ms p95. If S1
   fails, iOS keeps the web view and macOS still moves in-process.
2. **The seam** between Rust and Swift is a C header, `goat_engine.h`. Control
   messages are the existing `EngineMessage` JSON, plus
   `reloaded {kept | reset, reason}`. Frames are raw `scene.frame` bytes through
   their own callback. Only the engine's worker thread touches the wasmtime
   store, and Swift never blocks on it. Frames pass through a latest-wins slot.
   After a trap, the store is discarded.
3. **One renderer.** `Frame.swift`, `Painter.swift` and `Color.swift` become one
   `GoatCanvas` SwiftPM target. The editor, exported apps and
   `goat build --native` apps all draw with it.
4. **Export App… makes both kinds.**
   - **Player (default):** the editor copies a prebuilt, signed `GoatPlayer.app`,
     writes `Contents/Resources/program.goat`, sets the name, and signs the copy
     ad hoc. This works on any Mac with no toolchain, inside the sandbox, and
     the exported app runs exactly as the program did in the editor.
   - **Native, when the Command Line Tools are present:** the export compiles
     through ADR 0042's LLVM path into the same bundle layout.
   - Export is refused while the program has diagnostics. Bundle IDs are
     `local.goat.<slug>`.
5. **The CLI `.app`.** `goat build --native -o Name.app` writes a bundle
   (`Contents/MacOS/<name>`, `Info.plist`, `AppIcon.icns`) and signs it ad hoc.
6. **iOS** runs programs in the editor and in a full-screen Play mode. No
   third-party app can build another app on the device. Exporting an Xcode
   project from the Mac is deferred to a later sprint.
7. **Distribution** (App Store or Developer ID) is undecided. The apps stay
   sandboxed so that both channels remain open.

## Consequences

- One engine and one renderer replace two runtimes. The JIT and network
  entitlements, the npm staging step and `Watchdog.swift` go away.
- Programs in the editor run interpreted, which is slower than JavaScriptCore's
  JIT. S1 measures whether that matters for kids' programs.
- wasmtime adds an estimated 10–20 MB to the app and to each exported player.
- An exported player is frozen at the goat version that made it. That is
  intended: it never breaks when Goat updates.
- An app made and run on the same Mac runs without a prompt. A copied app is
  quarantined: since macOS Sequoia, the user allows it once under Privacy &
  Security → Open Anyway. Notarization would remove that step, but it needs a
  paid Developer ID, which is deferred with distribution.

## Amendment (2026-11-24): spike S1 results

Spike S1 ran everything it could without an iPhone. **Recommendation: go on
the in-process Pulley engine for macOS now, and for iOS pending one number:
the iPhone p95 from `pulley_spike`.** Every other gate is met, and the desktop
frame time leaves a margin of more than 300 times against the 8 ms budget.
Closing the ticket waits for that number.

### The configuration

`goat::runtime::pulley` configures a wasmtime `Config` for Pulley:
`target("pulley64")`, `signals_based_traps(false)`, a 64 MiB memory reservation
and a zero guard region. Setting `GOAT_RUNTIME=pulley` applies it to the engine
that every `goat::runtime` entry point builds. The `goat` crate enables
wasmtime's `pulley` feature; without it the engine refuses to run Pulley code
("compilation settings are not compatible with the native host"). The Cranelift
compiler still runs in-process, but it emits Pulley bytecode, so nothing needs
executable memory.

### Results

1. **Conformance suite.** The whole workspace under `GOAT_RUNTIME=pulley`
   (`cargo nextest run --profile ci`, 2 threads, macOS arm64): 2228 passed,
   0 failed, 0 skipped, in 182 s (the default lane took 132 s). That covers goat's native tests, the reload
   and interactive suites, the canvas host and the differential tests, so tail
   calls, reload over a shared memory and epoch interruption all pass. A unit
   test (`the_pulley_lane_selects_the_interpreter`) fails if the lane silently
   falls back to Cranelift.
2. **Epoch preemption.** `an_epoch_stops_a_tail_call_loop_on_the_pulley_interpreter`
   runs a `return_call` infinite loop under Pulley and stops it with one epoch
   tick after 100 ms; the call returns `Trap::Interrupt` well inside its 5 s
   bound. The lane also runs the existing goat-level loops
   (`a_run_once_program_that_never_ends_is_stopped_by_its_timeout`,
   `a_runaway_update_traps_as_stuck_and_stops_the_program`), which pass.
3. **iOS builds.** `pulley_spike`, a standalone crate whose static library
   wraps `goat_canvas` behind a C entry point, builds for `aarch64-apple-ios`
   and `aarch64-apple-ios-sim` (rustc 1.99.1, wasmtime 50.0.3, no code changes
   beyond the configuration above). A C `main` links against each archive with
   Apple's clang and `-dead_strip`. The simulator executable also runs: on an
   iPhone 15 Pro simulator it completed the bench (the numbers below). No
   executable memory or entitlement was involved.
4. **Frame time on the desktop** (Apple silicon Mac, release build, 570
   measured frames per program after 30 of warm-up, milliseconds per update
   plus draw; `cargo run --release --example bench` in `pulley_spike`):

   | program | Pulley p50 | Pulley p95 | Pulley max | Cranelift p50 | Cranelift p95 | Cranelift max |
   |---|---|---|---|---|---|---|
   | bounce | 0.008 | 0.008 | 0.009 | 0.002 | 0.002 | 0.005 |
   | catch  | 0.010 | 0.010 | 0.013 | 0.002 | 0.002 | 0.003 |
   | sky    | 0.024 | 0.025 | 0.051 | 0.003 | 0.003 | 0.006 |

   Pulley is 4 to 8 times slower than Cranelift on these programs, and the worst
   p95 is 0.025 ms. On the iOS simulator (host CPU, Pulley) the p95 was 0.011,
   0.010 and 0.026 ms, with one 33 ms outlier in `sky` that looks like a
   scheduling stall of the simulator process, not the interpreter. Loading a
   program (compile to Pulley bytecode, then instantiate) took 18 to 46 ms on
   the desktop and 72 to 223 ms in the simulator's first run. The example
   programs are small, so the device number matters most for heavier programs
   than these.
5. **Size.** Linked into an arm64 iOS executable with `-dead_strip`, then
   `strip -x` (no LTO; `pulley_spike` is unoptimized for size):

   | build | executable |
   |---|---|
   | goat compiler and canvas host, no wasmtime | 2.5 MB |
   | plus wasmtime, default features | 15.1 MB (+12.6 MB) |
   | plus wasmtime, `runtime`, `cranelift`, `pulley`, `std` only | 11.0 MB (+8.5 MB) |

   The unlinked static library is 84.8 MB with default features and 63.1 MB
   with the four. The ADR's estimate of 10 to 20 MB holds; the four-feature
   build is below it. A player that loads precompiled `.cwasm` and drops
   Cranelift would be smaller, and this spike did not measure it.

### The device step

`pulley_spike/README.md` has the exact steps: build
`libgoat_pulley_spike.a` for `aarch64-apple-ios`, add it and two small files to
a new SwiftUI app, run a Release build without the debugger, and read the table.
The decision rule is unchanged from the gate above: go if every program's p95
is under 8 ms on the iPhone.

### Decisions this settles

- **CI keeps the lane.** The `check` job runs `Test on Pulley` after the normal
  tests: `GOAT_RUNTIME=pulley cargo nextest run -p goat -p goat_canvas -p
  goat_cli`. It is a runtime switch, so it reuses the build and adds test time
  only (the whole workspace takes 3 minutes under Pulley with two threads, and
  these three packages are most of it). That is cheap enough to run on every
  PR, so it is not nightly.
- **`GOAT_RUNTIME=pulley` is a switch on the library's engine.** The Apple
  engine crate (A4) should call `goat::runtime::pulley` on its own `Config`
  instead of reading the environment.
- **Trim wasmtime's features in A4.** `runtime`, `cranelift`, `pulley` and `std`
  build and link for iOS and save 4.1 MB. The test that builds WAT text needs
  `wat`, so the trim belongs with the engine crate, not in `goat`.

### What S1 did not show

- **The device number.** The p95 on a real iPhone is the one open gate.
- **A linked iOS app bundle.** The C `main` proves the archives link and the
  simulator proves they run, but no `.app` was built or signed.
- **Programs larger than the three canvas examples**, which stay under 0.03 ms.

## Amendment (2026-11-24): spike S2 — the sandboxed editor can write and sign an export

Decision 4's player export needs two things inside the App Sandbox: writing a
bundle into a folder the user picked, and signing the copy ad hoc. Spike S2
tested both with `exportBundle(template:to:)` in `GoatKit` (`ExportBundle.swift`),
which copies the `.app` tree with `FileManager` and runs
`/usr/bin/codesign --force --deep --sign - <bundle>` through `Process`.
`ExportBundleTests` runs it inside `GoatTestHost-macOS`, which carries
`Goat-macOS`'s entitlements, and checks `codesign --verify --deep --strict`.
It passes on the `apple.yml` CI runner (`xcodebuild test -scheme
GoatKitTests-macOS`, ad hoc signed so the sandbox applies); a test asserts the
host's `APP_SANDBOX_CONTAINER_ID` is set, so the pass is a sandboxed pass.

What this shows:

- **`Process` and `codesign` work in the sandbox.** A sandboxed app may spawn
  `/usr/bin/codesign`; the child inherits the sandbox and needs no extra
  entitlement. Writing the bundle needs only
  `com.apple.security.files.user-selected.read-write`, which `Goat-macOS`
  already has. No temporary-exception entitlement is required.
- **The signature covers the whole tree, so sign last.** Adding
  `Contents/Resources/program.goat` to a signed bundle makes `--verify` fail;
  the export must write `program.goat` and `Info.plist` changes first, then
  sign. `exportBundle` signs once, so the player export should write its files
  into the copy before that call (the function will take a prepare closure
  when the real export lands).
- **What the test cannot cover.** A test cannot show `NSSavePanel`, so it
  writes under the container's temporary directory, which the sandbox always
  allows. With a real panel, the app receives a URL inside a folder the user
  chose, with its security scope open; the copy and the child `codesign` write
  there. We expect the child to write under the parent's scope, but a
  scope-open write by a spawned child is not proved by CI. The first real
  Export App… implementation must run this once by hand (save panel, then
  `codesign --verify`) before the ticket closes. Keep the scope open
  (`startAccessingSecurityScopedResource`) until `codesign` exits.
- **Quarantine is unchanged.** Files the app writes are not quarantined, so an
  export made and run on the same Mac opens without a prompt.

Fallback decision: the `apple-codesign` crate (in-process signing) is not
needed and is not adopted. It would add a macOS-only dependency and a Rust-to-
Swift seam for a task `/usr/bin/codesign` already does. It remains the fallback
if a future macOS release blocks a sandboxed `Process` launch of `codesign`.

## Amendment (2026-11-24): what shipped

- **iOS document browser.** iOS hosts its own `UIDocumentBrowserViewController`
  instead of `DocumentGroup`. **Create Document** writes `Untitled.goat` into the
  app's local Documents folder and opens it in place. `DocumentGroup` moved new
  files through the Files import step, which failed with
  `com.apple.DocumentManager` error 1 and stalled on iCloud Drive. macOS keeps
  `DocumentGroup`.
- **Export App… is enabled after a clean run with the text unchanged since.** A
  program edited after its last run, or one that reported diagnostics, cannot be
  exported, so the player always carries a program the user has seen run.
- **Native export from the editor is deferred to the distribution decision.**
  The sandbox forbids running `xcrun`, `clang` or a `goat` binary, so the editor
  detects the Command Line Tools and shows the `goat build --native` command to
  run in Terminal. A one-click native export needs a compiler helper outside the
  sandbox, which only Developer ID distribution permits, or dropping the sandbox
  (decision 7).
- **Exported players carry the default icon** that `goat build --native`
  bundles use, `AppIcon.icns`.
- **Play mode (decision 6).** Play runs the program and shows only its canvas,
  full screen. Leaving Play keeps the program running, so the editor shows the
  same picture, and Stop stays one tap away. macOS has no Play button.

## Amendment (2026-12-16): `pulley_spike` removed

The `pulley_spike/` crate is deleted. Its results and the decision they support stay in the S1
amendment above, and the crate itself is recorded at its last commit, `824e5ca5`
(`git show 824e5ca5:pulley_spike/README.md`). The iPhone p95 frame-time gate is measured on the
shipped `hosts/apple` app, not on a standalone spike.

## Amendment (2026-12-19): Export App defaults to native; iOS runs wasm live and native exported

The owner decided: "wasm is dev, and release is machine code" (see the 2026-12-19 amendment to
[ADR 0042](0042-a-second-backend-emits-llvm-ir-for-native-binaries.md)).

- **Decision 4 is superseded.** The Pulley Player no longer is the default Export App. Export App
  defaults to a native build through ADR 0042's LLVM path, in the same bundle layout, and the
  Player export becomes the option for a Mac without the Command Line Tools. This is
  implemented (see the implementation note below): Export App builds natively when it can and
  falls back to the Player, saying why.
- **Decision 5 follows the CLI:** `goat build -o Name.app` is now the native path with no flag.
- **iOS.** Pulley, in process, remains the only wasm interpreter on iOS, so live programs run on
  it. An iOS app exported ahead of time through the native backend is a supported path; the
  simulator build, the device build and an exported Xcode project are implemented (see the iOS
  notes below). Distribution (decision 7) stays deferred.

### Implementation note: the sandbox allows the native build

The 2026-11-24 claim that "the sandbox forbids running `xcrun`, `clang` or a `goat` binary" held
for `xcrun` and `PATH` lookup only. A sandboxed, entitlement-free app (`app-sandbox` plus
`files.user-selected.read-write`) can spawn `/Library/Developer/CommandLineTools/usr/bin/clang`
and `swiftc` by full path, and they compile and link when given the SDK explicitly
(`-isysroot` / `SDKROOT=/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk`); without the SDK
the link fails with `library 'System' not found`. No temporary exception is needed, so the
sandbox stays (decision 7 unchanged). Export App therefore calls `goat_cli::native_build::bundle`
inside the editor process through `goat_native_export` (`hosts/apple/engine`), builds in the
container's temporary folder, then copies and signs the bundle at the user's chosen path. The
Player is the fallback: no Command Line Tools, no bundled `libgoat_native.a`, a run-once program
(no window for a native app), or a failed native build. Only a Mac with the Command Line Tools
(not Xcode alone) builds natively; Xcode-only Macs get the Player.

### Implementation note: the iOS simulator app

`goat build --target ios-sim FILE -o Name.app` reuses `goat_cli::native_build` with a `Platform`:
clang compiles the program IR and entry code with `-target arm64-apple-ios17.0-simulator` and the
simulator SDK (from `xcrun`), and `swiftc` links them with `libgoat_native.a` built for
`aarch64-apple-ios-sim` and the UIKit host (`native/uikit`, exposed as `goat_native::uikit`). The
UIKit host shares the C header, the session `Link`, the headless driver and the `GoatCanvas`
renderer with the AppKit host; only the window, the touch and key handling differ. The bundle is
flat (`Name`, `Info.plist`) and signed ad hoc. The Info.plist declares a scene manifest because
current iOS traps an app that uses the old application-delegate window lifecycle. The runtime is
not embedded in `goat` (the embedded copy is the host's); it is found at
`target/aarch64-apple-ios-sim/<profile>/` or `$GOAT_TARGET_NATIVE_LIB`.

Verified on the iOS 27 simulator: the app launched with `--headless 2 --key ArrowLeft --key
ArrowLeft` prints the same picture as the Mac binary (the falling shape's height depends on wall
time), and launched normally it draws the canvas full width. The test is `#[ignore]`d because it
boots a simulator; the default suite builds, links and checks the bundle's platform and signature.
The comparison is against the Mac native binary, not a wasm run directly.

### Implementation note: the iOS device build and the exported Xcode project

`goat build --target ios FILE -o Name.app` adds `Platform::IosDevice`: `aarch64-apple-ios`, the
`iphoneos` SDK and `arm64-apple-ios17.0`, with the same UIKit host. Its bundle is signed ad hoc, so
the build proves the program links for a device but a phone will not run it. Signing needs the
owner's team, and goat does not touch keychains, certificates or provisioning profiles.

`goat build --target ios --xcode FILE -o Name` is the route to a device. It writes a folder with
an Xcode project (`Name.xcodeproj`, `Sources/`, `Assets.xcassets`, `Runtime/`) in which Xcode
builds the program itself: the IR goes through a build rule that runs clang for the SDK and
architecture being built, the Swift host and the C entry code compile as ordinary sources, and
`OTHER_LDFLAGS[sdk=...]` picks `libgoat_native.a` for the iphoneos or the simulator SDK. The
project sets automatic signing and no team, so the owner picks theirs in Xcode. Alternatives
rejected: shipping precompiled objects (one per SDK, so the project could not be re-targeted and
`program.o` is opaque), and an external-build-system target (it cannot sign an app). The
`project.pbxproj` is written by `goat` (`cli/src/ios_project.rs`) rather than by XcodeGen, which
a user of the CLI does not have; the test suite builds an exported project with `xcodebuild` for
both SDKs.

The app icon is `native/uikit/Assets.xcassets`, one 1024-point opaque image. The flat bundles
compile it with `actool` into `Assets.car`; the project lets Xcode do it.

CI's `native-macos` job builds both iOS runtimes and runs these tests, the simulator one included;
there an iOS test fails instead of skipping. It is that job rather than `apple`, which already
boots a simulator, because the paths the export is built from (`native/`, `llvm/`,
`cli/src/native_build.rs`) wake `native-macos`, and waking `apple` on them would add the editor's
whole build. No job runs an app on a device.

### Implementation note: the Mac app exports the Xcode project

File > Export Xcode Project for iPhone… calls the CLI's writer (`goat_cli::ios_project`) inside the
sandboxed editor through `goat_xcode_export`. Writing a project runs no compiler or tool, so it
needs neither the Command Line Tools nor a new entitlement; only building it needs Xcode. The
writer works directly in the folder from the save panel, not in a temporary folder that is then
copied, so that one guard decides what may be replaced, for the app and the CLI alike: a folder
goat wrote, with nothing added at its top level or in `Sources/`. Anything else is refused. A
project name may not contain `$`, which Xcode expands.

CI's `apple` job builds a project holding the staged runtimes, outside the sandbox, since that job
is where they are staged. The sandboxed tests only write the project: on CI's runner, `xcodebuild`
started from the sandbox fails in `actool`, which reports no simulator runtimes.

Goat carries `libgoat_native.a` for `aarch64-apple-ios` and `aarch64-apple-ios-sim`, staged without
debug symbols. Each is 2.7 MB (19.4 MB with symbols), so together they add 5.5 MB to the
uncompressed app (about 5% of a 110 MB Release `Goat.app`), about 1.6 MB gzipped (measured
2027-01-01). The simulator's is worth its half: it
lets someone run the program before they have a team or a phone. Neither is built for x86_64, since
the project builds arm64 only.
