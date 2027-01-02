#!/bin/sh
# Xcode pre-build check: the app is useless without its staged engine library.
xcf="$SRCROOT/Frameworks/GoatEngine.xcframework"
if [ ! -f "$xcf/Info.plist" ]; then
  echo "error: Frameworks/GoatEngine.xcframework is not staged. Run hosts/apple/scripts/stage-engine.sh first." >&2
  exit 1
fi
if [ -n "$(find "$SRCROOT/engine/src" "$SRCROOT/engine/include" "$SRCROOT/engine/Cargo.toml" "$SRCROOT/../../editor/document.goat" -newer "$xcf/Info.plist" -print -quit)" ]; then
  echo "error: GoatEngine.xcframework is older than hosts/apple/engine or editor/document.goat. Run hosts/apple/scripts/stage-engine.sh again." >&2
  exit 1
fi
if [ "$PLATFORM_NAME" = "macosx" ]; then
  for runtime in libgoat_native.a libgoat_native-ios.a libgoat_native-ios-sim.a; do
    if [ ! -f "$SRCROOT/Frameworks/$runtime" ]; then
      echo "error: Frameworks/$runtime is not staged. Run hosts/apple/scripts/stage-engine.sh first." >&2
      exit 1
    fi
  done
fi
