#!/bin/sh
# Checks that the built editor apps carry goat's icon and that their Info.plists name it.
set -eu
[ $# -eq 2 ] || { echo "usage: $0 MAC_APP IOS_APP" >&2; exit 2; }
mac=$1
ios=$2
root=$(cd "$(dirname "$0")/../../.." && pwd)

fail() {
  echo "error: $*" >&2
  exit 1
}

plist_value() {
  plutil -extract "$2" raw -o - "$1" 2>/dev/null || fail "$1 has no $2"
}

for plist in "$mac/Contents/Info.plist" "$ios/Info.plist"; do
  [ -f "$plist" ] || fail "$plist is missing; build the app first"
done

name=$(plist_value "$mac/Contents/Info.plist" CFBundleIconFile)
[ "$name" = AppIcon ] || fail "Goat-macOS names the icon '$name', expected AppIcon"
cmp -s "$root/native/appkit/AppIcon.icns" "$mac/Contents/Resources/AppIcon.icns" ||
  fail "Goat-macOS does not carry native/appkit/AppIcon.icns"

for key in CFBundleIcons 'CFBundleIcons~ipad'; do
  name=$(plist_value "$ios/Info.plist" "$key.CFBundlePrimaryIcon.CFBundleIconName")
  [ "$name" = AppIcon ] || fail "Goat-iOS $key names the icon '$name', expected AppIcon"
done
[ -f "$ios/Assets.car" ] || fail "Goat-iOS has no Assets.car"
xcrun assetutil --info "$ios/Assets.car" | grep -q '"Name" : "AppIcon"' ||
  fail "Goat-iOS Assets.car holds no AppIcon"

echo "check-app-icons: ok"
