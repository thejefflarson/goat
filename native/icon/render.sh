#!/bin/sh
# Renders AppIcon.svg into the icon files the Apple apps carry: the macOS .icns,
# as a rounded tile on Apple's 1024-point grid, and the opaque square iOS PNG.
# Run it after editing the SVG. Needs macOS and rsvg-convert (brew install librsvg).
set -eu
here=$(cd "$(dirname "$0")" && pwd)
native=$(dirname "$here")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# An iOS icon may have no alpha channel, and BMP drops it.
rsvg-convert -w 1024 -h 1024 "$here/AppIcon.svg" -o "$tmp/square.png"
sips -s format bmp "$tmp/square.png" --out "$tmp/square.bmp" >/dev/null
sips -s format png "$tmp/square.bmp" \
  --out "$native/uikit/Assets.xcassets/AppIcon.appiconset/AppIcon.png" >/dev/null

{
  echo '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1024 1024">'
  echo '<clipPath id="tile"><rect x="100" y="100" width="824" height="824" rx="185"/></clipPath>'
  echo '<g clip-path="url(#tile)"><svg x="100" y="100" width="824" height="824" viewBox="0 0 1024 1024">'
  sed '1d;$d' "$here/AppIcon.svg"
  echo '</svg></g></svg>'
} > "$tmp/tile.svg"
mkdir "$tmp/AppIcon.iconset"
for size in 16 32 128 256 512; do
  rsvg-convert -w "$size" -h "$size" "$tmp/tile.svg" -o "$tmp/AppIcon.iconset/icon_${size}x${size}.png"
  double=$((size * 2))
  rsvg-convert -w "$double" -h "$double" "$tmp/tile.svg" \
    -o "$tmp/AppIcon.iconset/icon_${size}x${size}@2x.png"
done
iconutil -c icns "$tmp/AppIcon.iconset" -o "$native/appkit/AppIcon.icns"
