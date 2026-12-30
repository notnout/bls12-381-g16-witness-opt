#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
G16="$ROOT/g16"
PATCH="$ROOT/patches/g16-witness-opt.patch"
BASE_COMMIT="4619788"

if [ -e "$G16" ]; then
  echo "ERROR: $G16 already exists. Remove it first if you want a clean checkout." >&2
  exit 1
fi

echo "==> Cloning alpenlabs/g16 into $G16..."
git clone https://github.com/alpenlabs/g16.git "$G16"
git -C "$G16" checkout --detach "$BASE_COMMIT"

echo "==> Applying $PATCH..."
git -C "$G16" apply "$PATCH"

echo "OK: g16 ready at $BASE_COMMIT + patches/g16-witness-opt.patch"
