#!/usr/bin/env bash
# Optional local speed-up. Not needed for a normal build.
#
# If you already have a built checkout of Physlib at the pinned commit (see lakefile.toml),
# this links it and its dependencies (Mathlib etc.) into .lake/packages, so that this project
# reuses them instead of cloning and building a second copy.
#
# Usage: PHYSLIB=/path/to/physlib bash scripts/link-physlib-packages.sh
set -euo pipefail
: "${PHYSLIB:?set PHYSLIB to the path of a Physlib checkout at the commit pinned in lakefile.toml}"
PHYSLIB="$(cd "$PHYSLIB" && pwd)"
cd "$(dirname "$0")/.."
mkdir -p .lake/packages
ln -sfn "$PHYSLIB" .lake/packages/physlib
for d in "$PHYSLIB"/.lake/packages/*; do
  ln -sfn "$d" ".lake/packages/$(basename "$d")"
done
ls -l .lake/packages
