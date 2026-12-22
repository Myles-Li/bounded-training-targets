#!/usr/bin/env bash
# Run as lake env bash verify.sh. A new directory holds only compiler output.
set -eu
cd "$(dirname "$0")"
out="${1:-build-hints}"
mkdir -p "$out"
export LEAN_PATH="$(cd "$out" && pwd):$LEAN_PATH"
lean --version
for mod in Spectrum Hints; do
  lean -j2 -o "$out/$mod.olean" "$mod.lean"
  leanchecker -v "$mod"
done
echo "Kernel replay finished."
