#!/usr/bin/env bash
# Compiles everything from scratch.   usage: bash build.sh [number of parallel jobs]   (default 4; about 2-3 GB of memory per job)
# Needs `lean` in PATH; no Mathlib, no other package. Tested with 4.20.0 (see lean-toolchain) and 4.33.0.
set -euo pipefail
cd "$(dirname "$0")"
J=${1:-4}
lean --version | grep -qE 'version 4\.(20|33)\.0' || echo "Warning: tested only with Lean 4.20.0 and 4.33.0 (found: $(lean --version))"
export LEAN_PATH=.
rm -f CubeRow/*.olean
for f in Defs Lift Data Row Rows Induction Slices Steps Certificate; do
  echo "== $f"; lean -o CubeRow/$f.olean CubeRow/$f.lean
done
echo "== Base00 .. Base44 ($J at a time)"
seq -w 0 44 | xargs -P "$J" -I{} bash -c 's=$(date +%s); lean -o CubeRow/Base{}.olean CubeRow/Base{}.lean && echo "Base{} ok $(( $(date +%s) - s )) s" || { echo "Base{} FAILED"; exit 255; }'
echo "== Final"; lean -o CubeRow/Final.olean CubeRow/Final.lean
echo "ALL COMPILED"
