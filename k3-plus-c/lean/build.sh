#!/usr/bin/env bash
# Compiles everything from scratch.   usage: bash build.sh [number of parallel jobs]   (default 2)
# Needs `lean` 4.33.0 in PATH; no Mathlib, no other package. The files of one line of layers.txt do not depend on each other.
set -euo pipefail
cd "$(dirname "$0")"
J=${1:-2}
lean --version | grep -q 'version 4.33.0' || echo "Warning: tested only with Lean 4.33.0 (found: $(lean --version))"
export LEAN_PATH=.
rm -f CubePlusC/*.olean
while read -r line; do
  echo "== $line"
  tr ' ' '\n' <<< "$line" | xargs -P "$J" -I{} bash -c 's=$(date +%s); lean -o CubePlusC/{}.olean CubePlusC/{}.lean && echo "{} ok $(( $(date +%s) - s )) s" || { echo "{} FAILED"; exit 255; }'
done < layers.txt
lean Axioms.lean
bash tools/compare.sh
echo "ALL COMPILED"
