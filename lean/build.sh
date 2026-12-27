#!/usr/bin/env bash
# Compiles everything from scratch.   usage: bash build.sh [number of parallel jobs]   (default 2; up to about 3 GB of memory per job)
# Needs `lean` in PATH; no Mathlib, no other package. The whole project was built with 4.33.0 (see lean-toolchain).
set -euo pipefail
cd "$(dirname "$0")"
J=${1:-2}
lean --version | grep -q 'version 4.33.0' || echo "Warning: the whole project was tested only with Lean 4.33.0 (found: $(lean --version))"
export LEAN_PATH=.
rm -f CubeRow/*.olean
for f in Defs Lift Data Row Rows Induction Slices Steps Certificate CircleData CircleRow CircleSlices CircleCert CircleStart SmallData SmallCheck SmallRowCheck SmallRowData; do
  echo "== $f"; lean -o CubeRow/$f.olean CubeRow/$f.lean
done
par() { xargs -P "$J" -I{} bash -c 's=$(date +%s); lean -o CubeRow/{}.olean CubeRow/{}.lean && echo "{} ok $(( $(date +%s) - s )) s" || { echo "{} FAILED"; exit 255; }'; }
echo "== explicit data: SmallRows (rows, n <= 472), Small0 .. Small3, Seg00 .. Seg15 (circles), Base00 .. Base44 (rows), $J at a time"
{ echo SmallRows; seq -f 'Small%g' 0 3; seq -f 'Seg%02g' 0 15; seq -f 'Base%02g' 0 44; } | par
for f in Final CircleFinal CircleSmall CircleAll NoRowDegree NoRowCut NoRowData; do
  echo "== $f"; lean -o CubeRow/$f.olean CubeRow/$f.lean
done
echo "== certificates: no row for n = 295 .. 304, 306 .. 332, 334 .. 343"
printf 'NoRow%s\n' 295 306 319 334 | par
echo "== RowAll"; lean -o CubeRow/RowAll.olean CubeRow/RowAll.lean
echo "ALL COMPILED"
