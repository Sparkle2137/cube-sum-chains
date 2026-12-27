#!/usr/bin/env python3
"""usage: mkfree.py free_rows.txt outdir     writes Free00.lean, ...: the rows, one theorem for about 60000 numbers"""
import sys, os
R = []
CR = {k**3: k for k in range(16)}
for l in open(sys.argv[1]):
    c, n, *x = map(int, l.split()); W = 0
    for u, v in zip(reversed(x[:-1]), reversed(x[1:])): W = W*16 + CR[u+v-c]
    W = W*1024 + x[0]
    if R and R[-1][0] == c and R[-1][1] + len(R[-1][2]) == n and sum(n0+i for i, n0 in enumerate([R[-1][1]]*len(R[-1][2]))) < 60000: R[-1][2].append(W)
    else: R.append((c, n, [W]))
size = lambda r: sum(range(r[1], r[1]+len(r[2])))
parts = [[]]; s = 0
for r in R:
    if s + size(r) > 66000 and parts[-1]: parts.append([]); s = 0
    parts[-1].append(r); s += size(r)
F = 16; files = [parts[i::F] for i in range(F)]
for i, P in enumerate(files):
    with open(os.path.join(sys.argv[2], 'Free%02d.lean' % i), 'w') as o:
        print('import CubePlusC.Walk\n/-! Explicit rows: (c, first n, rows).  Written by `tools/mkfree.py`. -/\nnamespace CubePlusC.Free%02d\n' % i, file=o)
        for j, p in enumerate(P):
            print('def d%d : List (Nat × Nat × Nat) := [' % j, file=o)
            print(',\n'.join('(%d,%d,0x%x)' % (c, n+i, w) for c, n, W in p for i, w in enumerate(W)) + ']', file=o)
            print('def r%d : List (Nat × Nat × Nat) := [%s]' % (j, ', '.join('(%d, %d, %d)' % (c, n, len(W)) for c, n, W in p)), file=o)
            print('theorem o%d : ∀ x ∈ expand r%d, HasRow x.1 x.2 :=\n  rows_of (d := d%d) (by decide +kernel) (by decide +kernel)\n' % (j, j, j), file=o)
        print('def runs : List (List (Nat × Nat × Nat)) := [%s]' % ', '.join('r%d' % j for j in range(len(P))), file=o)
        print('theorem ok : ∀ l ∈ runs, ∀ x ∈ expand l, HasRow x.1 x.2 := by\n  intro l hl\n  simp only [runs, List.mem_cons, List.not_mem_nil, or_false] at hl', file=o)
        print('  rcases hl with %s' % ' | '.join(['rfl']*len(P)), file=o)
        for j in range(len(P)): print('  · exact o%d' % j, file=o)
        print('\nend CubePlusC.Free%02d' % i, file=o)
with open(os.path.join(sys.argv[2], 'FreeRows.lean'), 'w') as o:
    for i in range(F): print('import CubePlusC.Free%02d' % i, file=o)
    print('''/-! # The rows for single pairs (no hypothesis).  Written by `tools/mkfree.py`. -/
namespace CubePlusC

/-- runs (c, first n, number of n), one list for each block of the data files -/
def freeRuns : List (List (Nat × Nat × Nat)) := %s

/-- the pairs (c, n) -/
def freeRows : List (Nat × Nat) := freeRuns.flatMap expand

theorem freeRows_length : freeRows.length = %d := by decide +kernel

theorem free_rows_ok : ∀ x ∈ freeRows, HasRow x.1 x.2 := by
  intro x hx
  obtain ⟨l, hl, hx⟩ := List.mem_flatMap.1 hx
  simp only [freeRuns, List.mem_append] at hl
  rcases hl with %s''' % (' ++ ('.join('Free%02d.runs' % i for i in range(F)) + ')'*(F-1), sum(len(r[2]) for r in R), ' | '.join(['hl']*F)), file=o)
    for i in range(F): print('  · exact Free%02d.ok l hl x hx' % i, file=o)
    print('\nend CubePlusC', file=o)
print(len(parts), 'theorems')
