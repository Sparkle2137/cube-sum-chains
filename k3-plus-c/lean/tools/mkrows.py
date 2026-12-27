#!/usr/bin/env python3
"""usage: mkrows.py datadir outdir i n      writes Rows..lean with number = i modulo n (datadir: members.txt, rows.txt, rows_top.txt, members_top.txt); i = 0 also RowsTop.lean and RowsAll.lean"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rowlib import *
dd, od, ii, nn = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
A = list(range(-1, 44)) + list(range(44, 356)) + list(range(1000, 1008)) + list(range(1980, 1997)); F = 48
files = [A[i::F] for i in range(F)]
M = load_members(dd + '/members.txt'); mine = {a for i in range(ii, F, nn) for a in files[i]}
R, U = load_rows(M, dd + '/rows.txt', lambda a: a in mine)
def group(key, T, R, U):
    r = R[key]; W = [pack(r[e]) if e in r else pack(flip(r[e[::-1]])) for e in T]
    return '(%d,%d,%d,0x%x,[%s])' % (*key, U[key], ','.join('0x%x' % w for w in W))
def block(o, j, tg, sm, keys, T, R, U):
    print('def d%s : List (Nat × Nat × Nat × Nat × List Nat) := [' % j, file=o)
    print(',\n'.join(group((k, a1, t), T(k, a1), R, U) for k, a1 in keys for t in range(8)) + ']', file=o)
    print('def k%s : List KeyLine := [\n  %s]' % (j, ',\n  '.join('(%d,%d,[%s])' % (k, a1, ','.join('0x%x' % U[k, a1, t] for t in range(8))) for k, a1 in keys)), file=o)
    print('theorem o%s : ∀ y ∈ k%s, LineOK %s y :=\n  rows_block (d := d%s) %s (by decide +kernel) (by decide +kernel) (by decide +kernel)\n' % (j, j, tg, j, sm), file=o)
for i in range(ii, F, nn):
    with open('%s/Rows%02d.lean' % (od, i), 'w') as o:
        print('import CubePlusC.RowsDef\n/-! Gluing rows for a = %s.  Written by `tools/mkrows.py`. -/\nset_option maxRecDepth 100000\nnamespace CubePlusC.Rows%02d\n' % (', '.join(map(str, files[i])), i), file=o)
        for j, a in enumerate(files[i]):
            keys = [(k, a+1) for k in range(15) if M[k][min(a+1, 45)]]; block(o, str(j), 'mm', 'mm_small', keys, lambda k, a1: mm(M, k, a1), R, U)
        n = len(files[i])
        print('def keys : List KeyLine := %s' % ' ++ '.join('k%d' % j for j in range(n)), file=o)
        print('theorem ok : ∀ y ∈ keys, LineOK mm y := by\n  intro y hy\n  simp only [keys, List.mem_append, or_assoc] at hy\n  rcases hy with %s' % ' | '.join(['h']*n), file=o)
        for j in range(n): print('  · exact o%d y h' % j, file=o)
        print('\nend CubePlusC.Rows%02d' % i, file=o)
if ii == 0:
    R, U = load_rows(M, dd + '/rows_top.txt', lambda a: True); T = [tuple(map(int, l.split())) for l in open(dd + '/members_top.txt')]
    with open(od + '/RowsTop.lean', 'w') as o:
        print('import CubePlusC.RowsDef\n/-! The extra gluing rows of Section 7 (rows_top.txt).  Written by `tools/mkrows.py`. -/\nnamespace CubePlusC.RowsTop\n', file=o)
        block(o, '', 'topM', 'topM_small', [(KI[w[:5]], w[5]+1) for w in T], lambda k, a1: [(65, 66)], R, U)
        print('end CubePlusC.RowsTop', file=o)
    with open(od + '/RowsAll.lean', 'w') as o:
        for i in range(F): print('import CubePlusC.Rows%02d' % i, file=o)
        print('''/-! # Proposition 7: all gluing rows.  Written by `tools/mkrows.py`. -/
namespace CubePlusC

/-- the lines of the 48 data files, one list for each file -/
def rowKeys : List (List KeyLine) := [%s]

theorem rows_all : ∀ l ∈ rowKeys, ∀ y ∈ l, LineOK mm y := by
  intro l hl
  simp only [rowKeys, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with %s''' % (', '.join('Rows%02d.keys' % i for i in range(F)), ' | '.join(['rfl']*F)), file=o)
        for i in range(F): print('  · exact Rows%02d.ok' % i, file=o)
        print('\nend CubePlusC', file=o)
