#!/usr/bin/env python3
"""usage: mkbase.py datadir outdir      writes BaseTab.lean (rep/r*.txt, complete_top.txt) and DomTab.lean (domain.txt)"""
import sys, os, glob, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rowlib import *
dd, od = sys.argv[1], sys.argv[2]
def read(fs):
    T = collections.defaultdict(list)
    for f in fs:
        for l in open(f):
            w = list(map(int, l.split())); assert len(w) == 8 and 0 <= w[6] <= w[7] < 65535 and w[5] >= -1; T[KI[tuple(w[:5])], w[5] + 1].append((w[6], w[7]))
    return T
def runs(L): return '[' + ','.join('0x%x' % (lo | hi << 16) for lo, hi in sorted(L)) + ']'
B = read(sorted(glob.glob(dd + '/rep/r*.txt'))); T = read([dd + '/complete_top.txt'])
def table(name, X, m=0):
    s = ''
    for k in range(15):
        n = max(m, max(a for q, a in X if q == k) + 1)
        s += 'def %s%02d : List (List Nat) := [\n  %s]\n\n' % (name, k, ',\n  '.join(runs(X.get((k, a), [])) for a in range(n)))
    return s + 'def %s : List (List (List Nat)) := [%s]\n' % (name, ', '.join('%s%02d' % (name, k) for k in range(15)))
with open(od + '/BaseTab.lean', 'w') as o:
    print('''import CubePlusC.Members
/-!
# The base computation as data

For each of the 15 kinds and each a = -1, 0, 1, ...: the ranges lo ≤ b ≤ hi of the reports in rep/, each stored as lo + 65536 hi.
Written by `tools/mkbase.py`; `tools/compare.sh` compares the compiled constant `baseData` (Base.lean) with the reports.
-/
set_option maxRecDepth 100000
namespace CubePlusC
''', file=o)
    print(table('baseT', B, 1065), file=o)
    print('/-- complete_top.txt: (kind number, a + 1, ranges) -/\ndef baseTopT : List (Nat × Nat × List Nat) := [%s]\n\nend CubePlusC' % ', '.join('(%d,%d,%s)' % (*key, runs(T[key])) for key in sorted(T)), file=o)
D = {}
for l in open(dd + '/domain.txt'):
    w = list(map(int, l.split())); r = w[6:]; assert r[-1] == -1 and r[-2] <= 660 and -1 <= w[5] <= 130 and min(r[:-1]) >= 8
    D[KI[tuple(w[:5])], w[5] + 1] = [(x, 65535 if y < 0 else y) for x, y in zip(r[::2], r[1::2])]
with open(od + '/DomTab.lean', 'w') as o:
    print('''import CubePlusC.Kinds
/-!
# The set D of Theorem 10 for a ≤ 130

For each of the 15 kinds and each a = -1, 0, ..., 130: the ranges lo ≤ b ≤ hi of domain.txt, each stored as lo + 65536 hi; hi = 65535: no upper bound.
Written by `tools/mkbase.py`.
-/
set_option maxRecDepth 100000
namespace CubePlusC
''', file=o)
    print(table('domT', D) + '\nend CubePlusC', file=o)
