#!/usr/bin/env python3
"""usage: mkdegree.py none_degree.txt DegreeData.lean     writes the table of the pairs (c, n) with their witnesses"""
import sys
P = sorted(tuple(map(int, l.split())) for l in open(sys.argv[1]))
def deg(c, n, x): return sum(1 for k in range(10) if 1 <= k**3 + c - x <= n and k**3 + c != 2*x)
runs = []
for c, n in P:
    d = [deg(c, n, x) for x in range(1, n+1)]
    if 0 in d: w = d.index(0) + 1
    else:
        s = [x for x in range(1, n+1) if d[x-1] <= 1][:3]; assert len(s) == 3, (c, n)
        w = s[0] + 512*s[1] + 512**2*s[2]
    if runs and runs[-1][0] == c and runs[-1][1] + len(runs[-1][2]) == n: runs[-1][2].append(w)
    else: runs.append((c, n, [w]))
with open(sys.argv[2], 'w') as o:
    print('''import CubePlusC.Degree
/-! The %d pairs (c, n) of none_degree.txt: runs (c, first n, number of n, witnesses).  Written by `tools/mkdegree.py`. -/
namespace CubePlusC

def degreeRuns : List (Nat × Nat × Nat × Nat) := [''' % len(P), file=o)
    print(',\n'.join('  (%d, %d, %d, 0x%x)' % (c, n, len(W), sum(w << 27*i for i, w in enumerate(W))) for c, n, W in runs) + ']', file=o)
    print('''
/-- the pairs (c, n) -/
def degreePairs : List (Nat × Nat) := degreeRuns.flatMap fun r => (List.range' r.2.1 r.2.2.1).map fun n => (r.1, n)

end CubePlusC''', file=o)
print(len(P), 'pairs', len(runs), 'runs')
