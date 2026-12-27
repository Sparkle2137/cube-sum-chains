#!/usr/bin/env python3
"""Checks that every claimed set is covered.  usage: check_closure.py members.txt domain.txt children.txt strip_start.txt report files...
Claim: for (kind,a,b) in D every member of the kind has a path.  D: a <= 130: the ranges of domain.txt (last range open);
a >= 131: b - a + min(al,be) >= 6 (one-sided: b - a >= 6).
For -1 <= a <= 1060 and b < 5400 each such triple must be (i) complete in a report of check_base, or (ii) mu = b - a + min(al,be)
in 6..47 and a >= S(mu), S from strip_start.txt (strip; checked by cover_strip.py), or (iii) all children of all its gluing rows lie in D (children.txt, written by check_rows).
Also checked: the last range of domain.txt starts at 660 or before."""
import sys, collections
M = collections.defaultdict(set)
for l in open(sys.argv[1]):
    w = list(map(int, l.split())); M[w[5]].add(tuple(w[:5]))
D = {}
for l in open(sys.argv[2]):
    w = list(map(int, l.split())); r = w[6:]; assert r[-1] == -1 and r[-2] <= 660
    s = bytearray(6000)
    for lo, hi in zip(r[::2], r[1::2]):
        for b in range(lo, 6000 if hi < 0 else hi+1): s[b] = 1
    D[tuple(w[:5]), w[5]] = s
for a in range(-1, 131):
    assert {k for k, x in D if x == a} == M[min(a, 44)]
def mu(k, a, b): return b - a + (min(k[2], k[3]) if k[1] else 0)
def inD(k, a, b): return mu(k, a, b) >= 6 if a > 130 else (k, a) in D and D[k, a][b] == 1
C = collections.defaultdict(set)
for l in open(sys.argv[3]):
    w = list(map(int, l.split())); C[tuple(w[:5]), w[5], w[6]].add((tuple(w[7:12]), w[12], w[13]))
S = {int(l.split()[0]): int(l.split()[1]) for l in open(sys.argv[4])}; assert sorted(S) == list(range(6, 48)) and 44 <= min(S.values()) and max(S.values()) <= 352
full = collections.defaultdict(list)
for f in sys.argv[5:]:
    for l in open(f):
        w = list(map(int, l.split())); full[tuple(w[:5]), w[5]].append((w[6], w[7]))
cnt = collections.Counter(); bad = []
for a in range(-1, 1061):
    for k in M[min(a, 44)]:
        F = bytearray(6000)
        for lo, hi in full.get((k, a), ()): F[lo:hi+1] = b'\1'*(hi+1-lo)
        row = []
        for j in range(8):
            if a < 356: K = [(q, x, d) for q, x, d in C[k, a, j]]
            else:
                r = 1000 + a % 8; K = [(q, x + (a-r)//8, d) for q, x, d in C[k, r, j]]
                assert all(x >= 44 and x != 248 for _, x, _ in K)
            assert K; row.append(K)
        for b in range(max(a, 0), 5400):
            if not inD(k, a, b): continue
            if F[b]: cnt['base'] += 1
            elif a >= S.get(mu(k, a, b), 10**9): cnt['strip'] += 1
            elif all(inD(q, x, b//8 + d) for q, x, d in row[b % 8]): cnt['rows'] += 1
            else: bad.append((k, a, b))
# a in 1980..1996: the rows use no missing member; their children have a' >= 131
for (k, a, j), K in C.items():
    if a >= 1980: assert all(x >= 131 for _, x, _ in K)
for k in M[44]:
    for a in range(1980, 1997):
        for j in range(8): assert C[k, a, j]
print(dict(cnt), "not covered:", len(bad), bad[:5])
