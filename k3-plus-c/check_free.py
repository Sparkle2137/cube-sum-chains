#!/usr/bin/env python3
"""usage: check_free.py members.txt domain.txt free_rows.txt.xz none.txt members_top.txt children_top.txt complete_top.txt
free_rows: c n x1 ... xn (a row of 1..n with neighbour sums k^3+c).  none.txt: pairs c n claimed to have no row.
Checks the rows and that for 0 <= c <= 273 and 2 <= n every pair is settled:
  n < c-1: no row (the number 1 has no neighbour);  n = c-1, c >= 3 or n = c, c >= 2: zigzag;  listed row;  listed as none;
  or the set [1-c/2, n-c/2] lies in D and its kind has a member; for even c >= 2 the number 0 is removed first and put
  back next to the end 1 or 8 (0+1 and 0+8 are cubes), so a pair with such an end is needed;
  D holds for all b >= 660, so nothing is left for n >= 1200."""
import sys, lzma, collections
CUBE = {k**3 for k in range(60)}
M = collections.defaultdict(set); D = {}
for l in open(sys.argv[1]):
    w = list(map(int, l.split())); M[tuple(w[:5]), w[5]].add((w[6], w[8]))
for l in open(sys.argv[2]):
    w = list(map(int, l.split())); D[tuple(w[:5]), w[5]] = w[6:]
def dom(k, a, b):
    if a > 130: return b - a >= 6
    r = D.get((k, a), []); return any(r[i] <= b and (r[i+1] < 0 or b <= r[i+1]) for i in range(0, len(r), 2))
T = collections.defaultdict(set)                  # the 17 extra pairs, with the ends 1, 2
for l in open(sys.argv[5]):
    w = list(map(int, l.split())); T[tuple(w[:5]), w[5]].add((w[6], w[8]))
CH = collections.defaultdict(set); full = collections.defaultdict(list)
for l in open(sys.argv[6]):
    w = list(map(int, l.split())); CH[tuple(w[:5]), w[5], w[6]].add((tuple(w[7:12]), w[12], w[13]))
for l in open(sys.argv[7]):
    w = list(map(int, l.split())); full[tuple(w[:5]), w[5]].append((w[6], w[7]))
for (k, a), e in T.items():                      # for every b in D: explicit, or all children in D (b >= 5400: all b' >= 674)
    assert e == {(2, 4)} and a <= 42
    for b in range(0, 5400):
        if dom(k, a, b) and not any(lo <= b <= hi for lo, hi in full[k, a]):
            K = CH[k, a, b % 8]; assert K and all(dom(q, x, b//8 + d) for q, x, d in K), (k, a, b)
I, IC, H = (0,0,0,0,0), (0,0,0,0,1), (1,0,0,0,0)
def main(c, n):
    a = (c-3)//2 if c % 2 else c//2 - 1; b = n - (c+1)//2
    if c % 2: return dom(H, a, b) and bool(M[H, min(a, 44)])
    if c == 0: return dom(I, -1, b) and bool(M[I, -1])
    if c == 2: return dom(I, -1, b) and bool(T[I, -1])          # 0 is put next to the end 1
    return dom(IC, a, b) and any(v in (2, 16) for e in M[IC, min(a, 44)] | T[IC, a] for v in e)
have = set(); none = {tuple(map(int, l.split())) for l in open(sys.argv[4])}
for l in lzma.open(sys.argv[3], 'rt'):
    c, n, *x = map(int, l.split())
    assert sorted(x) == list(range(1, n+1)) and all(u+v-c in CUBE for u, v in zip(x, x[1:])), (c, n)
    assert (c, n) not in have; have.add((c, n))
assert not (have & none)
bad = []; exc = {}; cnt = collections.Counter()
for c in range(274):
    L = []
    for n in range(2, 1200):
        if n < c-1: r = 'none'; assert (c, n) not in have
        elif (c, n) in none: r = 'none'
        elif (c, n) in have: r = 'row'
        elif (n == c-1 and c >= 3) or (n == c and c >= 2):
            x = []; lo, hi = 1, n
            if n == c-1: seq = [v for i in range(1, n+1) for v in (i, n+1-i)][:n]      # 1, c-1, 2, c-2, ...
            else: seq = [v for i in range(1, n+1) for v in (n+1-i, i)][:n]              # c, 1, c-1, 2, ...
            assert sorted(seq) == list(range(1, n+1)) and all(u+v-c in (0, 1) for u, v in zip(seq, seq[1:])), (c, n)
            r = 'row'
        elif main(c, n): r = 'row'
        else: bad.append((c, n)); continue
        cnt[r] += 1
        if r == 'none': L.append(n)
    if c >= 90: assert L == list(range(2, c-1))
    else: exc[c] = max(L)
print('open by c:', dict(collections.Counter(c for c, n in bad)))
print('listed rows ok:', len(have), 'none:', len(none), 'open pairs:', len(bad), bad[:10])
last = collections.defaultdict(list)
for c, m in exc.items(): last[m].append(c)
print('largest n without a row:', {m: (min(v), max(v), len(v)) for m, v in last.items()})
