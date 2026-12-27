#!/usr/bin/env python3
"""usage: cover_strip.py members.txt strip_start.txt cov_*.txt  Checks that the pumped strip paths cover: all members of F (a >= 44 lines), 6 <= mu <= 47, a >= S(mu) (strip_start.txt);
one-sided sets with free ends, m = 2..5, a >= 131 + ... (all a with c >= 274)."""
import sys, collections
C = collections.defaultdict(list)
for f in sys.argv[3:]:
    for l in open(f):
        w = list(map(int, l.split())); C[w[0], tuple(w[1:6]), w[6], ((w[7],w[8]),(w[9],w[10])) if w[0] else None].append((w[11], w[12]))
def covered(L, a0):
    p0 = 1
    from math import lcm
    q = lcm(*{p for p, _ in L}) if L else 1
    return bool(L) and all(any(a <= x and (x - a) % p == 0 for p, a in L) for x in range(a0, a0+q))
S = {int(l.split()[0]): int(l.split()[1]) for l in open(sys.argv[2])}
miss = []; n = 0
for l in open(sys.argv[1]):
    w = list(map(int, l.split()))
    if w[5] != 44: continue
    k = tuple(w[:5]); s = min(k[2], k[3]) if k[1] else 0; e = tuple(sorted(((w[6],w[7]),(w[8],w[9]))))
    f = tuple(sorted(((w[6],1-w[7]),(w[8],1-w[9]))))
    for mu in range(6, 48):
        n += 1; L = C[1, k, mu - s, e] + (C[1, k, mu - s, f] if k[1] and not k[2] and not k[3] else [])
        if not covered(L, S[mu]): miss.append((k, e, mu))
for half in (0, 1):
    for m in range(2, 6):
        a0 = 136; n += 1                       # c = 2a+2 (even) or 2a+3 (odd): c >= 274 means a >= 136
        if not covered(C[0, (half, 0, 0, 0, 0), m, None], a0): miss.append(('free', half, m))
print('families of strips:', n, 'not covered:', miss)
