#!/usr/bin/env python3
"""Checks the strip paths and the hypotheses of the pumping lemma, and the coverage.
usage: check_strip.py members.txt free.txt.xz strip.txt.xz [i n]      (i n: only lines = i mod n; coverage is then printed to cov_i.txt)
Line:  C member half sided al be cored m a p T1 T2 | pattern 1 | pattern 2 | path.   Path codes 2*(doubled value) + side.
Pattern: for r = 0..p-1 the two cubes used by a positive u = r + half/2 mod p (pattern 1: u on side 1, or one-sided; pattern 2: u on side 0).
The strand graph of a pattern has the vertices +h (positive copy) and -h (negative copy) for h in Z + half/2, all h,
and the edges +u -- -(u-s).  Only vertices of height T1 <= h <= T2 (+1/2) are used in the path: they are the window."""
import sys, lzma
CUBE = {k**3 for k in range(60)}
class Bad(Exception): pass
def need(c, *x):
    if not c: raise Bad(x)
def pattern(P, p):
    """hypotheses on a pattern; returns negative-copy sums and the window length needed"""
    N = [[] for _ in range(p)]
    for r in range(p):
        need(P[r][0] != P[r][1], 'equal sums')
        for s in P[r]: need(s in CUBE, 'cube'); N[(r-s) % p].append(s)
    for L in N: need(len(L) == 2 and L[0] != L[1], 'degree of the negative copy')
    top = max(max(x) for x in P); todo = set(range(p)); back = 0
    while todo:
        r = min(todo); h = r; s = P[r % p][0]; H = []           # walk +h, -(h-s), +(h-s+s'), ...
        while True:
            need(h % p in todo or (h - r) % p == 0, 'orbit'); todo.discard(h % p); H.append(h)
            q = h - s; H.append(q); L = N[q % p]; s = L[1] if L[0] == s else L[0]; h = q + s
            L = P[h % p]; s = L[1] if L[0] == s else L[0]
            if (h - r) % p == 0: need(s == P[r % p][0], 'orbit closes the other way'); break
        d = h - r; need(abs(d) == p, 'net shift', d)
        n = 2 + (max(H) - min(H)) // p + 1; E = [x + i*d for i in range(n) for x in H]
        if d < 0: E.reverse()
        m = E[0]
        for x in E: m = max(m, x); back = max(back, m - x)
    return N, max(back, top)
def check(line):
    hd, p1, p2, path = line.split('|'); mem, half, sided, al, be, co, m, a, p, T1, T2 = map(int, hd.split()[1:])
    P1, P2 = ([tuple(map(int, t.split()))[i:i+2] for i in range(0, 2*p, 2)] for t in (p1, p2))
    N1, w1 = pattern(P1, p); N2, w2 = pattern(P2, p) if sided else (N1, w1)
    need(T1 >= 1 and T2 - T1 >= max(w1, w2), 'window too short')
    path = [divmod(int(x), 2) for x in path.split()]; A, B = 2*a+half, 2*(a+m)+half
    G = {(v, 0) for v in range(-A, B+1, 2)}
    if sided: G |= {(v, 1) for v in range(-A+2*al, B+2*be+1, 2)}
    if co: G -= {(0,0),(0,1)}
    need(len(path) == len(G) and set(path) == G, 'not a path of the set')
    lo, hi = 2*T1, 2*T2 + half; need(hi < A - 2, 'window inside')
    E = set()
    for x, y in zip(path, path[1:]):
        t = x[0] + y[0]; need(t % 2 == 0 and t//2 in CUBE and (not sided or x[1] != y[1]), 'sum'); E.add(frozenset((x, y)))
    inside = set(); zone = {}
    for x in G:
        v, s = x; h = abs(v)
        if h < lo: zone[x] = {'low'}; continue
        if h > hi: zone[x] = {'high'}; continue
        z = zone[x] = set()
        if v > 0:                                                # +u, neighbours -(u-s) of height u-s (perhaps <= 0)
            P = P1 if not sided or s == 1 else P2; Q = [v - 2*c for c in P[((v-half)//2) % p]]
        else:                                                    # -w, neighbours +(w+s)
            N = N1 if not sided or s == 0 else N2; Q = [-v + 2*c for c in N[((-v-half)//2) % p]]
        for q in Q:
            if q < lo: z.add('low')
            elif q > hi: z.add('high')
            else: inside.add(frozenset((x, (-q if v > 0 else q, 1-s if sided else 0))))
        need(len(z) < 2, 'vertex with a low and a high neighbour')
    need(inside <= E, 'a window edge is missing')
    for e in E - inside:
        x, y = e; need(zone[x] == zone[y] and zone[x], 'zones')
        if 'high' in zone[x]: need(x[0]*y[0] < 0, 'high edge with equal signs')
    e = tuple(sorted((path[0], path[-1])))
    if mem >= 0: need(all(abs(x[0]) < lo for x in e), 'ends not low')
    return (mem, (half, sided, al, be, co), m, e), p, a
if __name__ == '__main__':
    i, n = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 4 else (0, 1); num = 0
    with open('cov_%d.txt' % i, 'w') as o:
        for f in sys.argv[2:4]:
            for j, l in enumerate(lzma.open(f, 'rt')):
                if j % n != i: continue
                try: (mem, k, m, e), p, a = check(l)
                except Bad as x: raise SystemExit('BAD line %d of %s: %s' % (j, f, x))
                num += 1; print(int(mem >= 0), *k, m, *e[0], *e[1], p, a, file=o)
    print('strip paths ok:', num)
