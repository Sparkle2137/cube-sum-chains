#!/usr/bin/env python3
"""End-to-end test: really builds orderings of 1..n from the base certificates and the tables, and checks
them directly from the definition (every number 1..n once, every neighbour sum a cube).
usage: build.py [certdir] n1 n2 ...        build(n) returns the ordering as a Python list."""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__)); N0, N1 = 1000, 8003
fam = {}; tab = {}
for l in open(os.path.join(HERE, "data", "family.txt")):
    if l[0] != '#':
        i, ty, a, b = l.split(); fam[int(i)] = (ty, int(a), int(b))
for l in open(os.path.join(HERE, "data", "tables.txt")):
    if l[0] != '#':
        p = [x.split() for x in l.split('|')]; tab[int(p[0][0]), int(p[0][1])] = p[1:]
CERT = os.path.join(HERE, "data", "base")
def load(fid, sizes):
    """paths of object fid for the requested base sizes: {n: [(doubled value, side)]}"""
    ty, a, b = fam[fid]; h = 1 if ty in "HBU" else 0; sided = ty not in "AH"
    d = open(os.path.join(CERT, "base_%d.bin" % fid), "rb").read(); p = 0; out = {}
    assert d[0] + 256*d[1] == N1; cnt = d[2] + 256*d[3]; c = d[4] + 256*d[5]; p = 6; root = {}
    v, s = 2*(c & 16383)+h, c >> 14; first = (v, s)
    for k in range(cnt-1):
        root[v, s] = d[p]; v, s = 2*d[p]**3 - v, (1-s if sided else 0); p += 1
    last = (v, s)
    for n in range(N1, min(sizes)-1, -1):
        if n < N1:
            k = d[p] + 256*d[p+1]; p += 2
            for _ in range(k):
                c = d[p] + 256*d[p+1]; root[2*(c & 16383)+h, c >> 14] = d[p+2]; p += 3
        if n in sizes:
            v, s = first; P = [first]
            while (v, s) != last:
                v, s = 2*root[v, s]**3 - v, (1-s if sided else 0); P.append((v, s))
            out[n] = P
    return out
def need(fid, n, S):
    if n <= N1: assert n >= N0; S.setdefault(fid, set()).add(n); return
    m, t = divmod(n, 8)
    for p in tab[fid, t]:
        if p[0] != 's': need_c(int(p[0]), m+int(p[1]), S)
_seen = set()
def need_c(f, n, S):
    if (f, n) not in _seen: _seen.add((f, n)); need(f, n, S)
def make(fid, n, base, memo):
    if n <= N1: return base[fid][n]
    if (fid, n) in memo: return memo[fid, n]
    m, t = divmod(n, 8); plain = fam[fid][0] in "AH"; R = []
    for p in tab[fid, t]:
        if p[0] == 's': R.append((int(p[1]), "LRP".index(p[2]) % 2)); continue
        f, dl, q, side, dr = int(p[0]), int(p[1]), int(p[2]), p[3], p[4]; Q = make(f, m+dl, base, memo)
        flip = 1 if side == 'R' else 0
        L = [(8*v + (q if s == 0 or fam[f][0] in "AH" else -q), 0 if plain else s ^ flip) for v, s in Q]
        R += L if dr == '+' else L[::-1]
    memo[fid, n] = R; return R
def check(fid, n, P):
    """direct check of an object of size n from the definition of its type (values doubled)"""
    ty, a, b = fam[fid]; h = 1 if ty in "HBU" else 0
    gs = {'A': [(1, n)], 'H': [(0, n-1)], 'D': [(1, n), (1, n)], 'C': [(0, n), (1, n+1)], 'Z': [(0, n), (1, n)], 'B': [(0, n-1), (0, n-1)], 'U': [(0, n), (0, n-1)]}[ty]
    G = [(2*i+h, s) for s, (lo, hi) in enumerate(gs) for i in range(lo, hi+1)]
    assert sorted(P) == sorted(G), "ground set"
    cubes = {2*k**3 for k in range(1, 2000)}
    for (u, s), (v, z) in zip(P, P[1:]): assert u+v in cubes and (ty in "AH" or s != z)
    e = {(2*a+h, 0), (2*b+h, 1 if ty in "CDB" else 0)}; assert {P[0], P[-1]} == e, "ends"
def build_all(jobs):
    S = {}; _seen.clear()
    for f, n in jobs: need(f, n, S)
    base = {f: load(f, S[f]) for f in S}; memo = {}
    return {(f, n): make(f, n, base, memo) for f, n in jobs}
if __name__ == "__main__":
    a = sys.argv[1:]
    if a and not a[0].isdigit(): CERT = a.pop(0)
    A = [f for f in fam if fam[f][0] == 'A'][0]
    for n in map(int, a):
        P = build_all([(A, n)])[A, n]; check(A, n, P); seq = [v//2 for v, _ in P]
        assert sorted(seq) == list(range(1, n+1)) and all(round((x+y)**(1/3))**3 == x+y for x, y in zip(seq, seq[1:]))
        print("n =", n, "OK   starts", seq[:6], " ends", seq[-4:])
