#!/usr/bin/env python3
"""Checks the gluing rows.  usage: check_rows.py members.txt rows.txt children.txt [members_top.txt]
With the fourth argument the targets are the pairs of members_top.txt (used only as targets, never as children).
All values are doubled.  Kind = (half, sided, al, be, cored), sets
  L = [-A, B], R = [-A+al, B+be], A = a + half/2, B = b + half/2; cored: 0 removed on both sides.
members.txt: kind a v s v2 s2  (a = 44 stands for every a >= 44; for a = 248 the pair 3_L 3_R of kind 0 1 1 1 1 is left out)
rows.txt:    kind a b8 v s v2 s2 | step | step ...   (valid for all b = b8 mod 8; lines with 1000 <= a < 1008 stand for all a = a mod 8, a >= 356, not in 1980..1996)
step:        q side class mode v s v2 s2 (mode U or C) or  q side class S side'
children.txt (output): kind a b8 kind' a' b'-(b-b8)/8"""
import sys, collections
def cube(t):
    if t < 0 or t % 2: return False
    t //= 2; r = round(t ** (1/3)); return r*r*r == t
CUBE = {t for t in range(0, 40000) if cube(t)}
EXC = ((0,1,1,1,1), ((6,0),(6,1)))
mem = collections.defaultdict(set)
for l in open(sys.argv[1]):
    w = list(map(int, l.split())); k = tuple(w[:5]); e = tuple(sorted([(w[6],w[7]),(w[8],w[9])])); mem[k, w[5]].add(e)
tgt = mem
if len(sys.argv) > 4:
    tgt = collections.defaultdict(set)
    for l in open(sys.argv[4]):
        w = list(map(int, l.split())); tgt[tuple(w[:5]), w[5]].add(tuple(sorted([(w[6],w[7]),(w[8],w[9])])))
def ismember(k, a, e):
    e = tuple(sorted(e))
    if a >= 44 and a == 248 and (k, e) == EXC: return False
    F = mem.get((k, min(a, 44)), ())
    if e in F: return True
    if k[1] and not k[2] and not k[3]:            # L and R are equal sets: sides may be exchanged
        return tuple(sorted((v, 1-s) for v, s in e)) in F
    return False
def target(k, a, b):
    half, sided, al, be, cored = k; A, B = 2*a+half, 2*b+half
    S = {(v, 0) for v in range(-A, B+1, 2)}
    if sided: S |= {(v, 1) for v in range(-A+2*al, B+2*be+1, 2)}
    if cored: S -= {(0,0),(0,1)}
    return S
def lift(q, s, sided, x):
    v, t = x
    if q == 0: return (8*v, t if sided else 0)
    return (8*v+q, s if sided else 0) if t == 0 else (8*v-q, 1-s if sided else 0)
def pieces(k, a, b):
    """all pieces: (q, side, class) -> (half', set of child elements, kind', a', b')"""
    T = target(k, a, b); half, sided, al, be, cored = k; out = {}; used = set()
    L = []
    if half: L = [(q, s, 0) for q in (1,3,5,7) for s in range(1+sided)]
    else: L = [(q, s, 0) for q in (2,4,6) for s in range(1+sided)] + [(0,0,0),(0,0,4)]
    hi = max(v for v, _ in T)//8 + 3; lo = min(v for v, _ in T)//8 - 3
    for q, s, c in L:
        h2 = 1 if (half and False) or c == 4 else 0
        two = sided or q != 0
        C = {(v, t) for v in range(lo, hi+1) if (v - h2) % 2 == 0 for t in range(1+two) if lift(q, s, sided, (v, t)) in T}
        im = {lift(q, s, sided, x) for x in C}
        assert len(im) == len(C) and not (im & used); used |= im
        # recognise the kind of C (as if 0 were present)
        l0 = min(v for v, t in C if t == 0); h0 = max(v for v, t in C if t == 0)
        l1, h1 = (min(v for v, t in C if t == 1), max(v for v, t in C if t == 1)) if two else (l0, h0)
        co = int(h2 == 0 and l0 <= 0 and (0,0) not in C)
        if co and l1 > 0: l1 = 0
        if two and (l1 - l0 not in (0, 2) or h1 - h0 not in (0, 2)): raise SystemExit("bad shape")
        kk = (h2, int(two), (l1-l0)//2, (h1-h0)//2, co); aa = (-l0-h2)//2; bb = (h0-h2)//2
        assert target(kk, aa, bb) == C
        out[q, s, c] = (kk, aa, bb, C)
    assert used == T
    return out
def core(kk, aa, bb, C):
    """kind of C with its zeros removed, and the zeros"""
    Z = [t for t in (0, 1) if (0, t) in C]; D = {x for x in C if x[0] != 0}
    l0 = min(v for v, t in D if t == 0); l1 = min(v for v, t in D if t == 1)
    if l0 < 0 and l1 > 0: l1 = 0
    if l0 > 0: k2 = (0, 1, (l1-l0)//2, kk[3], 0); a2 = (-l0)//2
    else: k2 = (0, 1, (l1-l0)//2, kk[3], 1); a2 = (-l0)//2
    if target(k2, a2, bb) != D: raise SystemExit("core shape %s %d" % (kk, aa))
    return k2, a2, Z
cache = {}; children = set(); seen = set(); n = 0
for l in open(sys.argv[2]):
    head, *steps = l.split('|'); w = list(map(int, head.split())); k = tuple(w[:5]); a, b8 = w[5], w[6]; e = [(w[7],w[8]),(w[9],w[10])]
    b = 1600 + b8; key = (k, a, b8)
    if key not in cache:
        if len(cache) > 400: cache.clear()
        cache[key] = pieces(k, a, b)
    P = cache[key]
    if not ((tuple(sorted(e)) in tgt[k, min(a, 44)])): raise SystemExit("target not a member: " + l)
    need = collections.Counter(); left = {p: 'open' for p in P}; zeros = {}; seq = []
    for st in steps:
        f = st.split(); p = (int(f[0]), int(f[1]), int(f[2])); kk, aa, bb, C = P[p]
        if f[3] == 'S':
            t = int(f[4]); zeros.setdefault(p, []).append(t)
            if (0, t) not in C: raise SystemExit("no such zero: " + l)
            y = lift(p[0], p[1], k[1], (0, t)); seq.append((y, y)); continue
        if left[p] != 'open': raise SystemExit("piece used twice: " + l)
        x, y = (int(f[4]), int(f[5])), (int(f[6]), int(f[7])); left[p] = f[3]
        if f[3] == 'C': k2, a2, Z = core(kk, aa, bb, C); left[p] = tuple(Z)
        else: k2, a2 = kk, aa
        if not ismember(k2, a2, (x, y)): raise SystemExit("child %s a'=%d %s not a member: " % (k2, a2, (x, y)) + l)
        if x not in C or y not in C or x == y: raise SystemExit("end outside: " + l)
        children.add((k, a, b8, k2, a2, bb - 200))
        seq.append((lift(p[0], p[1], k[1], x), lift(p[0], p[1], k[1], y)))
    for p in P:
        if left[p] == 'open': raise SystemExit("piece missing: " + l)
        if sorted(zeros.get(p, [])) != sorted(left[p] if isinstance(left[p], tuple) else ()): raise SystemExit("zeros: " + l)
    if seq[0][0] != e[0] or seq[-1][1] != e[1]: raise SystemExit("ends: " + l)
    for (_, u), (v, _) in zip(seq, seq[1:]):
        if u[0]+v[0] not in CUBE or (k[1] and u[1] == v[1]): raise SystemExit("joint: " + l)
    seen.add((k, a, b8, tuple(sorted(e)))); n += 1
# completeness
missing = []
for (k, a), F in tgt.items():
    for x in ([a] if a < 44 else [*range(44, 356), *range(1000, 1008), *range(1980, 1997)]):
        for b8 in range(8):
            for e in F:
                if (k, x, b8, e) not in seen: missing.append((k, x, b8, e))
with open(sys.argv[3], 'w') as o:
    for k, a, b8, k2, a2, d in sorted(children): print(*k, a, b8, *k2, a2, d, file=o)
print("rows ok:", n, "members:", sum(map(len, tgt.values())), "missing rows:", missing)
