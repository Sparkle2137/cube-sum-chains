#!/usr/bin/env python3
"""End-to-end test (not needed for the proof): builds a row of 1..n with neighbour sums k^3+c along the proof and checks it from the definition.
usage: build.py c n [c n ...]     needs gen_base (compiled), members.txt, members_top.txt, domain.txt, strip_start.txt, rows.txt, rows_top.txt, strip.txt.xz, strip_free.txt.xz, free_rows.txt.xz"""
import sys, lzma, collections, subprocess, struct, os, tempfile
sys.setrecursionlimit(10000)
CUBE = {k**3 for k in range(400)}
def ints(l): return list(map(int, l.split()))
ROW = {}
for f in ('rows.txt', 'rows_top.txt'):
    for l in open(f):
        h, _, r = l.partition('|'); w = ints(h); ROW[tuple(w[:7]) + (tuple(sorted(((w[7],w[8]),(w[9],w[10])))),)] = (((w[7],w[8]),(w[9],w[10])), r)
D = {}
for l in open('domain.txt'): w = ints(l); D[tuple(w[:5]), w[5]] = w[6:]
S = dict(ints(l) for l in open('strip_start.txt'))
STRIP = collections.defaultdict(list)
for f in ('strip_free.txt.xz', 'strip.txt.xz'):
    for l in lzma.open(f, 'rt'):
        w = ints(l.partition('|')[0][1:]); p = l.rpartition('|')[2]
        i, j = p.split(None, 1)[0], p.rsplit(None, 1)[1]; e = tuple(sorted(divmod(int(x), 2) for x in (i, j)))
        STRIP[tuple(w[1:6]), w[6], e if w[0] >= 0 else None].append((w[7], w[8], l))
RNG = collections.defaultdict(list)
for f in ('ranges.txt', 'ranges_top.txt'):
    for l in open(f): w = ints(l); RNG[tuple(w[:5]), w[5], f].append((w[6], w[7]))
stat = collections.Counter()
def pump(l, a):
    hd, p1, p2, path = l.split('|'); mem, half, sided, al, be, co, m, a0, p, T1, T2 = ints(hd[1:]); J = (a - a0)//p; sh = 2*J*p
    P1, P2 = ([ints(t)[i:i+2] for i in range(0, 2*p, 2)] for t in (p1, p2)); path = [divmod(x, 2) for x in ints(path)]
    if J == 0: return path
    lo, hi = 2*T1, 2*T2 + half; adj = collections.defaultdict(list)
    def add(x, y): adj[x].append(y); adj[y].append(x)
    def pat(x): P = P1 if not sided or x[1] == 1 else P2; return [(x[0]-2*c and -(x[0]-2*c) and 2*c-x[0], 1-x[1] if sided else 0) for c in P[((x[0]-half)//2) % p]]
    win = set()
    def zone(x):
        h = abs(x[0])
        return 'low' if h < lo else 'high' if h > hi else None
    allpos = [(v, s) for s in range(1+sided) for v in range(2-half, hi+1000, 2)]
    nb = collections.defaultdict(list)                      # pattern neighbours of window vertices
    for x in allpos:
        for y in pat(x):
            h2 = -y[0]                                       # height of the negative copy
            if lo <= x[0] <= hi: nb[x].append(h2)
            if lo <= h2 <= hi: nb[y].append(x[0])
            if lo <= x[0] <= hi and lo <= h2 <= hi: win.add(frozenset((x, y)))
    def z2(x): return zone(x) or ('low' if any(h < lo for h in nb[x]) else 'high')
    mv = lambda x: (x[0]+sh if x[0] > 0 else x[0]-sh, x[1])
    for x, y in zip(path, path[1:]):
        if frozenset((x, y)) in win: continue
        if z2(x) == 'low': add(x, y)
        else: add(mv(x), mv(y))
    for s in range(1+sided):
        for v in range(lo+half, hi+sh+1, 2):
            for y in pat((v, s)):
                if lo <= -y[0] <= hi+sh: add((v, s), y)
    st = path[0] if mem >= 0 else next(x for x in adj if len(adj[x]) == 1); out = [st]; pr = None; x = st
    while True:
        nx = [y for y in adj[x] if y != pr]
        if not nx: break
        pr, x = x, nx[0]; out.append(x)
    return out
cache = {}
def base(k, a, b, top):
    if (k, a, b, top) not in cache:
        cache.clear(); d = tempfile.mkdtemp(); f = os.path.join(d, 'r'); open(f, 'w').write(' '.join(map(str, (*k, a, b, b))) + '\n')
        q = subprocess.run(['./gen_base', 'members_top.txt' if top else 'members.txt', f, '0', '1'], capture_output=True).stdout; r = {}; i = 0
        while i < len(q):
            n = struct.unpack_from('8i', q, i)[7]; c = struct.unpack_from('%dh' % n, q, i+32); i += 32 + 2*n; pth = [divmod(x, 2) for x in c]
            r[tuple(sorted((pth[0], pth[-1])))] = pth
        cache[k, a, b, top] = r
    return cache[k, a, b, top]
def obj(k, a, b, e, top=False):
    """path of the kind with ends e = (first, last)"""
    es = tuple(sorted(e)); mu = b - a + (min(k[2], k[3]) if k[1] else 0); sw = k[1] and not k[2] and not k[3]; ex = lambda L: [(v, 1-s) for v, s in L]
    if 6 <= mu <= 47 and a >= S[mu]:
        for t, g in ((0, es), (1, tuple(sorted(ex(es))))):
            if t and not sw: break
            for a0, p, l in STRIP[k, b-a, g]:
                if a0 <= a and (a - a0) % p == 0:
                    stat['strip'] += 1; r = pump(l, a); r = ex(r) if t else r; return r if r[0] == e[0] else r[::-1]
        raise SystemExit('no strip')
    if any(lo <= b <= hi for lo, hi in RNG[k, a, 'ranges_top.txt' if top else 'ranges.txt']):
        stat['base'] += 1; r = base(k, a, b, top)
        if es in r: r = r[es]
        else: r = ex(r[tuple(sorted(ex(es)))])
        return r if r[0] == e[0] else r[::-1]
    A = a if a < 356 or 1980 <= a <= 1996 else 1000 + a % 8
    key = (*k, A, b % 8)
    if key + (es,) in ROW: ends, row = ROW[key + (es,)]; t = 0
    else: ends, row = ROW[key + (tuple(sorted(ex(es))),)]; t = 1
    half, sided, al, be, cored = k; AA = (2*a+half, 2*a+half-2*al); BB = (2*b+half, 2*b+half+2*be); out = []; stat['row'] += 1
    for st in row.split('|'):
        f = st.split(); q, s, cl = map(int, f[:3])
        im = (lambda x: (8*x[0]+q, s if sided else 0) if x[1] == 0 else (8*x[0]-q, 1-s if sided else 0)) if q else (lambda x: (8*x[0], x[1] if sided else 0))
        if f[3] == 'S': out.append(im((0, int(f[4])))); continue
        h2 = int(cl == 4); fl = lambda x: (x//8 - h2)//2                # largest integer i with 8(2i+h2) <= x
        o = 1 - s if sided else 0; s0 = s if sided else 0
        a2, b2 = fl(AA[s0]+q), fl(BB[s0]-q); al2 = a2 - fl(AA[o]-q); be2 = fl(BB[o]+q) - b2
        if not q: a2, b2 = fl(AA[0]), fl(BB[0]); al2 = a2 - fl(AA[1] if sided else AA[0]); be2 = fl(BB[1] if sided else BB[0]) - b2
        two = int(bool(sided or q)); co = 0
        if f[3] == 'C' or (cored and not q and cl == 0):
            if a2 == 0: a2, al2 = -1, 0
            else: co = 1
        x, y = (int(f[4]), int(f[5])), (int(f[6]), int(f[7]))
        out += map(im, obj((h2, two, al2 if two else 0, be2 if two else 0, co), a2, b2, (x, y)))
    if t: out = ex(out)
    return out if out[0] == e[0] else out[::-1]
def row(c, n):
    if n == c-1 and c >= 3: return [v for i in range(1, n+1) for v in (i, n+1-i)][:n]
    if n == c and c >= 2: return [v for i in range(1, n+1) for v in (n+1-i, i)][:n]
    if c <= 273:
        for l in lzma.open('free_rows.txt.xz', 'rt'):
            if l.startswith('%d %d ' % (c, n)): stat['listed'] += 1; return ints(l)[2:]
    a = (c-3)//2 if c % 2 else c//2 - 1; b = n - (c+1)//2; h = c % 2
    if b - a <= 5 and c >= 274:
        for a0, p, l in STRIP[(h,0,0,0,0), b-a, None]:
            if a0 <= a and (a-a0) % p == 0: P = pump(l, a); stat['free strip'] += 1; break
    else:
        k = (h,0,0,0,int(not h)); 
        if c in (0, 2): k = (0,0,0,0,0); a = -1
        E = [x for x in ROW if x[:5] == k and x[5] == (a if a < 356 else 1000 + a % 8) and x[6] == b % 8]
        if not h and c: E = [x for x in E if x[7][0][0] in (2, 16) or x[7][1][0] in (2, 16)]
        e = E[0][7]; P = obj(k, a, b, e, e == ((2,0),(4,0)) and a < 44 and (k, a) in {(q[:5], q[5]) for q in map(lambda l: tuple(ints(l)), open('members_top.txt'))})
        if not h and c: P = [(0, 0)] + P if P[0][0] in (2, 16) else P + [(0, 0)]
    return [(x + c)//2 for x, _ in P]
if __name__ == '__main__':
    A = list(map(int, sys.argv[1:]))
    for c, n in zip(A[::2], A[1::2]):
        stat.clear(); r = row(c, n); cu = all(x + y - c in CUBE for x, y in zip(r, r[1:]))
        print(c, n, 'OK' if sorted(r) == list(range(1, n+1)) and cu else 'WRONG', dict(stat), flush=True)
