"""Reads one line of strip.txt / strip_free.txt and cuts the path into parts:  L (stays), U (up block), H (moves), D (down block)."""
def parse(line):
    hd, p1, p2, path = line.split('|'); mem, half, sided, al, be, co, m, a, p, T1, T2 = map(int, hd.split()[1:])
    P1, P2 = ([tuple(map(int, t.split()))[i:i+2] for i in range(0, 2*p, 2)] for t in (p1, p2))
    path = [divmod(int(x), 2) for x in path.split()]
    return mem, (half, sided, al, be, co), a, a+m, p, T1, T2, P1, P2, path
def neg(P, p):
    N = [[] for _ in range(p)]
    for r in range(p):
        for s in P[r]: N[(r-s) % p].append(s)
    return N
def nbrs(x, K, p, P1, P2, N1, N2):
    """the two neighbours of x in its strand graph (x: doubled value, side)"""
    half, sided = K[:2]; v, s = x
    if v > 0:
        P = P1 if not sided or s == 1 else P2; return [(2*c - v, 1-s if sided else 0) for c in P[((v-half)//2) % p]]
    N = N1 if not sided or s == 0 else N2; return [(2*c - v, 1-s if sided else 0) for c in N[((-v-half)//2) % p]]
def cut(line):
    """returns (kind, a1, b1, p, member, parts) for the path pumped once: a1 = a + p, b1 = b + p; parts = [(letter, list)]"""
    mem, K, a, b, p, T1, T2, P1, P2, path = parse(line); half, sided = K[:2]
    N1, N2 = neg(P1, p), neg(P2, p); lo, hi = 2*T1, 2*T2 + half
    def nb(x): return nbrs(x, K, p, P1, P2, N1, N2)
    def sg(x): return (x[0] + 2*p if x[0] > 0 else x[0] - 2*p, x[1])
    height = lambda x, y: -y[0] if x[0] > 0 else y[0]        # height of the strand neighbour y of x
    n = len(path); out = []; i = 0
    def put(c, l):
        if out and out[-1][0] == c and c in 'LH': out[-1][1].extend(l)
        else: out.append((c, list(l)))
    def side(x):
        r = {'L' if height(x, y) < lo else 'H' for y in nb(x) if not lo <= height(x, y) <= hi}
        assert len(r) == 1; return r.pop()
    while i < n:
        x = path[i]
        if abs(x[0]) < lo: put('L', [x]); i += 1; continue
        if abs(x[0]) > hi: put('H', [sg(x)]); i += 1; continue
        j = i
        while j+1 < n and path[j+1] in nb(path[j]) and lo <= height(path[j], path[j+1]) <= hi: j += 1
        e, f = side(path[i]), side(path[j]); w = path[i:j+1]; i = j+1
        if e == f: put(e, w if e == 'L' else map(sg, w)); continue
        if f == 'L': w = w[::-1]
        prev = next(y for y in nb(w[0]) if height(w[0], y) < lo) ; v = [w[0]]      # follow the strand upwards for one period
        while True:
            q = nb(v[-1]); q = q[1] if q[0] == prev else q[0]; prev = v[-1]
            if q == sg(w[0]): break
            v.append(q); assert len(v) < 100
        if e == 'L': put('U', v); put('H', map(sg, w))
        else: put('H', map(sg, w[::-1])); put('D', v[::-1])
    return K, a+p, b+p, p, mem, out
def kset(K, a, b):
    half, sided, al, be, co = K; A, B = 2*a+half, 2*b+half
    G = {(v, 0) for v in range(-A, B+1, 2)}
    if sided: G |= {(v, 1) for v in range(-A+2*al, B+2*be+1, 2)}
    return G - {(0, 0), (0, 1)} if co else G
def verify(c):
    """the conditions that the Lean checker tests"""
    K, a, b, p, mem, out = c; sided = K[1]
    P = [x for _, l in out for x in l]; S0 = kset(K, a, b); Sm = kset(K, a-p, b-p)
    cube = lambda t: t % 2 == 0 and t >= 0 and round((t//2) ** (1/3)) ** 3 == t//2
    sg = lambda x: (x[0] + 2*p if x[0] > 0 else x[0] - 2*p, x[1])
    assert len(P) == len(S0) and set(P) == S0 and all(cube(x[0]+y[0]) and (not sided or x[1] != y[1]) for x, y in zip(P, P[1:]))
    L = {x for t, l in out for x in l if t == 'L'}; V = {x for t, l in out for x in l if t in 'UD'}
    assert L <= Sm and {sg(x) for x in Sm - L} == S0 - L - V
    s = ''.join(t for t, _ in out)
    import re
    assert re.fullmatch('L?((UHD|H(?=$)|^HD|UH$)L?)*', s) or re.fullmatch('L(UHDL)*', s), s
    for i, (t, l) in enumerate(out):
        if t == 'U': h = out[i+1][1]; assert out[i+1][0] == 'H' and h[0] == sg(l[0]) and l[-1][0]*h[0][0] < 0
        if t == 'D': h = out[i-1][1]; assert out[i-1][0] == 'H' and h[-1] == sg(l[-1]) and l[0][0]*h[-1][0] < 0
        if t != 'L': assert all(x[0]*y[0] < 0 for x, y in zip(l, l[1:]))
    return s
