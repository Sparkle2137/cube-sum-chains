#!/usr/bin/env python3
"""Independent check of data/tables.txt (no code shared with the search programs).

All numbers are doubled, so that half-integers become odd integers; "sum is a cube" reads  u+v = 2 k^3.
A quantity that depends on n' = 8m+t is kept as a pair (c,d) meaning c*m+d, and equalities are
checked as equalities of such pairs, i.e. for every m at once."""
import sys, os
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data")
def is_cube2(s):
    if s <= 0 or s % 2: return False
    s //= 2; k = round(s ** (1/3))
    return any((k+e) ** 3 == s for e in (-1, 0, 1))
# type -> list of (side, first element, (coefficient of n, constant) of the last element), step 2, doubled
SETS = {'A': [('P', 2, (2, 0))], 'H': [('P', 1, (2, -1))],
        'D': [('L', 2, (2, 0)), ('R', 2, (2, 0))], 'C': [('L', 0, (2, 0)), ('R', 2, (2, 2))],
        'Z': [('L', 0, (2, 0)), ('R', 2, (2, 0))], 'B': [('L', 1, (2, -1)), ('R', 1, (2, -1))],
        'U': [('L', 1, (2, 1)), ('R', 1, (2, -1))]}
HALF = 'BUH'; PLAIN = 'AH'; LR = 'CDB'          # LR: ends on different sides
fam = {}
for l in open(os.path.join(D, "family.txt")):
    if l[0] != '#':
        i, ty, a, b = l.split(); h = ty in HALF
        fam[int(i)] = (ty, 2*int(a)+h, 2*int(b)+h)
def ends(ty, a, b):
    if ty in PLAIN: return (a, 'P'), (b, 'P')
    return (a, 'L'), (b, 'R' if ty in LR else 'L')
opp = {'L': 'R', 'R': 'L', 'P': 'P'}
seen = set(); minshift = 99; used = set(); npieces = 0
for l in open(os.path.join(D, "tables.txt")):
    if l[0] == '#': continue
    parts = [p.split() for p in l.split('|')]
    fid, t, K = map(int, parts[0]); assert K == len(parts) - 1 and 0 <= t < 8 and (fid, t) not in seen
    seen.add((fid, t)); ty, A, B = fam[fid]
    prog = []       # arithmetic progressions covered: (side, first, last as pair), step 16
    singles = []; path = []
    for p in parts[1:]:
        if p[0] == 's':
            v, s = int(p[1]), p[2]; singles.append((s, v)); path.append(((v, s), (v, s))); continue
        f, delta, q, side, dr = int(p[0]), int(p[1]), int(p[2]), p[3], p[4]
        pty, a, b = fam[f]; used.add(f); npieces += 1; minshift = min(minshift, delta)
        assert delta >= (0 if t >= 4 else -1)      # so n' >= 8*N0+4 uses only sizes >= N0
        assert (side == 'P') == (ty in PLAIN)
        # lift: element x on the first side -> 8x+q on `side`; y on the second side -> 8y-q on the other side
        if pty in PLAIN: assert q == 0 and side == 'P'
        def lift(e): return (8*e[0]+q, side) if e[1] in 'LP' else (8*e[0]-q, opp[side])
        for (s, first, (c, d)) in SETS[pty]:
            lo = lift((first, s)); hi_c = 8*c; hi_d = 8*(c*delta+d) + (q if s in 'LP' else -q)
            prog.append((lo[1], lo[0], (hi_c, hi_d)))
        e1, e2 = map(lift, ends(pty, a, b)); path.append((e1, e2) if dr == '+' else (e2, e1))
    # 1. the pieces partition the ground set of the output object, for every m
    for (s, first, (c, d)) in SETS[ty]:
        want = {}
        for r in range(first, first+16, 2):      # class of r mod 16 inside {first, first+2, ...}, last = c*(8m+t)+d
            last = c*t+d; last -= (last - r) % 16
            want[r % 16] = (r, (8*c, last))
        got = {}
        for x in [z for z in prog if (z[0] == s)]:
            key = x[1] % 16; assert (s, key) and key not in got; got[key] = (x[1], x[2])
        for (ss, v) in singles:
            if ss == s:                             # a single v extends the class that starts at v+16
                key = v % 16; assert got[key][0] == v+16; got[key] = (v, got[key][1])
        assert got == want, (fid, t, s, got, want)
    assert all(x[0] in [y[0] for y in SETS[ty]] for x in prog)
    # 2. consecutive pieces are joined by legal links, 3. the ends are the prescribed ones
    for (x, y) in zip(path, path[1:]):
        u, v = x[1], y[0]; assert is_cube2(u[0]+v[0]) and u != v
        assert (u[1], v[1]) in (('L', 'R'), ('R', 'L'), ('P', 'P'))
    assert {path[0][0], path[-1][1]} == set(ends(ty, A, B)), (fid, t)
assert seen == {(f, t) for f in fam for t in range(8)}
# 4. inner elements: the ends exist as soon as the sizes are > largest end
print("tables:", len(seen), " pieces:", npieces, " pairs:", len(fam), " used as pieces:", len(used))
print("smallest size shift delta:", minshift, " largest end (doubled):", max(max(a, b) for _, a, b in fam.values()))
print("ALL TABLES OK")
