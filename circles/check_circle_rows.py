"""Checks the 64 cyclic rows (all n = 64 m + u at once).   usage: python3 circles/check_circle_rows.py"""
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
fam = [(k, int(a), int(b)) for _, k, a, b in (l.split() for l in open(os.path.join(here, "../data/family.txt")) if l[0] != "#")]
cubes = {k ** 3 for k in range(1, 40)}
bad, seen = 0, []
for l in open(os.path.join(here, "circle_rows.txt")):
    if l[0] == "#": continue
    u, *ps = l.split(); u = int(u); seen.append(u); ends, cls, ok = [], [], True
    for p in ps:
        c, i, d = p.split(":"); c = int(c); k, a, b = fam[int(i)]; cls.append(c)
        want = "A" if c == 0 else "H" if c == 32 else "Z" if (u - c) // 64 == (u + c) // 64 else "C"
        ok &= k == want                                  # the kind that the class c has for this u
        # A: 64a, 64b   H: a means a + 1/2   Z: both ends 64x + c   C: 64x + c and 64y - c
        e = {"A": (64*a, 64*b), "H": (64*a + 32, 64*b + 32), "Z": (64*a + c, 64*b + c), "C": (64*a + c, 64*b - c)}[k]
        ends.append(e if d == "+" else e[::-1])
    ok &= sorted(cls) == list(range(33))                 # every class exactly once
    ok &= all(ends[j][1] + ends[(j + 1) % 33][0] in cubes for j in range(33))
    bad += not ok
print("cyclic rows:", len(seen), " bad:", bad)
sys.exit(bad > 0 or seen != list(range(64)))
