"""Checks the explicit rows and circles for n < 1000 from the definition.   usage: python3 small-n/check_small.py"""
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
cubes = {k ** 3 for k in range(1, 60)}
def read(name):
    return [[int(x) for x in l.split()] for l in open(os.path.join(here, name)) if l[0] != "#"]
def ok(p, closed):
    n = len(p)
    return sorted(p) == list(range(1, n + 1)) and all(p[i] + p[i + 1] in cubes for i in range(n - 1)) \
        and (not closed or p[-1] + p[0] in cubes)
rows, circles = read("rows.txt"), read("circles.txt")
good = all(ok(p, False) for p in rows) and all(ok(p, True) for p in circles) \
    and [len(p) for p in rows] == [305, 333] + list(range(385, 473)) and [len(p) for p in circles] == list(range(473, 1000))
# no circle for 3 <= n <= 472: this number has at most one possible neighbour
def nb(n, x): return [k ** 3 - x for k in range(1, 11) if 1 <= k ** 3 - x <= n and k ** 3 != 2 * x]
table = [(3, 25, 1), (26, 59, 4), (60, 183, 32), (184, 234, 108), (235, 295, 216), (296, 472, 256)]
none = all(len(nb(n, x)) <= 1 for a, b, x in table for n in range(a, b + 1))
print("rows:", len(rows), " circles:", len(circles), " correct:", good, " no circle for 3..472:", none)
sys.exit(not (good and none))
