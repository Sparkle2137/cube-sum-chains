"""Checks F. Nouvier's published circles for n = 473, ..., 999 (written separately from his verifiers).

The circles are not copied here. Get them with
  git clone https://github.com/math-cafe/power-sum-graphs
(checked at commit 7907fe61efb8, release 1.1.0), then run
  python3 small-n/check_circles.py power-sum-graphs
Cutting a circle at any place gives a row."""
import lzma, os, sys
base = os.path.join(sys.argv[1], "witness", "bases", "k3-r473-10000")
cubes = {k ** 3 for k in range(1, 60)}
good, bad = 0, []
for n in range(473, 1000):
    d = os.path.join(base, f"n{n}")
    files = [f for f in os.listdir(d) if f.endswith(".bases.xz")] if os.path.isdir(d) else []
    ok = False
    if files:
        roots = [int(x) for x in lzma.open(os.path.join(d, files[0]), "rt").read().split()]
        path = [1]
        for r in roots[:n - 1]:                      # each root r gives the next number r^3 - v
            path.append(r ** 3 - path[-1])
        ok = sorted(path) == list(range(1, n + 1)) and all(
            path[i] + path[(i + 1) % n] in cubes for i in range(n))
    if ok: good += 1
    else: bad.append(n)
print("circles checked:", good, " failed or missing:", bad)
sys.exit(bool(bad))
