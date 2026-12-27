#!/usr/bin/env python3
"""usage: mklayers.py target ...     prints the files needed for the targets, in layers: a file depends only on earlier lines"""
import re, sys, collections
lev = {}
def level(m):
    if m not in lev: lev[m] = 1 + max([level(d) for d in re.findall(r'^import CubePlusC\.(\w+)', open('CubePlusC/%s.lean' % m).read(), re.M)], default=0)
    return lev[m]
for t in sys.argv[1:]: level(t)
L = collections.defaultdict(list)
for m, v in lev.items(): L[v].append(m)
for v in sorted(L): print(*sorted(L[v]))
