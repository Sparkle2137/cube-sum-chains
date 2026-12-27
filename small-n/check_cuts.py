"""Checks, separately from Lean, the certificates that n = 295..304, 306..332, 334..343 have no row.
They are read from lean/CubeRow/NoRowData.lean.   usage: python3 small-n/check_cuts.py

A cut is a set S of numbers whose removal leaves at least |S| + 2 classes without possible neighbours in different
classes. A row falls into at most |S| + 1 pieces when S is removed, so a cut shows that there is no row.
For n = 303 and 335 cases are distinguished first: v is not next to a, or not next to b, or next to no number except a and b."""
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
text = open(os.path.join(here, "../lean/CubeRow/NoRowData.lean")).read()
cubes = [k ** 3 for k in range(1, 11)]
def parse(t):
    tok, i = re.findall(r"0x[0-9a-f]+|\d+|\.cut|\.cases|[()\[\],]", t), 0
    def term():
        nonlocal i
        if tok[i] == "(":
            i += 1; r = term(); assert tok[i] == ")"; i += 1; return r
        if tok[i] == ".cut": i += 2; return int(tok[i - 1], 0)
        assert tok[i] == ".cases"; v, a, b = map(int, tok[i + 1:i + 4]); i += 4
        return (v, a, b, term(), term(), term())
    out = []; assert tok[0] == "["; i = 1
    while tok[i] != "]":
        out.append(term()); i += tok[i] == ","
    return out
def classes(n, S, forb):
    seen, c = set(S), 0
    for x in range(1, n + 1):
        if x in seen: continue
        c += 1; seen.add(x); todo = [x]
        while todo:
            u = todo.pop()
            for y in (k - u for k in cubes):
                if 1 <= y <= n and y not in seen and (u, y) not in forb and (y, u) not in forb: seen.add(y); todo.append(y)
    return c
def check(n, c, forb=frozenset()):              # returns the number of cuts used
    if isinstance(c, int):                      # base-1024 digit 0 at x means: x is in S
        S = [x for x in range(1, n + 1) if (c >> (10 * x)) % 1024 == 0]
        assert classes(n, S, forb) >= len(S) + 2, n
        return 1
    v, a, b, s, t, u = c; nb = [k - v for k in cubes if 1 <= k - v <= n and k != 2 * v]
    assert a != b and 1 <= v <= n
    return check(n, s, forb | {(v, a)}) + check(n, t, forb | {(v, b)}) + check(n, u, forb | {(v, w) for w in nb if w not in (a, b)})
sizes, cuts = [], 0
for a, body in re.findall(r"def cert(\d+) : List Cert := (\[.*?\])\s*(?=\ndef|\nend)", text, re.S):
    for i, c in enumerate(parse(body)): sizes.append(int(a) + i); cuts += check(int(a) + i, c)
ok = sizes == [*range(295, 305), *range(306, 333), *range(334, 344)]
print("sizes without a row:", len(sizes), " cuts:", cuts, " complete:", ok); sys.exit(not ok)
