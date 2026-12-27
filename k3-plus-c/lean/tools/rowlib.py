"""Members and gluing rows, in the coding of Members.lean and RowCheck.lean."""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mkstrip import KIND, code
KI = {k: i for i, k in enumerate(KIND)}
STAR = (67, 67 + 2048)                                   # the member of kind 10 that is left out for a = 248
def load_members(f):
    M = [[[] for _ in range(46)] for _ in KIND]           # M[kind][a + 1]
    for l in open(f):
        w = tuple(map(int, l.split())); K = w[:5]; M[KI[K]][w[5] + 1].append((code(K, (w[6], w[7])), code(K, (w[8], w[9]))))
    return M
def mm(M, k, a1):
    L = M[k][min(a1, 45)]
    return [e for e in L if e != STAR] if (a1 == 249 and k == 10) else L
def kN(h, two, al, be, co): return KI[(h, two, al if two else 0, be if two else 0, co)]
def cls(h, i):
    if h == 0: return ((0, 0, 0), (0, 0, 1))[i] if i < 2 else (2*(i//2), i % 2, 0)
    return (2*(i//2)+1, i % 2, 0)
def par(K, i, a1, t):
    """tO, cA, cA2, cB, cB2, h' as in Lift.lean"""
    h, two, al, be, co = K; q, s, h2 = cls(h, i)
    return (int(two or q > 0), (a1 + (h+q)//2 + 7 - 4*h2 - (al if s else 0))//8, (a1 + 7 - (q-h)//2 - 4*h2 - (0 if s else al))//8 if q else (a1 + 7 - 4*h2 - al)//8,
            (t + 8 - (q-h)//2 - 4*h2 + (be if s else 0))//8 if q else (t + 8 - 4*h2)//8, (t + 8 + (h+q)//2 - 4*h2 + (0 if s else be))//8, h2)
def child(K, a1, t, i, m):
    """kind number, a' + 1, b' + 1 - b//8"""
    two, cA, cA2, cB, cB2, h2 = par(K, i, a1, t)
    if m == 0: return kN(h2, two, cA - cA2, cB2 - cB, 0), cA, cB
    if cA == 1: return kN(0, two, 0, cB2 - cB, 0), 0, cB
    return kN(0, two, cA - cA2, cB2 - cB, 1), cA, cB
def enc_row(M, l):
    """line of rows.txt -> (kind number, a1, t), ends, W, keys"""
    head, *steps = l.split('|'); w = list(map(int, head.split())); K = tuple(w[:5]); a1, t = w[5] + 1, w[6]
    e = (code(K, (w[7], w[8])), code(K, (w[9], w[10]))); S = []; um = 0
    for st in steps:
        f = st.split(); q, s, c = map(int, f[:3]); i = (0 if c == 0 else 1) if q == 0 else (q + s if K[0] == 0 else q - 1 + s)
        if f[3] == 'S': S.append((4*i + 2 + int(f[4]), 0, 0, 0)); um |= 1 << S[-1][0]; continue
        m = int(f[3] == 'C' or (K[4] == 1 and i == 0)); k2, a2, _ = child(K, a1, t, i, m); K2 = KIND[k2]
        x, y = code(K2, (int(f[4]), int(f[5]))), code(K2, (int(f[6]), int(f[7]))); T = mm(M, k2, a2); x2, y2 = x ^ 2048, y ^ 2048
        if (x, y) in T: r = (0, 0, T.index((x, y)))
        elif (y, x) in T: r = (1, 0, T.index((y, x)))
        else:
            assert K2[1:4] == (1, 0, 0), (l, st, k2, a2)
            r = (0, 1, T.index((x2, y2))) if (x2, y2) in T else (1, 1, T.index((y2, x2)))
        S.append((4*i + m, *r)); um |= 1 << S[-1][0]
    return (KI[K], a1, t), e, S, um
def pack(S):
    W = 0
    for k, r, s, j in reversed(S): W = W << 16 | (k | r << 5 | s << 6 | j << 7)
    return W << 5 | len(S)
def flip(S): return [(k, r if k % 4 > 1 else 1 - r, s, j) for k, r, s, j in reversed(S)]
def load_rows(M, f, want):
    """{(a1, k): [per t: (um, [W for each member of the target list])]}"""
    R = collections.defaultdict(dict); U = collections.Counter()
    for l in open(f):
        a = int(l.split(None, 6)[5])
        if not want(a): continue
        key, e, S, um = enc_row(M, l); R[key][e] = S; U[key] = U.get(key, 0) | um
    return R, U
